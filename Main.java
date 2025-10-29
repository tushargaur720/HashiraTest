import java.io.*;
import java.math.BigInteger;
import java.util.*;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Reconstructs a degree-(k-1) polynomial from n shares of the form:
 *   "<x>": { "base": "<b>", "value": "<digits in base b>" }
 *
 * Strategy:
 *  - Parse JSON from STDIN (no external libs) with simple regex tailored to the given structure.
 *  - Convert each value to BigInteger using the given base (2..36 supported by BigInteger).
 *  - For every k-combination of the n points:
 *      * Build the Lagrange interpolant (over rationals) using that subset.
 *      * Score it by counting how many of the n points it matches exactly.
 *    Choose the subset with maximum matches (tie -> lexicographically smallest subset).
 *  - Output:
 *      * degree m = k-1
 *      * secret f(0)
 *      * coefficients c0..cm in power basis (exact; printed as integers if integral)
 */
public class Main {

    // --- Simple exact rational arithmetic on top of BigInteger ---
    static final class BigFrac implements Comparable<BigFrac> {
        final BigInteger num; // numerator
        final BigInteger den; // denominator > 0

        BigFrac(BigInteger n, BigInteger d) {
            if (d.signum() == 0) {
                throw new ArithmeticException("Division by zero in BigFrac");
            }
            // Normalize sign on denominator
            if (d.signum() < 0) {
                n = n.negate();
                d = d.negate();
            }
            // Reduce
            BigInteger g = n.gcd(d);
            if (!g.equals(BigInteger.ONE)) {
                n = n.divide(g);
                d = d.divide(g);
            }
            this.num = n;
            this.den = d;
        }

        static BigFrac of(BigInteger n) { return new BigFrac(n, BigInteger.ONE); }
        static BigFrac of(long n) { return new BigFrac(BigInteger.valueOf(n), BigInteger.ONE); }

        BigFrac add(BigFrac o) {
            return new BigFrac(
                    this.num.multiply(o.den).add(o.num.multiply(this.den)),
                    this.den.multiply(o.den)
            );
        }
        BigFrac subtract(BigFrac o) {
            return new BigFrac(
                    this.num.multiply(o.den).subtract(o.num.multiply(this.den)),
                    this.den.multiply(o.den)
            );
        }
        BigFrac multiply(BigFrac o) {
            return new BigFrac(this.num.multiply(o.num), this.den.multiply(o.den));
        }
        BigFrac divide(BigFrac o) {
            if (o.num.signum() == 0) throw new ArithmeticException("Division by zero BigFrac");
            return new BigFrac(this.num.multiply(o.den), this.den.multiply(o.num));
        }

        boolean isInteger() { return den.equals(BigInteger.ONE); }
        BigInteger asBigIntegerExact() {
            if (!isInteger()) throw new ArithmeticException("Not an integer");
            return num;
        }

        @Override
        public String toString() {
            if (isInteger()) return num.toString();
            return num.toString() + "/" + den.toString();
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof BigFrac)) return false;
            BigFrac f = (BigFrac) o;
            return this.num.equals(f.num) && this.den.equals(f.den);
        }

        @Override
        public int compareTo(BigFrac o) {
            return this.num.multiply(o.den).compareTo(o.num.multiply(this.den));
        }
    }

    // (x, y) pair
    static final class Point {
        final int x;
        final BigInteger y;
        Point(int x, BigInteger y) { this.x = x; this.y = y; }
    }

    // Evaluate Lagrange interpolating polynomial built from subset (xs, ys) at X (as BigFrac)
    static BigFrac lagrangeEvaluate(int[] xs, BigInteger[] ys, BigFrac X) {
        int k = xs.length;
        BigFrac total = BigFrac.of(0);
        for (int i = 0; i < k; i++) {
            BigFrac li = BigFrac.of(1); // product over j!=i of (X - xj)/(xi - xj)
            BigFrac Xi = X;
            BigFrac yi = BigFrac.of(ys[i]);
            BigFrac xi = BigFrac.of(BigInteger.valueOf(xs[i]));
            for (int j = 0; j < k; j++) {
                if (i == j) continue;
                BigFrac xj = BigFrac.of(BigInteger.valueOf(xs[j]));
                BigFrac num = Xi.subtract(xj);
                BigFrac den = xi.subtract(xj);
                li = li.multiply(num.divide(den));
            }
            total = total.add(yi.multiply(li));
        }
        return total;
    }

    // Build power-basis coefficients c0..c_{k-1} from k points (xs, ys) using Lagrange expansion
    static BigFrac[] lagrangeCoefficients(int[] xs, BigInteger[] ys) {
        int k = xs.length;
        BigFrac[] coeffs = new BigFrac[k];
        for (int i = 0; i < k; i++) coeffs[i] = BigFrac.of(0);

        for (int i = 0; i < k; i++) {
            // Build numerator polynomial prod_{j != i} (x - x_j)
            // Represented as array [c0, c1, ..., c_{k-1}] (BigFrac)
            List<BigFrac> poly = new ArrayList<>();
            poly.add(BigFrac.of(1)); // start with 1

            for (int j = 0; j < k; j++) if (i != j) {
                BigInteger negXj = BigInteger.valueOf(-xs[j]); // (x - xj) = x + (-xj)
                // Multiply poly by (x - xj):
                List<BigFrac> next = new ArrayList<>(Collections.nCopies(poly.size() + 1, BigFrac.of(0)));
                for (int d = 0; d < poly.size(); d++) {
                    BigFrac cd = poly.get(d);
                    // term * (-xj)
                    next.set(d, next.get(d).add(cd.multiply(BigFrac.of(negXj))));
                    // term * x => contributes to degree d+1 with same cd
                    next.set(d + 1, next.get(d + 1).add(cd));
                }
                poly = next;
            }

            // denominator = prod_{j != i} (xi - xj)
            BigInteger denom = BigInteger.ONE;
            for (int j = 0; j < k; j++) if (i != j) {
                denom = denom.multiply(BigInteger.valueOf(xs[i] - xs[j]));
            }

            BigFrac scale = BigFrac.of(ys[i]).divide(new BigFrac(denom, BigInteger.ONE));
            // Add scaled poly to coeffs
            for (int d = 0; d < k; d++) {
                coeffs[d] = coeffs[d].add(poly.get(d).multiply(scale));
            }
        }
        return coeffs;
    }

    // Count how many of all points are matched exactly by the polynomial defined by subset (xs, ys)
    static int countMatches(int[] xs, BigInteger[] ys, List<Point> all) {
        int cnt = 0;
        for (Point p : all) {
            BigFrac val = lagrangeEvaluate(xs, ys, BigFrac.of(BigInteger.valueOf(p.x)));
            if (val.equals(BigFrac.of(p.y))) cnt++;
        }
        return cnt;
    }

    // Generate all k-combinations of [0..n-1], returning indices
    static void combinations(int n, int k, int start, int[] buf, List<int[]> out) {
        if (k == 0) {
            out.add(buf.clone());
            return;
        }
        for (int i = start; i <= n - k; i++) {
            buf[buf.length - k] = i;
            combinations(n, k - 1, i + 1, buf, out);
        }
    }

    // Parse the specific JSON structure using regex
    static class ParsedInput {
        int n, k;
        // points as provided
        List<Point> points = new ArrayList<>();
    }

    static ParsedInput parseJsonFromStdin() throws IOException {
        StringBuilder sb = new StringBuilder();
        try (BufferedReader br = new BufferedReader(new InputStreamReader(System.in))) {
            String line;
            while ((line = br.readLine()) != null) sb.append(line).append('\n');
        }
        String json = sb.toString();

        ParsedInput pi = new ParsedInput();

        // Extract n and k
        Matcher mn = Pattern.compile("\"n\"\\s*:\\s*(\\d+)").matcher(json);
        Matcher mk = Pattern.compile("\"k\"\\s*:\\s*(\\d+)").matcher(json);
        if (mn.find()) pi.n = Integer.parseInt(mn.group(1));
        if (mk.find()) pi.k = Integer.parseInt(mk.group(1));

        // Extract shares:  "<x>": { "base": "<b>", "value": "<val>" }
        Pattern pShare = Pattern.compile(
                "\"(\\d+)\"\\s*:\\s*\\{\\s*\"base\"\\s*:\\s*\"(\\d+)\"\\s*,\\s*\"value\"\\s*:\\s*\"([0-9A-Za-z]+)\"\\s*\\}"
        );
        Matcher ms = pShare.matcher(json);
        while (ms.find()) {
            int x = Integer.parseInt(ms.group(1));
            int base = Integer.parseInt(ms.group(2));
            String valStr = ms.group(3);
            // BigInteger supports radix up to 36; values may be lower-case; it accepts both.
            BigInteger y = new BigInteger(valStr, base);
            pi.points.add(new Point(x, y));
        }

        // Sort by x (helps deterministic tie-breaking & readability)
        pi.points.sort(Comparator.comparingInt(pt -> pt.x));
        return pi;
    }

    public static void main(String[] args) throws Exception {
        ParsedInput in = parseJsonFromStdin();
        int n = in.n;
        int k = in.k;
        int m = k - 1; // degree

        if (in.points.size() != n) {
            // Fall back to what was actually parsed if n is inconsistent
            n = in.points.size();
        }

        // Prepare combinations
        List<int[]> allIdxComb = new ArrayList<>();
        combinations(n, k, 0, new int[k], allIdxComb);

        // Search best subset by "number of matches on all n points"
        int bestMatches = -1;
        int[] bestIdx = null;
        BigFrac bestSecret = null;

        for (int[] comb : allIdxComb) {
            int[] xs = new int[k];
            BigInteger[] ys = new BigInteger[k];
            for (int i = 0; i < k; i++) {
                Point p = in.points.get(comb[i]);
                xs[i] = p.x;
                ys[i] = p.y;
            }

            int matches = countMatches(xs, ys, in.points);
            BigFrac secret = lagrangeEvaluate(xs, ys, BigFrac.of(0)); // f(0)

            if (matches > bestMatches) {
                bestMatches = matches;
                bestIdx = comb.clone();
                bestSecret = secret;
            } else if (matches == bestMatches) {
                // Tie-breaker: prefer lexicographically smaller index-set
                boolean take = false;
                for (int i = 0; i < k; i++) {
                    if (comb[i] < bestIdx[i]) { take = true; break; }
                    if (comb[i] > bestIdx[i]) { break; }
                }
                if (take) {
                    bestIdx = comb.clone();
                    bestSecret = secret;
                }
            }
        }

        // Build coefficients for the best subset in power basis
        int[] xsBest = new int[k];
        BigInteger[] ysBest = new BigInteger[k];
        for (int i = 0; i < k; i++) {
            Point p = in.points.get(bestIdx[i]);
            xsBest[i] = p.x;
            ysBest[i] = p.y;
        }
        BigFrac[] coeffs = lagrangeCoefficients(xsBest, ysBest);

        // Print results
        System.out.println("Degree (m) = k - 1 = " + m);
        System.out.println("Best agreement with points: " + bestMatches + " / " + n);
        System.out.print("Used x's: [");
        for (int i = 0; i < bestIdx.length; i++) {
            System.out.print(in.points.get(bestIdx[i]).x);
            if (i + 1 < bestIdx.length) System.out.print(", ");
        }
        System.out.println("]");

        System.out.println();
        System.out.print("Secret (constant term, f(0)) = ");
        if (bestSecret.isInteger()) {
            System.out.println(bestSecret.asBigIntegerExact().toString());
        } else {
            // Should be integer for the given tests; but handle gracefully
            System.out.println(bestSecret.toString());
        }

        System.out.println();
        System.out.println("Polynomial coefficients in power basis f(x) = c0 + c1 x + ... + c" + m + " x^" + m + ":");
        for (int i = 0; i < coeffs.length; i++) {
            String label = "c" + i + " = ";
            if (coeffs[i].isInteger()) {
                System.out.println(label + coeffs[i].asBigIntegerExact().toString());
            } else {
                System.out.println(label + coeffs[i].toString());
            }
        }
    }
}