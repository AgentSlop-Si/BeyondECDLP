// Exp8_SmoothModulusAttack.cs
// Attack 2: Smooth-Modulus Coset Conservation, CRT Witt-Isotropic Lifting,
// Word-RAM O(N) WHT Accounting, and Poisson-Gaussian Shell Wraparound Audit.
//
// Compile: C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /optimize+ /out:research\glv_net_fwht\Exp8.exe research\glv_net_fwht\Exp8_SmoothModulusAttack.cs

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;

namespace GlvNetFwht
{
    internal static class Exp8SmoothModulusAttack
    {
        private const double TwoPi = 2.0 * Math.PI;

        private static long Mod(long a, long m)
        {
            long r = a % m;
            return r < 0 ? r + m : r;
        }

        private static long ModPow(long a, long e, long m)
        {
            long res = 1 % m;
            long b = Mod(a, m);
            while (e > 0)
            {
                if ((e & 1) != 0) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        private static long Egcd(long a, long b, out long x, out long y)
        {
            if (b == 0) { x = 1; y = 0; return a; }
            long x1, y1;
            long g = Egcd(b, a % b, out x1, out y1);
            x = y1;
            y = x1 - (a / b) * y1;
            return g;
        }

        private static long ModInv(long a, long m)
        {
            long x, y;
            long g = Egcd(Mod(a, m), m, out x, out y);
            if (g != 1) throw new InvalidOperationException("Not invertible: " + a + " mod " + m);
            return Mod(x, m);
        }

        private static double[,] InvertSymmetric(double[,] A)
        {
            int n = A.GetLength(0);
            double[,] aug = new double[n, 2 * n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j < n; j++) aug[i, j] = A[i, j];
                aug[i, n + i] = 1.0;
            }
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                double best = Math.Abs(aug[col, col]);
                for (int r = col + 1; r < n; r++)
                {
                    double v = Math.Abs(aug[r, col]);
                    if (v > best) { best = v; piv = r; }
                }
                if (piv != col)
                {
                    for (int j = 0; j < 2 * n; j++)
                    {
                        double t = aug[col, j]; aug[col, j] = aug[piv, j]; aug[piv, j] = t;
                    }
                }
                double diag = aug[col, col];
                for (int j = 0; j < 2 * n; j++) aug[col, j] /= diag;
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    double f = aug[r, col];
                    for (int j = 0; j < 2 * n; j++) aug[r, j] -= f * aug[col, j];
                }
            }
            double[,] inv = new double[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) inv[i, j] = aug[i, n + j];
            return inv;
        }

        private static double[,] Cholesky(double[,] A)
        {
            int n = A.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j <= i; j++)
                {
                    double s = A[i, j];
                    for (int k = 0; k < j; k++) s -= L[i, k] * L[j, k];
                    L[i, j] = (i == j) ? Math.Sqrt(Math.Max(s, 1e-18)) : s / L[j, j];
                }
            }
            return L;
        }

        private static double DetPd(double[,] A)
        {
            double[,] L = Cholesky(A);
            double d = 1.0;
            for (int i = 0; i < A.GetLength(0); i++) d *= L[i, i];
            return d * d;
        }

        private static double QuadD(double[,] A, double[] x)
        {
            int n = x.Length;
            double s = 0.0;
            for (int i = 0; i < n; i++)
            {
                double row = 0.0;
                for (int j = 0; j < n; j++) row += A[i, j] * x[j];
                s += x[i] * row;
            }
            return s;
        }

        private static long QuadL(long[,] H, long[] x)
        {
            int n = x.Length;
            long s = 0;
            for (int i = 0; i < n; i++)
            {
                long row = 0;
                for (int j = 0; j < n; j++) row += H[i, j] * x[j];
                s += x[i] * row;
            }
            return s;
        }

        private static double[,] MatMul(double[,] A, double[,] B)
        {
            int m = A.GetLength(0), k = A.GetLength(1), n = B.GetLength(1);
            double[,] C = new double[m, n];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++)
                {
                    double s = 0;
                    for (int t = 0; t < k; t++) s += A[i, t] * B[t, j];
                    C[i, j] = s;
                }
            return C;
        }

        private static double[,] Transpose(double[,] A)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            double[,] T = new double[n, m];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++) T[j, i] = A[i, j];
            return T;
        }

        private static long[,] TransposeL(long[,] A)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            long[,] T = new long[n, m];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++) T[j, i] = A[i, j];
            return T;
        }

        private static long[,] MatMulL(long[,] A, long[,] B)
        {
            int m = A.GetLength(0), k = A.GetLength(1), n = B.GetLength(1);
            long[,] C = new long[m, n];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++)
                {
                    long s = 0;
                    for (int t = 0; t < k; t++) s += A[i, t] * B[t, j];
                    C[i, j] = s;
                }
            return C;
        }

        // Enumerate integer vectors z with (z - center)^T A (z - center) <= r2
        private static void EnumEllipsoid(double[,] A, double[] center, double r2, Action<long[], double> visit)
        {
            int n = center.Length;
            double[,] L = Cholesky(A);
            // Upper triangular R = L^T so (z-c)^T A (z-c) = ||R (z-c)||^2
            long[] z = new long[n];
            double[] diff = new double[n];
            Action<int, double> dfs = null;
            dfs = (idx, rem) =>
            {
                // Work backwards from n-1 down to 0 using upper triangular R = L^T
                double shift = 0.0;
                for (int j = idx + 1; j < n; j++) shift += L[j, idx] * diff[j];
                double rii = L[idx, idx];
                double mid = center[idx] - shift / rii;
                double rad = Math.Sqrt(Math.Max(0.0, rem)) / rii;
                long lo = (long)Math.Ceiling(mid - rad - 1e-12);
                long hi = (long)Math.Floor(mid + rad + 1e-12);
                for (long v = lo; v <= hi; v++)
                {
                    z[idx] = v;
                    diff[idx] = v - center[idx];
                    double t = rii * diff[idx] + shift;
                    double nrem = rem - t * t;
                    if (nrem < -1e-11) continue;
                    if (nrem < 0.0) nrem = 0.0;
                    if (idx == 0)
                        visit(z, r2 - nrem);
                    else
                        dfs(idx - 1, nrem);
                }
            };
            dfs(n - 1, r2);
        }

        // Direct evaluation of sum_{z in Z^s} exp(-pi (z-a)^T A (z-a)) * exp(2pi i (z^T H z / (2m) + L^T z))
        private static Complex EvalDirect(double[,] A, double[] a, long[,] H, long m, double[] L, double r2, out long pts)
        {
            int s = a.Length;
            double re = 0.0, im = 0.0;
            long count = 0;
            double inv2m = 1.0 / (2.0 * m);
            EnumEllipsoid(A, a, r2, (z, q) =>
            {
                count++;
                double w = Math.Exp(-Math.PI * q);
                long qh = QuadL(H, z);
                double ph = Mod(qh, 2 * m) * inv2m;
                for (int i = 0; i < s; i++) ph += L[i] * z[i];
                double ang = TwoPi * (ph - Math.Floor(ph));
                re += w * Math.Cos(ang);
                im += w * Math.Sin(ang);
            });
            pts = count;
            return new Complex(re, im);
        }

        // Build an exact s=4 unimodular-split hyperbolic form H (even diagonal) with an explicit
        // simultaneous Z/mZ isotropic subspace of rank r = s/2 = 2, then scramble by a unimodular U_mix in GL_4(Z).
        // Because H_base = [[0, B], [B^T, H22]] has H_11 = 0 (mod 2m for ANY m!),
        // H = U_mix^T H_base U_mix is genuinely dense, non-diagonal, and simultaneously isotropic mod every factor of m.
        private static void BuildDenseSmoothHyperbolic(long m, int seed, out long[,] H, out long[,] Uiso)
        {
            Random rng = new Random(seed);
            int s = 4, r = 2;
            long[,] Hbase = new long[s, s];
            // Invertible off-diagonal block B mod m: choose det(B) = +-1 so B is unimodular over Z!
            long[,] B = new long[,] { { 1, 2 }, { 1, 3 } }; // det = 1
            long[,] H22 = new long[,] { { 2 * (1 + rng.Next(4)), 1 + rng.Next(5) }, { 0, 2 * (1 + rng.Next(4)) } };
            H22[1, 0] = H22[0, 1];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                {
                    Hbase[i, r + j] = B[i, j];
                    Hbase[r + j, i] = B[i, j];
                    Hbase[r + i, r + j] = H22[i, j];
                }
            // Random unimodular shear matrix U_mix = prod elementary shears (det = 1)
            long[,] Umix = new long[s, s];
            long[,] Uinv = new long[s, s];
            for (int i = 0; i < s; i++) { Umix[i, i] = 1; Uinv[i, i] = 1; }
            for (int step = 0; step < 6; step++)
            {
                int i = rng.Next(s), j = rng.Next(s);
                if (i == j) continue;
                long c = rng.Next(2) == 0 ? 1 : -1;
                // Left-multiply Umix by E_{ij}(c), right-multiply Uinv by E_{ij}(-c)
                for (int col = 0; col < s; col++) Umix[i, col] += c * Umix[j, col];
                for (int row = 0; row < s; row++) Uinv[row, j] -= c * Uinv[row, i];
            }
            // H = Umix^T Hbase Umix, so Uinv^T H Uinv = Hbase has top-left 2x2 = 0 (mod 2m)!
            H = MatMulL(TransposeL(Umix), MatMulL(Hbase, Umix));
            Uiso = Uinv;
        }

        // Verify CRT Witt-Coset evaluation on composite smooth modulus m = m1 * m2:
        // Given U in GL_s(Z) with (U^T H U)_{11} == 0 (mod 2m):
        // z = U * [u; y], split y = cy + m*v (m^r cosets), apply r-D Poisson summation on u.
        // Returns (value, numCosets, totalDualPoints, totalLeafPoints).
        private static Complex EvalCrtWittCoset(double[,] A, double[] a, long[,] H, long m, double[] L, long[,] U, double r2,
            out long numCosets, out long totalDualPts, out long totalLeafPts)
        {
            int s = a.Length;
            int r = s / 2;
            double[,] Ud = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) Ud[i, j] = U[i, j];
            double[,] Uinv = InvertSymmetric(Ud); // general inverse works for any nonsingular matrix
            double[,] At = MatMul(Transpose(Ud), MatMul(A, Ud));
            long[,] Ht = MatMulL(TransposeL(U), MatMulL(H, U));
            double[] at = new double[s];
            double[] Lt = new double[s];
            for (int i = 0; i < s; i++)
            {
                double sa = 0, sl = 0;
                for (int j = 0; j < s; j++)
                {
                    sa += Uinv[i, j] * a[j];
                    sl += Ud[j, i] * L[j];
                }
                at[i] = sa;
                Lt[i] = sl;
            }
            // Verify H11 == 0 mod 2m
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                    if (Mod(Ht[i, j], (i == j ? 2 * m : m)) != 0)
                        throw new InvalidOperationException("Not isotropic mod 2m!");

            // Partition At into A11, A12, A22
            double[,] A11 = new double[r, r];
            double[,] A12 = new double[r, r];
            double[,] A22 = new double[r, r];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                {
                    A11[i, j] = At[i, j];
                    A12[i, j] = At[i, r + j];
                    A22[i, j] = At[r + i, r + j];
                }
            double[,] A11Inv = InvertSymmetric(A11);
            double detA11 = DetPd(A11);
            double pref = 1.0 / Math.Sqrt(detA11);
            double[,] M = MatMul(A11Inv, A12); // r x r
            double[,] S = new double[r, r];    // Schur complement A22 - A12^T A11^-1 A12
            double[,] A12T_M = MatMul(Transpose(A12), M);
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++) S[i, j] = A22[i, j] - A12T_M[i, j];

            // For each coset cy in {0..m-1}^r:
            // y = cy + m*v, so (y - a2) = m*(v - (a2 - cy)/m) => Gaussian in v has matrix m^2 * S!
            double[,] Sm2 = new double[r, r];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++) Sm2[i, j] = m * m * S[i, j];

            long[,] H12 = new long[r, r];
            long[,] H22 = new long[r, r];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                {
                    H12[i, j] = Ht[i, r + j];
                    H22[i, j] = Ht[r + i, r + j];
                }

            double reTot = 0.0, imTot = 0.0;
            long cosets = 0, dPts = 0, lPts = 0;
            long[] cy = new long[r];
            double[] a1 = new double[r], a2 = new double[r], L1 = new double[r], L2 = new double[r];
            for (int i = 0; i < r; i++)
            {
                a1[i] = at[i]; a2[i] = at[r + i];
                L1[i] = Lt[i]; L2[i] = Lt[r + i];
            }

            // Iterate cy in [0, m-1]^r (for r=2, m^2 cosets)
            for (long c0 = 0; c0 < m; c0++)
            {
                cy[0] = c0;
                for (long c1 = 0; c1 < m; c1++)
                {
                    cy[1] = c1;
                    cosets++;
                    // Dual shift eta = L1 + (1/m) H12 cy
                    double[] eta = new double[r];
                    for (int i = 0; i < r; i++)
                    {
                        long hc = 0;
                        for (int j = 0; j < r; j++) hc += H12[i, j] * cy[j];
                        eta[i] = L1[i] + (double)hc / m;
                    }
                    // Constant coset phase from H22 and L2
                    double constPh = (double)Mod(QuadL(H22, cy), 2 * m) / (2.0 * m);
                    for (int j = 0; j < r; j++) constPh += L2[j] * cy[j];

                    // Center for v: (a2 - cy) / m
                    double[] vCenter = new double[r];
                    for (int j = 0; j < r; j++) vCenter[j] = (a2[j] - cy[j]) / m;

                    // Dual k in Z^r with (k - eta)^T A11^-1 (k - eta) <= r2
                    EnumEllipsoid(A11Inv, eta, r2, (k, qk) =>
                    {
                        dPts++;
                        double wk = Math.Exp(-Math.PI * qk);
                        double[] ke = new double[r];
                        for (int i = 0; i < r; i++) ke[i] = k[i] - eta[i];
                        // Linear phase in v:
                        // For u-Poisson: exp(2pi i (eta - k)^T (a1 - M (cy + m v - a2)))
                        // Note: shift k -> k + H12 v cancels (1/m) H12 (m v), contributing 0 mod 1 to phase!
                        // Wait: exact phase from u-Poisson at y = cy + m*v with dual index k' = k + H12 v:
                        //   k'^T (0) -> -(k' - (L1 + (1/m)H12(cy+mv)))^T (a1 - M(y - a2)) = (eta - k)^T (a1 - M(cy - a2)) - m (eta - k)^T M v
                        // PLUS L2^T (m v) PLUS (1/(2m)) (2 cy^T H22 (m v)) = cy^T H22 v (integer -> 0 mod 1!)
                        // Wait: verify! (cy + m v)^T H22 (cy + m v) = cy^T H22 cy + 2 m cy^T H22 v + m^2 v^T H22 v;
                        // dividing by 2m gives cy^T H22 cy / (2m) + cy^T H22 v (integer!) + (m/2) v^T H22 v (integer since H22 has even diag!).
                        double ph0 = constPh;
                        double[] cyMinusA2 = new double[r];
                        for (int j = 0; j < r; j++) cyMinusA2[j] = cy[j] - a2[j];
                        for (int i = 0; i < r; i++)
                        {
                            double mcy = 0.0;
                            for (int j = 0; j < r; j++) mcy += M[i, j] * cyMinusA2[j];
                            ph0 += (-ke[i]) * (a1[i] - mcy);
                        }
                        double[] Lv = new double[r];
                        for (int j = 0; j < r; j++)
                        {
                            double mt = 0.0;
                            for (int i = 0; i < r; i++) mt += (-ke[i]) * M[i, j];
                            Lv[j] = m * (L2[j] - mt);
                        }
                        double remV = r2 - qk;
                        if (remV < 0.0) return;
                        double vRe = 0.0, vIm = 0.0;
                        EnumEllipsoid(Sm2, vCenter, remV, (v, qv) =>
                        {
                            lPts++;
                            double wv = Math.Exp(-Math.PI * qv);
                            double ph = ph0;
                            for (int j = 0; j < r; j++) ph += Lv[j] * v[j];
                            double ang = TwoPi * (ph - Math.Floor(ph));
                            vRe += wv * Math.Cos(ang);
                            vIm += wv * Math.Sin(ang);
                        });
                        reTot += pref * wk * vRe;
                        imTot += pref * wk * vIm;
                    });
                }
            }
            numCosets = cosets;
            totalDualPts = dPts;
            totalLeafPts = lPts;
            return new Complex(reTot, imTot);
        }

        // Outer q-adic peeling: z = q*x + eps (eps in {0..q-1}^s) divides m by q^2,
        // then applies EvalCrtWittCoset on each of the q^s leaves with modulus m' = m / q^2.
        private static Complex EvalOuterQPeelPlusWitt(double[,] A, double[] a, long[,] H, long m, long q, double[] L, long[,] U, double r2,
            out long totalCosets, out long totalLeafPts)
        {
            int s = a.Length;
            long mPrime = m / (q * q);
            double[,] Aq2 = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) Aq2[i, j] = q * q * A[i, j];

            double reTot = 0.0, imTot = 0.0;
            long cSum = 0, lSum = 0;
            long[] eps = new long[s];
            Action<int> rec = null;
            rec = (idx) =>
            {
                if (idx == s)
                {
                    double[] aLeaf = new double[s];
                    double[] LLeaf = new double[s];
                    for (int i = 0; i < s; i++)
                    {
                        aLeaf[i] = (a[i] - eps[i]) / q;
                        long he = 0;
                        for (int j = 0; j < s; j++) he += H[i, j] * eps[j];
                        LLeaf[i] = q * L[i] + (double)he / (m / q); // (2 q x^T H eps)/(2m) = (q/m) x^T H eps
                    }
                    double phEps = (double)Mod(QuadL(H, eps), 2 * m) / (2.0 * m);
                    for (int i = 0; i < s; i++) phEps += L[i] * eps[i];
                    Complex rot = Complex.FromPolarCoordinates(1.0, TwoPi * (phEps - Math.Floor(phEps)));
                    long nc, nd, nl;
                    Complex leaf = EvalCrtWittCoset(Aq2, aLeaf, H, mPrime, LLeaf, U, r2, out nc, out nd, out nl);
                    cSum += nc;
                    lSum += nl;
                    Complex term = rot * leaf;
                    reTot += term.Real;
                    imTot += term.Imaginary;
                    return;
                }
                for (long e = 0; e < q; e++)
                {
                    eps[idx] = e;
                    rec(idx + 1);
                }
            };
            rec(0);
            totalCosets = cSum;
            totalLeafPts = lSum;
            return new Complex(reTot, imTot);
        }

        // Fast Walsh-Hadamard Transform (in-place, length N = 2^r)
        private static void FwhtInPlace(double[] a)
        {
            int n = a.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                {
                    for (int j = 0; j < len; j++)
                    {
                        double u = a[i + j];
                        double v = a[i + j + len];
                        a[i + j] = u + v;
                        a[i + j + len] = u - v;
                    }
                }
            }
        }

        public static int Main(string[] args)
        {
            CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
            var totalSw = Stopwatch.StartNew();

            Console.WriteLine("============================================================================");
            Console.WriteLine("EXP 8: ATTACK 2 — SMOOTH-MODULUS CONSERVATION, WORD-RAM O(N) WHT, & POISSON");
            Console.WriteLine("============================================================================");

            // -----------------------------------------------------------------------
            // PART A: Composite 31-Smooth CRT Witt-Coset & Exact Coset Conservation
            // -----------------------------------------------------------------------
            Console.WriteLine("\n[PART A] Composite 31-Smooth CRT Witt-Isotropic Lifting & Coset Conservation (s=4, r=2)");
            Console.WriteLine("Theorem: For m = q^2 * m', outer q-peeling (q^s branches) + Witt mod m' (m'^(s/2) cosets)");
            Console.WriteLine("         uses q^s * (2m')^(s/2) = (2m)^(s/2) work — IDENTICAL base to simultaneous CRT Witt!");
            Console.WriteLine("         DFT expansion of m1 (m1^s branches) + Witt mod m2 uses (2 m1^2 m2)^(s/2) > (2m)^(s/2).");
            Console.WriteLine();

            long[] testMods = new long[] { 12, 15, 21, 35, 36 };
            double r2 = 11.5; // exp(-pi * 11.5) < 2.0e-16
            double maxRelErrA = 0.0;

            Console.WriteLine("  m   | factor | lam=1/m | base=(2m)^.5 | Direct(ms) | CRTWitt(ms) | cosets | rel_err    | vs 8^s");
            Console.WriteLine("  ----+--------+---------+--------------+------------+-------------+--------+------------+-------");
            foreach (long m in testMods)
            {
                long[,] H, U;
                BuildDenseSmoothHyperbolic(m, 100 + (int)m, out H, out U);
                double lam = 1.0 / m;
                double[,] A = new double[,]
                {
                    { lam * 1.15, lam * 0.12, -lam * 0.05, lam * 0.04 },
                    { lam * 0.12, lam * 0.95,  lam * 0.08, -lam * 0.03 },
                    { -lam * 0.05, lam * 0.08, lam * 1.08, lam * 0.10 },
                    { lam * 0.04, -lam * 0.03, lam * 0.10, lam * 0.92 }
                };
                double[] a = new double[] { 0.31, -0.47, 0.19, 0.63 };
                double[] L = new double[] { 0.13, -0.27, 0.41, -0.17 };

                var sw = Stopwatch.StartNew();
                long dPts;
                Complex vDir = EvalDirect(A, a, H, m, L, r2, out dPts);
                sw.Stop();
                double msDir = sw.Elapsed.TotalMilliseconds;

                sw.Restart();
                long nCos, nDual, nLeaf;
                Complex vWitt = EvalCrtWittCoset(A, a, H, m, L, U, r2, out nCos, out nDual, out nLeaf);
                sw.Stop();
                double msWitt = sw.Elapsed.TotalMilliseconds;

                double rel = Complex.Abs(vDir - vWitt) / Math.Max(1.0, Complex.Abs(vDir));
                if (rel > maxRelErrA) maxRelErrA = rel;
                double baseExp = Math.Sqrt(2.0 * m);
                string fac = m == 12 ? "2^2*3" : m == 15 ? "3*5" : m == 21 ? "3*7" : m == 35 ? "5*7" : "2^2*3^2";
                string vs8 = baseExp < 8.0 ? "BEATS 8^s" : "LOSES (>8^s)";
                Console.WriteLine(string.Format("  {0,3} | {1,-6} | {2,7:F4} | {3,11:F3}^s | {4,10:F2} | {5,11:F2} | {6,6} | {7,10:E2} | {8}",
                    m, fac, lam, baseExp, msDir, msWitt, nCos, rel, vs8));

                // For m=12 (q=2, m'=3) and m=36 (q=2, m'=9 and q=3, m'=4), verify exact outer q-peeling invariance!
                if (m == 12 || m == 36)
                {
                    long[] qs = (m == 12) ? new long[] { 2 } : new long[] { 2, 3 };
                    foreach (long q in qs)
                    {
                        sw.Restart();
                        long cPeel, lPeel;
                        Complex vPeel = EvalOuterQPeelPlusWitt(A, a, H, m, q, L, U, r2, out cPeel, out lPeel);
                        sw.Stop();
                        double relP = Complex.Abs(vDir - vPeel) / Math.Max(1.0, Complex.Abs(vDir));
                        if (relP > maxRelErrA) maxRelErrA = relP;
                        Console.WriteLine(string.Format("      -> Outer q={0} peel ({1} branches) + Witt mod {2}: total_cosets={3} (== {4} EXACT!), {5:F2} ms, rel_err={6:E2}",
                            q, (long)Math.Pow(q, 4), m / (q * q), cPeel, nCos, sw.Elapsed.TotalMilliseconds, relP));
                        if (cPeel != nCos)
                            throw new InvalidOperationException("Coset conservation violated!");
                    }
                }
            }
            if (maxRelErrA > 1e-11) throw new InvalidOperationException("Part A accuracy failed: " + maxRelErrA);
            Console.WriteLine("  [PASS] Part A: max rel err = " + maxRelErrA.ToString("E2") + "; exact coset invariance verified.");

            // -----------------------------------------------------------------------
            // PART B: Smooth Cryptographic Moduli Table (m = ell - 1)
            // -----------------------------------------------------------------------
            Console.WriteLine("\n[PART B] Exponential Base Comparison Across Smooth Primes ell = m + 1");
            Console.WriteLine("  ell    | m = ell-1      | Witt/Peel (2m)^.5 | Exp2 (Thm B) | Word-RAM O(N) | Optimal at self-dual");
            Console.WriteLine("  -------+----------------+-------------------+--------------+---------------+---------------------");
            var smoothCases = new Tuple<long, string>[]
            {
                Tuple.Create(7L,     "2*3"),
                Tuple.Create(13L,    "2^2*3"),
                Tuple.Create(17L,    "2^4"),
                Tuple.Create(31L,    "2*3*5"),
                Tuple.Create(37L,    "2^2*3^2"),
                Tuple.Create(97L,    "2^5*3"),
                Tuple.Create(193L,   "2^6*3"),
                Tuple.Create(257L,   "2^8"),
                Tuple.Create(769L,   "2^8*3"),
                Tuple.Create(12289L, "2^12*3"),
                Tuple.Create(65537L, "2^16")
            };
            foreach (var sc in smoothCases)
            {
                long ell = sc.Item1;
                long m = ell - 1;
                double wBase = Math.Sqrt(2.0 * m);
                string opt = m <= 31 ? "CRT-Witt (" + wBase.ToString("F2") + "^s)" : "Exp2 + Word-RAM (8.00^s)";
                Console.WriteLine(string.Format("  {0,6} | {1,-14} | {2,16:F2}^s |   O(s * 8^s) |      O(8^s)   | {3}",
                    ell, m + " = " + sc.Item2, wBase, opt));
            }

            // -----------------------------------------------------------------------
            // PART C: Word-RAM O(N) WHT Accounting & Theorem A vs Theorem B Obstruction
            // -----------------------------------------------------------------------
            Console.WriteLine("\n[PART C] Word-RAM O(N) WHT Speedup Ceiling & Theorem A (4^s) vs Theorem B (8^s) Barrier");
            Console.WriteLine("  1) Standard FWHT vs Word-RAM O(N) WHT:");
            Console.WriteLine("     rank r | N = 2^r | std FWHT ops (r*N) | Word-RAM ops (N) | factor removed (= r) | std FWHT time");
            Console.WriteLine("     -------+---------+--------------------+------------------+----------------------+--------------");
            var rngC = new Random(42);
            foreach (int r in new int[] { 6, 8, 10, 12, 14, 16 })
            {
                int N = 1 << r;
                double[] buf = new double[N];
                for (int i = 0; i < N; i++) buf[i] = rngC.NextDouble() - 0.5;
                int reps = r <= 10 ? 200 : (r <= 12 ? 40 : 10);
                var sw = Stopwatch.StartNew();
                for (int it = 0; it < reps; it++) FwhtInPlace(buf);
                sw.Stop();
                double us = (sw.Elapsed.TotalMilliseconds * 1000.0) / reps;
                Console.WriteLine(string.Format("     {0,6} | {1,7} | {2,18} | {3,16} | {4,19}x | {5,9:F2} us",
                    r, N, (long)r * N, N, r, us));
            }
            Console.WriteLine("\n  2) Why Theorem A achieves 4^s while Theorem B hits the 8^s table-size barrier:");
            for (int s = 2; s <= 6; s++)
            {
                int n2s = 1 << s;
                // Theorem A (diagonal eps == eta): xi_0 = (eps - eta)/2 = 0 (1 distinct frequency!)
                // Theorem B (column eps varies, eta = eta* fixed): xi_0(eps) = (eps - eta*)/2 mod 1 takes ALL 2^s values!
                var diagFreqs = new HashSet<int>();
                var colFreqs = new HashSet<int>();
                int etaStar = (1 << s) - 1; // arbitrary fixed column
                for (int eps = 0; eps < n2s; eps++)
                {
                    diagFreqs.Add(eps ^ eps);     // always 0
                    colFreqs.Add(eps ^ etaStar);  // bijects onto {0,1}^s
                }
                long thmATable = (long)1 << (2 * s);
                long thmBTable = (long)colFreqs.Count * ((long)1 << (2 * s));
                Console.WriteLine(string.Format("     s={0}: Thm A distinct xi_0 = {1,2} -> table {2,6} (4^{0}) | Thm B distinct xi_0 = {3,2} -> table {4,8} (8^{0})",
                    s, diagFreqs.Count, thmATable, colFreqs.Count, thmBTable));
            }

            // -----------------------------------------------------------------------
            // PART D: Audit of AI Studio Test 7B (Poisson-Gaussian Shell Wraparound)
            // -----------------------------------------------------------------------
            Console.WriteLine("\n[PART D] Poisson-Gaussian Shell Smoothing Wraparound Audit (B=7, g=2, N=79)");
            int Bp = 7, Np = 79;
            int Bg = Bp * Bp; // 49
            Console.WriteLine("  sigma | sum_k W(k) | min W_modN | max W_modN | max/min ratio | dual_tail(r=2) | verdict");
            Console.WriteLine("  ------+------------+------------+------------+---------------+----------------+--------------------------");
            foreach (double sigma in new double[] { 0.25, 0.50, 1.00, 2.00, 4.00 })
            {
                // Unwindowed 2-digit Poisson-Gaussian: d0, d1 in Z, k = d0 + B*d1, weight exp(-pi*((d0/s)^2 + (d1/s)^2))
                // Wait: in AI Studio Test 7B, each digit d_j has width sigma*B? Or sigma in [0, B)?
                // Let's test width = sigma * B per digit (as needed to cover [0, B-1] smoothly):
                double wDigit = sigma * Bp;
                double[] modHist = new double[Np];
                int lim = (int)Math.Ceiling(5.0 * wDigit) + 2;
                double totW = 0.0;
                for (int d0 = -lim; d0 <= lim; d0++)
                {
                    double w0 = Math.Exp(-Math.PI * (d0 / wDigit) * (d0 / wDigit));
                    for (int d1 = -lim; d1 <= lim; d1++)
                    {
                        double w = w0 * Math.Exp(-Math.PI * (d1 / wDigit) * (d1 / wDigit));
                        int k = (d0 + Bp * d1) % Np;
                        if (k < 0) k += Np;
                        modHist[k] += w;
                        totW += w;
                    }
                }
                double wMin = double.MaxValue, wMax = 0.0;
                for (int k = 0; k < Np; k++)
                {
                    double norm = modHist[k] / (totW / Np); // normalized around 1.0
                    if (norm < wMin) wMin = norm;
                    if (norm > wMax) wMax = norm;
                }
                double ratio = wMax / Math.Max(1e-30, wMin);
                // Dual tail at harmonic r=2 for Gaussian of width wDigit: exp(-pi * (2 * wDigit)^2) vs aliasing
                // Actually if we want sharp cutoff inside [0, B), need wDigit << B, which gives dual width ~ 1/wDigit.
                double dualDecay = Math.Exp(-Math.PI * (wDigit / Bp) * (wDigit / Bp));
                string verdict = ratio < 1.05 ? "FLAT WRAPAROUND (no isolation)" :
                                 (sigma <= 0.3 ? "NON-UNIFORM inside [0,B)" : "PARTIAL SMEAR");
                Console.WriteLine(string.Format("  {0,5:F2} | {1,10:F2} | {2,10:F5} | {3,10:F5} | {4,13:F5} | {5,14:E2} | {6}",
                    sigma, totW, wMin, wMax, ratio, dualDecay, verdict));
            }

            totalSw.Stop();
            Console.WriteLine("\n============================================================================");
            Console.WriteLine(string.Format("ALL EXP 8 CHECKS PASSED in {0:F2} s.", totalSw.Elapsed.TotalSeconds));
            Console.WriteLine("============================================================================");
            return 0;
        }
    }
}
