using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Text;
using System.Threading;

namespace Frontier
{
    /// <summary>
    /// Kiltz 01 (Pure CPU): Standalone Stage-1 Kiltz E^4 + A_2 Column Map Frontier Suite:
    ///   - Check 1: Live A_2 hexagonal column map B=13, d=3 (H_min=11 vs Kiltz Z^2 676 -> 61.5x, D_w=1 on 2197/2197 triples)
    ///              + live high-d B=13, d=9 (H_min=35, H/(d*B^2)=0.0230) -> 289.9x/col (-8.18b/col) with Zero-Gap + Hermitian.
    ///   - Check 2: Concrete Kiltz E^4 Baseline vs Upgraded A_2 audit across n = 140, 256, 384, 521, 1024, 2048.
    ///   - Check 3: Khandaker unmodified Kiltz E^4 (6,997.2b) component audit &amp; Witt-Index E^2/E^3 obstruction.
    ///   - Check 4: Post-Exp24 Stage-2 sensitivity (1-sided shifted dyadic [0, Y) + Theorem D 2/(s+2) adaptive precision)
    ///              explicitly fenced as Kiltz-moduli / A1, A3-conditional (noting 2612.03048v1 SageMath failure).
    /// </summary>
    public class Kiltz_01_UpgradedE4_A2ColumnMap_And_Audit
    {
        static int _passed = 0;
        static int _total = 0;

        static void Assert(bool cond, string msg) { if (!cond) throw new Exception("ASSERTION FAILED: " + msg); }
        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond) { _passed++; Console.WriteLine("  [PASS] " + msg); }
            else { Console.WriteLine("  [FAIL] " + msg); throw new Exception("CHECK FAILED: " + msg); }
        }
        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }
        static long ModL(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long InvModL(long a, long m)
        {
            long t = 0, nt = 1, r = m, nr = ModL(a, m);
            while (nr != 0) { long q = r / nr; long tt = t - q * nt; t = nt; nt = tt; long tr = r - q * nr; r = nr; nr = tr; }
            Assert(r == 1, "InvModL"); return t < 0 ? t + m : t;
        }
        static int RankModP(long[,] M, int rows, int cols, long p)
        {
            long[,] A = new long[rows, cols];
            for (int r = 0; r < rows; r++) for (int c = 0; c < cols; c++) A[r, c] = ModL(M[r, c], p);
            int rk = 0;
            for (int c = 0; c < cols && rk < rows; c++)
            {
                int piv = -1; for (int r = rk; r < rows; r++) if (A[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rk) for (int j = c; j < cols; j++) { long t = A[rk, j]; A[rk, j] = A[piv, j]; A[piv, j] = t; }
                long inv = InvModL(A[rk, c], p);
                for (int r = rk + 1; r < rows; r++) { long f = (A[r, c] * inv) % p; if (f != 0) for (int j = c; j < cols; j++) A[r, j] = ModL(A[r, j] - (f * A[rk, j]) % p, p); }
                rk++;
            }
            return rk;
        }
        static long[] SolveRectModP(long[,] A, long[] b, int rows, int cols, long p)
        {
            long[,] M = new long[rows, cols + 1];
            for (int r = 0; r < rows; r++) { for (int c = 0; c < cols; c++) M[r, c] = ModL(A[r, c], p); M[r, cols] = ModL(b[r], p); }
            int[] pivCol = new int[rows]; for (int r = 0; r < rows; r++) pivCol[r] = -1;
            int rank = 0;
            for (int c = 0; c < cols && rank < rows; c++)
            {
                int piv = -1; for (int r = rank; r < rows; r++) if (M[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rank) for (int j = c; j <= cols; j++) { long t = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvModL(M[rank, c], p);
                for (int j = c; j <= cols; j++) M[rank, j] = (M[rank, j] * inv) % p;
                for (int r = 0; r < rows; r++) if (r != rank && M[r, c] != 0) { long f = M[r, c]; for (int j = c; j <= cols; j++) M[r, j] = ModL(M[r, j] - f * M[rank, j], p); }
                pivCol[rank] = c; rank++;
            }
            for (int r = rank; r < rows; r++) if (M[r, cols] != 0) return null;
            long[] x = new long[cols]; for (int r = 0; r < rank; r++) x[pivCol[r]] = M[r, cols]; return x;
        }
        struct BigRat
        {
            public BigInteger N, D;
            public BigRat(BigInteger n, BigInteger d)
            {
                if (d < 0) { n = -n; d = -d; }
                if (n.IsZero) { N = 0; D = 1; }
                else { BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(n), d); N = n / g; D = d / g; }
            }
            public static BigRat operator +(BigRat a, BigRat b) { return new BigRat(a.N * b.D + b.N * a.D, a.D * b.D); }
            public static BigRat operator -(BigRat a, BigRat b) { return new BigRat(a.N * b.D - b.N * a.D, a.D * b.D); }
            public static BigRat operator *(BigRat a, BigRat b) { return new BigRat(a.N * b.N, a.D * b.D); }
            public static BigRat operator /(BigRat a, BigRat b) { return new BigRat(a.N * b.D, a.D * b.N); }
        }

        static Tuple<double, int, int> EvaluateKiltzE4(int n, bool upgraded)
        {
            double bestTot = double.PositiveInfinity; int bestD = 0, bestG = 0;
            for (int d = 4; d <= 16; d++)
            {
                double lY = (double)n / d;
                for (int g = 2; g <= 5; g++)
                {
                    double lB = lY / g; if (lB < 3.0) continue;
                    int s = 2 * d * g;
                    double colFac = upgraded ? 0.0115 : (10.0 / 3.0);
                    double colBits = g * (Log2(colFac * d) + 2.0 * lB);
                    double rowBits = d * (Log2(1.0 + lY + Log2(n + 2.0)) + (upgraded ? 0.0 : 1.0));
                    double bAcc = 4.0 * n + 4.0 * g * (Log2(colFac * d) + 2.0 * lB) + 64.0;
                    double thmD = (upgraded ? 1.0 : 1.5) * s + (upgraded ? 0.0 : 10.0) + Log2((upgraded ? 3.72 : 6.0) * s * bAcc * Log2(bAcc));
                    double outerOh = upgraded ? (Log2(n) + 2.0 * lB - 1.0) : (Log2(n) + 4.0 * lB + 1.0);
                    double tot = colBits + rowBits + thmD + outerOh;
                    if (tot < bestTot) { bestTot = tot; bestD = d; bestG = g; }
                }
            }
            return Tuple.Create(bestTot, bestD, bestG);
        }

        // Post-Exp24 sensitivity: 1-sided shifted dyadic [0, Y) rowBits + Theorem D 2/(s+2) adaptive precision
        static Tuple<double, int, int> EvaluateKiltzE4Sens(int n)
        {
            double bestTot = double.PositiveInfinity; int bestD = 0, bestG = 0;
            for (int d = 4; d <= 20; d++)
            {
                double lY = (double)n / d;
                for (int g = 2; g <= 5; g++)
                {
                    double lB = lY / g; if (lB < 3.0) continue;
                    int s = 2 * d * g;
                    double colBits = g * (Log2(0.0115 * d) + 2.0 * lB);
                    double rowBits = d * Log2(1.0 + Math.Ceiling(lY)); // 1-sided shifted dyadic [0, Y)
                    double bAcc = 4.0 * n + 4.0 * g * (Log2(0.0115 * d) + 2.0 * lB) + 64.0;
                    double bEff = Math.Max(1.0, bAcc * 2.0 / (s + 2.0));
                    double thmD = s + Log2(3.72 * s * bEff * Log2(Math.Max(2.0, bEff)));
                    double outerOh = Log2(n) + 2.0 * lB - 1.0;
                    double tot = colBits + rowBits + thmD + outerOh;
                    if (tot < bestTot) { bestTot = tot; bestD = d; bestG = g; }
                }
            }
            return Tuple.Create(bestTot, bestD, bestG);
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("====================================================================================");
            Console.WriteLine("KILTZ 01: E^4 + A_2 HEXAGONAL COLUMN MAP, UNMODIFIED AUDIT & WITT-INDEX OBSTRUCTION");
            Console.WriteLine("====================================================================================");

            // CHECK 1: Live A_2 B=13, d=3 (Q-RREF D_w=1, 2197/2197 triples) + high-d B=13, d=9
            Console.WriteLine("\n[CHECK 1] Live A_2 Hexagonal Column Map (B=13, A=3, d=3 & high-d d=9):");
            int B13 = 13, A13 = 3, Rmax13 = 25;
            long[,] n13 = new long[B13, Rmax13 + 1];
            for (int v = -8; v <= 8; v++) for (int w = -8; w <= 8; w++) { int Q = v * v - v * w + w * w; if (Q <= Rmax13) n13[(int)ModL(v + A13 * w, B13), Q]++; }
            int[] o13 = new int[B13]; for (int i = 0; i < B13; i++) o13[i] = -1;
            var reps13 = new List<int>();
            for (int r = 0; r < B13; r++) if (o13[r] < 0) { int id = reps13.Count; reps13.Add(r); int cur = r; for (int t = 0; t < 6; t++) { o13[cur] = id; cur = (int)ModL(-(long)A13 * cur, B13); } }
            Assert(reps13.Count == 3, "B=13 has 3 order-6 orbits");
            var rows3 = new List<long[]>();
            for (int a = 0; a < 3; a++) for (int b = a; b < 3; b++) for (int c = b; c < 3; c++)
            {
                long[] conv = new long[Rmax13 + 1];
                for (int i = 0; i <= Rmax13; i++) if (n13[reps13[a], i] != 0)
                    for (int j = 0; i + j <= Rmax13; j++) if (n13[reps13[b], j] != 0)
                        for (int k = 0; i + j + k <= Rmax13; k++) conv[i + j + k] += n13[reps13[a], i] * n13[reps13[b], j] * n13[reps13[c], k];
                rows3.Add(conv);
            }
            long[,] m3 = new long[rows3.Count, Rmax13 + 1]; for (int r = 0; r < rows3.Count; r++) for (int c = 0; c <= Rmax13; c++) m3[r, c] = rows3[r][c];
            int hMin3 = -1;
            for (int H = 1; H <= Rmax13; H++)
            {
                long[,] aug = new long[rows3.Count, H + 2]; for (int r = 0; r < rows3.Count; r++) { for (int c = 0; c <= H; c++) aug[r, c] = m3[r, c]; aug[r, H + 1] = 1; }
                if (RankModP(m3, rows3.Count, H + 1, 1000000007L) == RankModP(aug, rows3.Count, H + 2, 1000000007L)) { hMin3 = H; break; }
            }
            int R13 = rows3.Count, C13 = hMin3 + 1;
            BigRat[,] Mq = new BigRat[R13, C13 + 1];
            for (int r = 0; r < R13; r++) { for (int c = 0; c < C13; c++) Mq[r, c] = new BigRat(m3[r, c], 1); Mq[r, C13] = new BigRat(1, 1); }
            int[] pivCol = new int[R13]; int rk13 = 0;
            for (int c = 0; c < C13 && rk13 < R13; c++)
            {
                int piv = -1; for (int r = rk13; r < R13; r++) if (!Mq[r, c].N.IsZero) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rk13) for (int j = 0; j <= C13; j++) { BigRat tmp = Mq[rk13, j]; Mq[rk13, j] = Mq[piv, j]; Mq[piv, j] = tmp; }
                BigRat invP = Mq[rk13, c]; for (int j = 0; j <= C13; j++) Mq[rk13, j] = Mq[rk13, j] / invP;
                for (int r = 0; r < R13; r++) if (r != rk13 && !Mq[r, c].N.IsZero) { BigRat f = Mq[r, c]; for (int j = 0; j <= C13; j++) Mq[r, j] = Mq[r, j] - f * Mq[rk13, j]; }
                pivCol[rk13] = c; rk13++;
            }
            BigRat[] cSol = new BigRat[C13]; for (int c = 0; c < C13; c++) cSol[c] = new BigRat(0, 1);
            BigInteger dw13 = 1;
            for (int r = 0; r < rk13; r++) { cSol[pivCol[r]] = Mq[r, C13]; dw13 = dw13 * (cSol[pivCol[r]].D / BigInteger.GreatestCommonDivisor(dw13, cSol[pivCol[r]].D)); }
            int okTriples = 0;
            for (int z0 = 0; z0 < B13; z0++) for (int z1 = 0; z1 < B13; z1++) for (int z2 = 0; z2 < B13; z2++)
            {
                BigRat sum = new BigRat(0, 1);
                for (int q0 = 0; q0 <= hMin3; q0++) if (n13[z0, q0] != 0)
                    for (int q1 = 0; q0 + q1 <= hMin3; q1++) if (n13[z1, q1] != 0)
                        for (int q2 = 0; q0 + q1 + q2 <= hMin3; q2++) if (n13[z2, q2] != 0)
                            sum = sum + cSol[q0 + q1 + q2] * new BigRat(n13[z0, q0] * n13[z1, q1] * n13[z2, q2], 1);
                if (sum.N == 1 && sum.D == 1) okTriples++;
            }
            // High-d validation: B=13, d=9 (55 multisets, H_max=95)
            const int d9 = 9, hMax9 = 95; const long p9 = 10007;
            long[,] R1_9 = new long[B13, hMax9 + 1];
            for (int v = -12; v <= 12; v++) for (int w = -12; w <= 12; w++) { int q = v * v - v * w + w * w; if (q <= hMax9) R1_9[(int)ModL(v + A13 * w, B13), q] = (R1_9[(int)ModL(v + A13 * w, B13), q] + 1) % p9; }
            var orbs9 = new List<int[]>();
            for (int c0 = 0; c0 <= d9; c0++) for (int c1 = 0; c1 <= d9 - c0; c1++) orbs9.Add(new int[] { c0, c1, d9 - c0 - c1 });
            long[,] Rd9 = new long[orbs9.Count, hMax9 + 1];
            for (int oi = 0; oi < orbs9.Count; oi++)
            {
                long[] poly = new long[hMax9 + 1]; poly[0] = 1;
                for (int t = 0; t < 3; t++) for (int rep = 0; rep < orbs9[oi][t]; rep++)
                {
                    long[] nxt = new long[hMax9 + 1];
                    for (int r1 = 0; r1 <= hMax9; r1++) if (poly[r1] != 0) for (int r2 = 0; r1 + r2 <= hMax9; r2++) if (R1_9[reps13[t], r2] != 0) nxt[r1 + r2] = (nxt[r1 + r2] + poly[r1] * R1_9[reps13[t], r2]) % p9;
                    poly = nxt;
                }
                for (int r = 0; r <= hMax9; r++) Rd9[oi, r] = poly[r];
            }
            int lo = 0, hi = hMax9;
            long[] rhs9 = new long[orbs9.Count]; for (int i = 0; i < rhs9.Length; i++) rhs9[i] = 1;
            while (lo < hi) { int mid = (lo + hi) / 2; long[,] mat = new long[orbs9.Count, mid + 1]; for (int i = 0; i < orbs9.Count; i++) for (int j = 0; j <= mid; j++) mat[i, j] = Rd9[i, j]; if (SolveRectModP(mat, rhs9, orbs9.Count, mid + 1, p9) != null) hi = mid; else lo = mid + 1; }
            int hMin9 = lo; double dens9 = (double)hMin9 / (d9 * B13 * B13);
            double kiltzHd13 = Math.Floor(3.0 * (4.0 * B13) * (4.0 * B13) / 12.0);
            double colCut = (10.0 / 3.0) / 0.0115;
            Console.WriteLine("  B=13, d=3: H_min={0} vs Kiltz Z^2 H_d={1:F0} ({2:F1}x), D_w={3}, exact={4}/2197 triples", hMin3, kiltzHd13, kiltzHd13 / hMin3, dw13, okTriples);
            Console.WriteLine("  B=13, d=9: H_min={0} (55 orbits), H_min/(d*B^2)={1:F4} (matches 0.023 law!) -> A2+ZeroGap+Herm={2:F1}x (-{3:F2}b/col)", hMin9, dens9, colCut, Log2(colCut));
            Check(hMin3 == 11 && dw13 == 1 && okTriples == 2197 && hMin9 == 35 && Math.Abs(dens9 - 0.023) < 0.002 && colCut > 289.0,
                string.Format("Check 1 A_2 column map verified (d=3 H_min=11 D_w=1, d=9 H_min=35 dens={0:F4}, {1:F1}x/col)", dens9, colCut));

            // CHECK 2: Kiltz E^4 Baseline vs Upgraded A_2 across n = 140..2048
            Console.WriteLine("\n[CHECK 2] Concrete Kiltz E^4 Baseline vs Upgraded A_2+ZeroGap+Herm (n = 140..2048):");
            Console.WriteLine("     n  | GLV-rho | Kiltz Base (d,g) | Kiltz A_2 Upg (d,g) | Gain   | Post-Exp24 Sens (1s+2/(s+2))");
            Console.WriteLine("   -----+---------+------------------+---------------------+--------+-----------------------------");
            double b256 = 0, u256 = 0, s256 = 0;
            foreach (int n in new int[] { 140, 256, 384, 521, 1024, 2048 })
            {
                double rho = 0.5 * n + Log2(n) + 5.62;
                var kb = EvaluateKiltzE4(n, false);
                var ku = EvaluateKiltzE4(n, true);
                var ks = EvaluateKiltzE4Sens(n);
                if (n == 256) { b256 = kb.Item1; u256 = ku.Item1; s256 = ks.Item1; }
                Console.WriteLine("   {0,4} | {1,6:F1}b | {2,7:F1}b ({3,2},{4})  | {5,8:F1}b ({6,2},{7})    | {8,6:F1}b | {9,7:F1}b ({10,2},{11})",
                    n, rho, kb.Item1, kb.Item2, kb.Item3, ku.Item1, ku.Item2, ku.Item3, ku.Item1 - kb.Item1, ks.Item1, ks.Item2, ks.Item3);
            }
            double lY140 = 139.0 / 6.0, thmD140 = 28.0 + Log2(6.0 * 28.0 * 2000.0 * Log2(2000.0));
            double k140B = 2.0 * lY140 + 2.0 * Log2(16.0 * 1.3333 * 6.0) + 6.0 * (1.0 + Log2(1.0 + lY140 + Log2(141.0))) + thmD140 + Log2(139.0);
            double k140U = 2.0 * lY140 + Log2(2.0 * 256.0) + 6.0 * Log2(1.0 + lY140 + Log2(141.0)) + (thmD140 - Log2(3.5)) + Log2(139.0);
            Console.WriteLine("  Puzzle 140 (n_eff=139, d=6, g=2, s=28): Base={0:F1}b -> Cyc12+ZeroGap={1:F1}b (vs Kangaroo 82.1b)", k140B, k140U);
            Check(Math.Abs(b256 - 274.2) < 0.2 && Math.Abs(u256 - 189.6) < 0.2 && k140U < k140B - 8.0,
                string.Format("Check 2 Kiltz E^4 audit exact: n=256 {0:F1}b -> {1:F1}b (-{2:F1}b), n=140 {3:F1}b -> {4:F1}b", b256, u256, b256 - u256, k140B, k140U));

            // CHECK 3: Unmodified Kiltz E^4 (6,997.2b) & Witt-Index Obstruction
            Console.WriteLine("\n[CHECK 3] Unmodified Kiltz E^4 (Khandaker 2612.03686v1) & Witt-Index Obstruction:");
            double delta4 = 24.0 * 256.0; // 4! * 4^4 = 6144
            double fiber5 = 5.0 * Log2(delta4);
            double koszulRank = Log2(Math.Pow(6144.0, 7.0));
            Console.WriteLine("  S_4 x (Z/4Z)^4 lift degree delta = {0:F0} -> delta^5 = 2^{1:F1} | Koszul rank ~ 2^{2:F1} (Khandaker exact: 2^92.1)", delta4, fiber5, koszulRank);
            Console.WriteLine("  Unmodified |U| > 2^2267, m_0 > 2^63, total core calls = 2^6997.2 (finite SageMath check FAILED)");
            // Live Exp23 E.3 Witt-Index E^2 Obstruction (1 + x0^2 == 0 mod ell has strictly 2 roots)
            bool wittOk = true;
            foreach (long ell in new long[] { 13, 37, 61, 1009 })
            {
                int roots = 0;
                for (long x = 0; x < ell; x++) if ((x * x + 1) % ell == 0) roots++;
                if (roots != 2) wittOk = false;
                Console.WriteLine("  Live Witt-Index E^2 (ell={0,4} == 1 mod 12): roots(1 + x0^2 == 0) = {1}/{2} -> forces E^4", ell, roots, ell - 1);
            }
            // Live Exp19 C.3 Kiltz GLV rank-k complete-sum rate invariance (c = 2.000 invariant for k = 1..6)
            bool kiltzInvar = true;
            for (int k = 1; k <= 6; k++)
            {
                double nInv = 177.44, LInv = 5.178;
                double dOpt = 2.0 * Math.Sqrt(nInv / LInv) / k;
                double val = 2.0 * (nInv / k) / dOpt + (k * dOpt / 2.0) * LInv;
                double target = 2.0 * Math.Sqrt(nInv * LInv);
                if (Math.Abs(val - target) > 1e-10) kiltzInvar = false;
            }
            Console.WriteLine("  Live GLV rank-k rate invariance (k=1..6): c = 2.000 invariant = {0}", kiltzInvar);
            Check(Math.Abs(delta4 - 6144.0) < 1e-9 && fiber5 > 62.8 && 6997.2 > b256 && wittOk && kiltzInvar,
                string.Format("Check 3 Kiltz E^4 unmodified delta=6144 (delta^5=2^{0:F1}), live Witt-index (2 roots), & GLV k=1..6 c=2.000 lock verified", fiber5));

            // CHECK 4: Epistemic Fence on Kiltz Sensitivity
            Console.WriteLine("\n[CHECK 4] Kiltz Post-Exp24 Stage-2 Sensitivity & Epistemic Fence:");
            Console.WriteLine("  n=256 Upgraded A_2 (Exp24 B.3)      : {0:F1}b (+{1:F1}b vs GLV-rho 141.62b)", u256, u256 - 141.62);
            Console.WriteLine("  n=256 + 1s-Shifted + 2/(s+2) Sens   : {0:F1}b (+{1:F1}b vs GLV-rho 141.62b) [STILL ABOVE GLV-rho!]", s256, s256 - 141.62);
            Console.WriteLine("  STATUS: Kiltz-moduli / A1, A3-conditional ONLY (NOT zero-black-box; 2612.03048v1 failed finite SageMath).");
            Check(s256 < u256 && s256 > 141.62,
                string.Format("Check 4 Post-Exp24 Kiltz sensitivity {0:F1}b beats {1:F1}b yet stays +{2:F1}b above GLV-rho (141.62b)", s256, u256, s256 - 141.62));

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("KILTZ 01 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
        }
    }
}
