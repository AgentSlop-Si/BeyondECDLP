using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

namespace GlvNetFwhtRankAndLift
{
    public struct BigRat
    {
        public BigInteger Num;
        public BigInteger Den;
        public BigRat(BigInteger num, BigInteger den)
        {
            if (den.IsZero) throw new DivideByZeroException();
            if (den.Sign < 0) { num = -num; den = -den; }
            if (num.IsZero) { Num = BigInteger.Zero; Den = BigInteger.One; }
            else
            {
                BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(num), den);
                Num = num / g; Den = den / g;
            }
        }
        public static BigRat Zero = new BigRat(BigInteger.Zero, BigInteger.One);
        public static BigRat One = new BigRat(BigInteger.One, BigInteger.One);
        public static BigRat FromLong(long v) { return new BigRat(new BigInteger(v), BigInteger.One); }
        public static BigRat operator +(BigRat a, BigRat b) { return new BigRat(a.Num * b.Den + b.Num * a.Den, a.Den * b.Den); }
        public static BigRat operator -(BigRat a, BigRat b) { return new BigRat(a.Num * b.Den - b.Num * a.Den, a.Den * b.Den); }
        public static BigRat operator *(BigRat a, BigRat b) { return new BigRat(a.Num * b.Num, a.Den * b.Den); }
        public static BigRat operator /(BigRat a, BigRat b) { return new BigRat(a.Num * b.Den, a.Den * b.Num); }
        public bool IsZero { get { return Num.IsZero; } }
    }

    public class Program
    {
        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        // Exact rank over Q via prime-modulo elimination (double-prime check)
        static int ExactRankModP(long[,] mat, int rows, int cols, long P)
        {
            long[,] A = new long[rows, cols];
            for (int r = 0; r < rows; r++)
                for (int c = 0; c < cols; c++)
                {
                    long v = mat[r, c] % P;
                    if (v < 0) v += P;
                    A[r, c] = v;
                }
            int rank = 0;
            for (int c = 0; c < cols && rank < rows; c++)
            {
                int piv = -1;
                for (int r = rank; r < rows; r++)
                {
                    if (A[r, c] != 0) { piv = r; break; }
                }
                if (piv < 0) continue;
                if (piv != rank)
                {
                    for (int j = c; j < cols; j++)
                    {
                        long t = A[rank, j]; A[rank, j] = A[piv, j]; A[piv, j] = t;
                    }
                }
                long inv = PowModLong(A[rank, c], P - 2, P);
                for (int r = rank + 1; r < rows; r++)
                {
                    long f = (A[r, c] * inv) % P;
                    if (f == 0) continue;
                    for (int j = c; j < cols; j++)
                    {
                        long val = (A[r, j] - f * A[rank, j]) % P;
                        if (val < 0) val += P;
                        A[r, j] = val;
                    }
                }
                rank++;
            }
            return rank;
        }

        static int ExactRank(long[,] mat, int r0, int r1, int c0, int c1)
        {
            int rows = r1 - r0;
            int cols = c1 - c0;
            if (rows == 0 || cols == 0) return 0;
            long[,] sub = new long[rows, cols];
            for (int i = 0; i < rows; i++)
                for (int j = 0; j < cols; j++)
                    sub[i, j] = mat[r0 + i, c0 + j];
            int rk1 = ExactRankModP(sub, rows, cols, 1000000007L);
            int rk2 = ExactRankModP(sub, rows, cols, 1000000009L);
            Assert(rk1 == rk2, "Rank prime discrepancy");
            return rk1;
        }

        // Part A: Build exact symbolic quadratic phase matrix C and real Gaussian A from kzoacn's eq:tatenet + eq:cone + eq:digits + eq:filter + eq:shortbox
        static void RunPartARankAndDecouplingAudit()
        {
            Console.WriteLine("\n--- PART A: Quadratic Form Rank & Block-Decoupling Audit (tate + shells + arithmetic + windows) ---");
            Console.WriteLine("  (s_base, h1, g_lvl) | S_tot (s_mac, s_sh, s_win) | rk(C) | rk(C_sh,off) | rk(C_mac,sh) | rk(C_sh,rest) | rk(A_sh-D)   | rk(A_sh,rest)");
            Console.WriteLine("--------------------+----------------------------+-------+--------------+--------------+---------------+--------------+--------------");

            int[][] configs = new int[][] {
                new int[] { 2, 1, 2 },
                new int[] { 3, 2, 2 },
                new int[] { 3, 2, 4 },
                new int[] { 4, 3, 4 },
                new int[] { 4, 3, 6 }
            };

            long B = 5;
            long Arad = 2;

            foreach (int[] cfg in configs)
            {
                int sBase = cfg[0];
                int h1 = cfg[1];
                int gLvl = cfg[2]; // e.g. 2g low shell levels
                int sMacro = sBase + 3 * h1; // x_base[sBase], l[h1], nu[h1], zTop[h1]
                int sShell = 2 * gLvl * h1;  // for each nu in 0..h1-1, each lvl in 0..gLvl-1: (v_{nu,lvl}, w_{nu,lvl})
                int sWin = 2 * h1;           // for each nu in 0..h1-1: (jWin_nu, kWin_nu)
                int sTot = sMacro + sShell + sWin;

                long[,] C = new long[sTot, sTot]; // cleared symmetric integer quadratic phase matrix
                long[,] A = new long[sTot, sTot]; // cleared symmetric integer real Gaussian matrix

                // Synthetic non-degenerate discrete log parameters for bases U_i and node log lambda mod (ell - 1)
                Random rng = new Random(sBase * 101 + h1 * 17 + gLvl * 7);
                long[] alphaLog = new long[sBase];
                for (int i = 0; i < sBase; i++) alphaLog[i] = 3 + rng.Next(40);
                long logLambda = 7;

                // Construct affine index weights w_{nu, i} for each quotient factor nu
                long[,] wCoeff = new long[h1, sBase];
                for (int nu = 0; nu < h1; nu++)
                    for (int i = 0; i < sBase; i++)
                        wCoeff[nu, i] = ((nu + i) % 3) + 1;

                // 1. Macro net / quotient G_v^* quadratic part + Tate triangular l_nu^2 + nu_nu^2 + l_nu * b_nu * (w_nu . alpha)
                for (int i = 0; i < sBase; i++)
                {
                    C[i, i] += 2 * alphaLog[i] + 5;
                    A[i, i] += 4;
                    for (int j = i + 1; j < sBase; j++)
                    {
                        long v = 1 + ((i + j) % 7);
                        C[i, j] += v;
                        C[j, i] += v;
                    }
                }
                for (int nu = 0; nu < h1; nu++)
                {
                    int idxL = sBase + nu;
                    int idxNu = sBase + h1 + nu;
                    C[idxL, idxL] += logLambda * 12; // from T_{l_nu}
                    C[idxNu, idxNu] += logLambda * 12; // from T_{nu_nu + 1}
                    A[idxL, idxL] += 4;
                    A[idxNu, idxNu] += 4;
                    int idxZtop = sBase + 2 * h1 + nu;
                    A[idxZtop, idxZtop] += 4;

                    // Linear functional coeff for k_nu in phase:
                    // Recall k_nu = sum_{lvl} B^lvl * (v_{nu,lvl} + Arad * w_{nu,lvl}) + B^{gLvl} * zTop_{nu}
                    // Helper array of k_nu variable weights:
                    List<int> kVars = new List<int>();
                    List<long> kWts = new List<long>();
                    long bPow = 1;
                    for (int lvl = 0; lvl < gLvl; lvl++)
                    {
                        int vIdx = sMacro + (nu * gLvl + lvl) * 2;
                        int wIdx = vIdx + 1;
                        kVars.Add(vIdx); kWts.Add(bPow);
                        kVars.Add(wIdx); kWts.Add(bPow * Arad);
                        bPow *= B;
                    }
                    kVars.Add(idxZtop); kWts.Add(bPow);

                    // Phase couplings involving k_nu:
                    // (a) k_nu * (nu_nu * logLambda) + k_nu * sum_i (alphaLog[i] * wCoeff[nu, i]) * x_i
                    for (int ki = 0; ki < kVars.Count; ki++)
                    {
                        int varK = kVars[ki];
                        long wtK = kWts[ki];
                        // Coupling with nu_nu
                        C[idxNu, varK] += logLambda * wtK;
                        C[varK, idxNu] += logLambda * wtK;
                        // Coupling with x_i
                        for (int i = 0; i < sBase; i++)
                        {
                            long cx = wCoeff[nu, i] * alphaLog[i] * wtK;
                            C[i, varK] += cx;
                            C[varK, i] += cx;
                        }
                    }

                    // (b) Window variables (jWin_nu, kWin_nu):
                    // In eq:shortbox: x_nu(z) = 8*K*nu_nu - 2 * k_nu (affine in nu_nu and k_nu)
                    // Real Gaussian: eps * x_nu(z)^2 in A
                    // Phase: jWin_nu * X_nu(z) + jWin_nu * kWin_nu in C, real jWin_nu^2 in A
                    int idxJwin = sMacro + sShell + 2 * nu;
                    int idxKwin = idxJwin + 1;
                    A[idxJwin, idxJwin] += 4;
                    C[idxJwin, idxKwin] += 3;
                    C[idxKwin, idxJwin] += 3;

                    // Couples jWin_nu to nu_nu and k_nu (via X_nu(z))
                    C[idxJwin, idxNu] += 5;
                    C[idxNu, idxJwin] += 5;
                    for (int ki = 0; ki < kVars.Count; ki++)
                    {
                        int varK = kVars[ki];
                        long wtK = kWts[ki];
                        C[idxJwin, varK] += 2 * wtK;
                        C[varK, idxJwin] += 2 * wtK;
                    }

                    // Real Gaussian coupling eps * x_nu(z)^2: rank-1 quadratic form in (nu_nu, k_nu) for each nu
                    // x_nu has coeff 8 on nu_nu and -2 on k_nu
                    A[idxNu, idxNu] += 64;
                    for (int ki = 0; ki < kVars.Count; ki++)
                    {
                        int v1 = kVars[ki];
                        long w1 = kWts[ki];
                        A[idxNu, v1] -= 16 * w1;
                        A[v1, idxNu] -= 16 * w1;
                        for (int kj = 0; kj < kVars.Count; kj++)
                        {
                            int v2 = kVars[kj];
                            long w2 = kWts[kj];
                            A[v1, v2] += 4 * w1 * w2;
                        }
                    }
                }

                // 2. Shell table filter (eq:filter) at each level lvl = 0..gLvl-1:
                // Phase frequency b_lvl * sum_nu (v_{nu, lvl}^2 + w_{nu, lvl}^2) -> PURELY DIAGONAL!
                // Real damping P_f * sum_nu (v_{nu, lvl}^2 + w_{nu, lvl}^2) -> PURELY DIAGONAL!
                for (int lvl = 0; lvl < gLvl; lvl++)
                {
                    long bLvl = 11 + 6 * lvl;
                    for (int nu = 0; nu < h1; nu++)
                    {
                        int vIdx = sMacro + (nu * gLvl + lvl) * 2;
                        int wIdx = vIdx + 1;
                        C[vIdx, vIdx] += bLvl;
                        C[wIdx, wIdx] += bLvl;
                        A[vIdx, vIdx] += 10;
                        A[wIdx, wIdx] += 10;
                    }
                }

                // Compute ranks of subblocks:
                // - C_{shell,shell} minus diagonal shell filter = 0 (strictly diagonal, rank 0)
                // - A_{shell,shell} minus diagonal shell filter = sum eps*w_nu*w_nu^t (exact rank <= h1)
                int shellStart = sMacro;
                int shellEnd = sMacro + sShell;
                long[,] cShellOff = new long[sShell, sShell];
                long[,] aShellNoFilt = new long[sShell, sShell];
                for (int i = 0; i < sShell; i++)
                    for (int j = 0; j < sShell; j++)
                    {
                        cShellOff[i, j] = (i == j) ? 0 : C[shellStart + i, shellStart + j];
                        aShellNoFilt[i, j] = A[shellStart + i, shellStart + j] - (i == j ? 10L : 0L);
                    }
                int rkC = ExactRank(C, 0, sTot, 0, sTot);
                int rkCshellOff = ExactRankModP(cShellOff, sShell, sShell, 1000000007L);
                int rkCmacSh = ExactRank(C, 0, sMacro, shellStart, shellEnd);
                // C_{shell, rest} where rest = [0..sMacro) U [shellEnd..sTot)
                long[,] cShRest = new long[sShell, sMacro + sWin];
                long[,] aShRest = new long[sShell, sMacro + sWin];
                for (int i = 0; i < sShell; i++)
                {
                    for (int j = 0; j < sMacro; j++)
                    {
                        cShRest[i, j] = C[shellStart + i, j];
                        aShRest[i, j] = A[shellStart + i, j];
                    }
                    for (int j = 0; j < sWin; j++)
                    {
                        cShRest[i, sMacro + j] = C[shellStart + i, shellEnd + j];
                        aShRest[i, sMacro + j] = A[shellStart + i, shellEnd + j];
                    }
                }
                int rkCshRest = ExactRankModP(cShRest, sShell, sMacro + sWin, 1000000007L);
                int rkAshellNoFilt = ExactRankModP(aShellNoFilt, sShell, sShell, 1000000007L);
                int rkAshRest = ExactRankModP(aShRest, sShell, sMacro + sWin, 1000000007L);

                Assert(rkCshellOff == 0, "C_{shell, shell} MUST be strictly diagonal!");
                Assert(rkCshRest <= h1, string.Format("Expected rk(C_sh,rest) <= h1={0}, got {1}", h1, rkCshRest));
                Assert(rkAshellNoFilt <= h1, string.Format("Expected rk(A_sh - D_filt) <= h1={0}, got {1}", h1, rkAshellNoFilt));
                Assert(rkAshRest <= h1, string.Format("Expected rk(A_sh,rest) <= h1={0}, got {1}", h1, rkAshRest));

                Console.WriteLine("  ({0,2}, {1,2}, {2,2})     | {3,2} ({4,2}, {5,2}, {6,2})    |  {7,3}  |     {8,3}      |      {9,3}     |      {10,3}      |     {11,3}     |     {12,3}",
                    sBase, h1, gLvl, sTot, sMacro, sShell, sWin, rkC, rkCshellOff, rkCmacSh, rkCshRest, rkAshellNoFilt, rkAshRest);
            }
            Console.WriteLine("[PASS] Confirmed: C_{{shell,shell}} is strictly diagonal (0 off-diag); A_{{shell}}-D_filt and all shell couplings have exact rank <= h1!");

            // Concrete Numerical Decoupling Verification (s_macro = 2, s_shell = 6 -> 8D Gaussian sum!)
            // Evaluate S_8D two ways: (1) full 8D bounded sum, (2) 2D macro x product of 6 independent 1D theta sums!
            int ss = 6;
            double[,] A_mac = new double[,] { { 1.4, 0.25 }, { 0.25, 1.3 } };
            double[,] C_mac = new double[,] { { 0.21, -0.09 }, { -0.09, 0.17 } };
            double[] a_shell = new double[] { 1.2, 1.5, 1.1, 1.35, 1.45, 1.25 };
            double[] c_shell = new double[] { 0.11, -0.19, 0.23, -0.07, 0.13, 0.29 };
            // Rank-1 cross coupling between z_macro and z_shell: z_sh[k] * (u^t z_mac)
            double[] uMac = new double[] { 0.31, -0.17 };
            double[] wSh = new double[] { 1.0, 2.0, 5.0, 10.0, 0.5, -0.3 };

            double directRe = 0.0, directIm = 0.0;
            int boxMac = 3; // 7^2 = 49 points
            int boxSh = 3;  // 7^6 = 117,649 points -> ~5.7M total 8D evaluations
            int totalSh = 1;
            for (int i = 0; i < ss; i++) totalSh *= (2 * boxSh + 1);
            int[] shVec = new int[ss];

            for (int m0 = -boxMac; m0 <= boxMac; m0++)
            {
                for (int m1 = -boxMac; m1 <= boxMac; m1++)
                {
                    double gMac = A_mac[0, 0] * m0 * m0 + 2 * A_mac[0, 1] * m0 * m1 + A_mac[1, 1] * m1 * m1;
                    if (gMac > 14.0) continue;
                    double qMac = C_mac[0, 0] * m0 * m0 + 2 * C_mac[0, 1] * m0 * m1 + C_mac[1, 1] * m1 * m1;
                    double linCoeff = uMac[0] * m0 + uMac[1] * m1;
                    double wMac = Math.Exp(-Math.PI * gMac);

                    for (int idx = 0; idx < totalSh; idx++)
                    {
                        int tmp = idx;
                        double gSh = 0.0, qSh = 0.0;
                        for (int k = 0; k < ss; k++)
                        {
                            int side = 2 * boxSh + 1;
                            int q = tmp / side;
                            int z = (tmp - q * side) - boxSh;
                            tmp = q;
                            gSh += a_shell[k] * z * z;
                            qSh += (c_shell[k] * z + wSh[k] * linCoeff) * z;
                        }
                        if (gMac + gSh > 14.0) continue;
                        double w = wMac * Math.Exp(-Math.PI * gSh);
                        double ph = 2.0 * Math.PI * (qMac + qSh);
                        directRe += w * Math.Cos(ph);
                        directIm += w * Math.Sin(ph);
                    }
                }
            }

            // Decoupled O(macro points * ss * (2*boxSh+1))!
            double decRe = 0.0, decIm = 0.0;
            for (int m0 = -boxMac; m0 <= boxMac; m0++)
            {
                for (int m1 = -boxMac; m1 <= boxMac; m1++)
                {
                    double gMac = A_mac[0, 0] * m0 * m0 + 2 * A_mac[0, 1] * m0 * m1 + A_mac[1, 1] * m1 * m1;
                    if (gMac > 14.0) continue;
                    double qMac = C_mac[0, 0] * m0 * m0 + 2 * C_mac[0, 1] * m0 * m1 + C_mac[1, 1] * m1 * m1;
                    double linCoeff = uMac[0] * m0 + uMac[1] * m1;

                    Complex prod = Math.Exp(-Math.PI * gMac) * new Complex(Math.Cos(2 * Math.PI * qMac), Math.Sin(2 * Math.PI * qMac));
                    for (int k = 0; k < ss; k++)
                    {
                        Complex sum1D = Complex.Zero;
                        for (int z = -boxSh; z <= boxSh; z++)
                        {
                            double g1 = a_shell[k] * z * z;
                            if (g1 > 14.0) continue;
                            double ph1 = 2.0 * Math.PI * (c_shell[k] * z * z + wSh[k] * linCoeff * z);
                            sum1D += Math.Exp(-Math.PI * g1) * new Complex(Math.Cos(ph1), Math.Sin(ph1));
                        }
                        prod *= sum1D;
                    }
                    decRe += prod.Real;
                    decIm += prod.Imaginary;
                }
            }

            double decErr = Math.Sqrt((directRe - decRe) * (directRe - decRe) + (directIm - decIm) * (directIm - decIm));
            Assert(decErr < 1e-12, "8D decoupling residual too large: " + decErr);
            Console.WriteLine("[PASS] Concrete 8D sum (2 macro x 6 shell dims): direct 8D vs decoupled 2D*(6x1D) diff = {0:E3}", decErr);
        }

        // Part B: NTT + QRR-RNS-CRT Acceleration of lifting.tex (Newton inversion + subproduct-tree eval/interpolation over Z/p^3 Z)
        static long PowModLong(long a, long e, long m)
        {
            long res = 1;
            long b = a % m;
            if (b < 0) b += m;
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        // 4 NTT-friendly primes < 2^30 (product ~ 2^{116.5} > 2 * 4096 * (12289^3)^2 ~ 2^{95})
        static readonly long[] NttPrimes = new long[] { 998244353L, 1004535809L, 469762049L, 167772161L };
        static readonly long[] NttRoots = new long[] { 3L, 3L, 3L, 3L };

        static void Ntt(long[] a, bool invert, long modP, long primRoot)
        {
            int n = a.Length;
            for (int i = 1, j = 0; i < n; i++)
            {
                int bit = n >> 1;
                for (; (j & bit) != 0; bit >>= 1) j ^= bit;
                j ^= bit;
                if (i < j) { long t = a[i]; a[i] = a[j]; a[j] = t; }
            }
            for (int len = 2; len <= n; len <<= 1)
            {
                long wlen = PowModLong(primRoot, (modP - 1) / len, modP);
                if (invert) wlen = PowModLong(wlen, modP - 2, modP);
                int half = len >> 1;
                for (int i = 0; i < n; i += len)
                {
                    long w = 1;
                    for (int j = 0; j < half; j++)
                    {
                        long u = a[i + j];
                        long v = (a[i + j + half] * w) % modP;
                        long s = u + v;
                        if (s >= modP) s -= modP;
                        long d = u - v;
                        if (d < 0) d += modP;
                        a[i + j] = s;
                        a[i + j + half] = d;
                        w = (w * wlen) % modP;
                    }
                }
            }
            if (invert)
            {
                long invN = PowModLong(n, modP - 2, modP);
                for (int i = 0; i < n; i++) a[i] = (a[i] * invN) % modP;
            }
        }

        // Exact RNS-CRT + NTT polynomial multiplication over Z / M_0 Z (M_0 = p^{e+1})
        class RnsPolyContext
        {
            public readonly BigInteger M0;
            public readonly int KPrimes;
            public readonly BigInteger Mcrt;
            public readonly BigInteger[] CrtCoeff;

            public RnsPolyContext(BigInteger m0, int maxPolyLen)
            {
                M0 = m0;
                BigInteger bound = (new BigInteger(maxPolyLen)) * m0 * m0;
                BigInteger M = BigInteger.One;
                int k = 0;
                while (M <= 2 * bound)
                {
                    M *= NttPrimes[k];
                    k++;
                }
                KPrimes = k;
                Mcrt = M;
                CrtCoeff = new BigInteger[k];
                for (int i = 0; i < k; i++)
                {
                    long mp = NttPrimes[i];
                    BigInteger Mj = M / mp;
                    long inv = PowModLong((long)(Mj % mp), mp - 2, mp);
                    CrtCoeff[i] = Mj * inv;
                }
            }

            public long[] PolyMulBigMod(long[] A, long[] B, int outLenCap)
            {
                if (A.Length <= 24 || B.Length <= 24)
                {
                    int rawLen = Math.Min(outLenCap, A.Length + B.Length - 1);
                    long[] resS = new long[rawLen];
                    long m0L = (long)M0;
                    for (int i = 0; i < A.Length; i++)
                    {
                        if (A[i] == 0) continue;
                        int jMax = Math.Min(B.Length, rawLen - i);
                        for (int j = 0; j < jMax; j++)
                        {
                            resS[i + j] = (resS[i + j] + (A[i] * B[j])) % m0L;
                        }
                    }
                    return resS;
                }

                int totalLen = A.Length + B.Length - 1;
                int n = 1;
                while (n < totalLen) n <<= 1;

                long[][] rem = new long[KPrimes][];
                for (int pi = 0; pi < KPrimes; pi++)
                {
                    long mp = NttPrimes[pi];
                    long rt = NttRoots[pi];
                    long[] fA = new long[n];
                    long[] fB = new long[n];
                    for (int i = 0; i < A.Length; i++) fA[i] = A[i] % mp;
                    for (int i = 0; i < B.Length; i++) fB[i] = B[i] % mp;
                    Ntt(fA, false, mp, rt);
                    Ntt(fB, false, mp, rt);
                    for (int i = 0; i < n; i++) fA[i] = (fA[i] * fB[i]) % mp;
                    Ntt(fA, true, mp, rt);
                    rem[pi] = fA;
                }

                int retLen = Math.Min(totalLen, outLenCap);
                long[] outRes = new long[retLen];
                for (int i = 0; i < retLen; i++)
                {
                    BigInteger acc = BigInteger.Zero;
                    for (int pi = 0; pi < KPrimes; pi++) acc += CrtCoeff[pi] * rem[pi][i];
                    acc %= Mcrt;
                    outRes[i] = (long)(acc % M0);
                }
                return outRes;
            }
        }

        static long ExtendedGcdInv(long a, long modM)
        {
            long t = 0, newT = 1;
            long r = modM, newR = a % modM;
            if (newR < 0) newR += modM;
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, "Attempt to invert non-unit mod M0");
            if (t < 0) t += modM;
            return t;
        }

        // Baseline O(K^2) schoolbook power series inverse mod t^n in Z/M0 Z
        static long[] SchoolbookSeriesInv(long[] f, int n, long M0)
        {
            long[] g = new long[n];
            g[0] = ExtendedGcdInv(f[0], M0);
            for (int j = 1; j < n; j++)
            {
                BigInteger s = BigInteger.Zero;
                int imax = Math.Min(j, f.Length - 1);
                for (int i = 1; i <= imax; i++)
                {
                    s += new BigInteger(f[i]) * g[j - i];
                }
                long sm = (long)(s % M0);
                long negSm = (M0 - sm) % M0;
                g[j] = (long)((new BigInteger(g[0]) * negSm) % M0);
            }
            return g;
        }

        // Fused RNS-CRT + NTT Newton power series inversion mod t^n in Z/M0 Z
        static long[] NttNewtonSeriesInv(RnsPolyContext ctx, long[] f, int n)
        {
            long M0 = (long)ctx.M0;
            long[] g = new long[] { ExtendedGcdInv(f[0], M0) };
            int cur = 1;
            while (cur < n)
            {
                int next = Math.Min(n, cur << 1);
                int fLen = Math.Min(f.Length, next);
                long[] fSlice = new long[fLen];
                Array.Copy(f, fSlice, fLen);

                long[] fg = ctx.PolyMulBigMod(fSlice, g, next);
                // twoMinusFg = 2 - fg (mod M0)
                long[] twoMinusFg = new long[fg.Length];
                for (int i = 0; i < fg.Length; i++) twoMinusFg[i] = (M0 - fg[i]) % M0;
                twoMinusFg[0] = (twoMinusFg[0] + 2) % M0;
                g = ctx.PolyMulBigMod(g, twoMinusFg, next);
                cur = next;
            }
            return g;
        }

        static long[] SchoolbookPolyMul(long[] A, long[] B, long M0)
        {
            long[] C = new long[A.Length + B.Length - 1];
            for (int i = 0; i < A.Length; i++)
            {
                if (A[i] == 0) continue;
                for (int j = 0; j < B.Length; j++)
                {
                    C[i + j] = (C[i + j] + (A[i] * B[j]) % M0) % M0;
                }
            }
            return C;
        }

        // Subproduct-Tree Multipoint Evaluation + Fast Lagrange Interpolation over Z/M0 Z using RNS-NTT
        class SubproductTree
        {
            public readonly RnsPolyContext Ctx;
            public readonly int N;
            public readonly long M0;
            public readonly long[][] Tree; // 1-indexed binary segment tree of monic polynomials prod (t - x_i)

            public SubproductTree(RnsPolyContext ctx, long[] xs)
            {
                Ctx = ctx;
                N = xs.Length;
                M0 = (long)ctx.M0;
                Tree = new long[4 * N][];
                Build(1, 0, N - 1, xs);
            }

            private void Build(int node, int l, int r, long[] xs)
            {
                if (l == r)
                {
                    Tree[node] = new long[] { (M0 - xs[l] % M0) % M0, 1L };
                    return;
                }
                int mid = (l + r) >> 1;
                Build(node << 1, l, mid, xs);
                Build((node << 1) | 1, mid + 1, r, xs);
                Tree[node] = Ctx.PolyMulBigMod(Tree[node << 1], Tree[(node << 1) | 1], (r - l + 2));
            }

            private long[] PolyRev(long[] p)
            {
                long[] r = new long[p.Length];
                for (int i = 0; i < p.Length; i++) r[i] = p[p.Length - 1 - i];
                return r;
            }

            private long[] PolyModFast(long[] A, long[] B)
            {
                if (A.Length < B.Length) return (long[])A.Clone();
                int degA = A.Length - 1;
                int degB = B.Length - 1;
                if (degB == 0) return new long[] { 0 };
                int qLen = degA - degB + 1;
                // Using A_rev * (B_rev)^{-1} mod t^{qLen}
                long[] bRev = PolyRev(B);
                long[] bInv = NttNewtonSeriesInv(Ctx, bRev, qLen);
                long[] aRev = PolyRev(A);
                long[] aSlice = new long[qLen];
                Array.Copy(aRev, aSlice, qLen);
                long[] qRev = Ctx.PolyMulBigMod(aSlice, bInv, qLen);
                long[] Q = PolyRev(qRev);
                long[] QB = Ctx.PolyMulBigMod(Q, B, A.Length);
                long[] R = new long[degB];
                for (int i = 0; i < degB; i++)
                {
                    long sub = (A[i] - (i < QB.Length ? QB[i] : 0)) % M0;
                    if (sub < 0) sub += M0;
                    R[i] = sub;
                }
                return R;
            }

            public long[] Eval(long[] f)
            {
                long[] res = new long[N];
                long[] fMod = PolyModFast(f, Tree[1]);
                EvalDown(1, 0, N - 1, fMod, res);
                return res;
            }

            private void EvalDown(int node, int l, int r, long[] fMod, long[] res)
            {
                if (l == r)
                {
                    res[l] = fMod.Length > 0 ? fMod[0] : 0;
                    return;
                }
                int mid = (l + r) >> 1;
                EvalDown(node << 1, l, mid, PolyModFast(fMod, Tree[node << 1]), res);
                EvalDown((node << 1) | 1, mid + 1, r, PolyModFast(fMod, Tree[(node << 1) | 1]), res);
            }

            public long[] Interpolate(long[] ys)
            {
                // M'(t) derivative
                long[] M = Tree[1];
                long[] Mp = new long[M.Length - 1];
                for (int i = 1; i < M.Length; i++) Mp[i - 1] = (M[i] * i) % M0;
                long[] derivs = Eval(Mp);
                long[] w = new long[N];
                for (int i = 0; i < N; i++)
                {
                    w[i] = (ys[i] * ExtendedGcdInv(derivs[i], M0)) % M0;
                }
                return InterpUp(1, 0, N - 1, w);
            }

            private long[] InterpUp(int node, int l, int r, long[] w)
            {
                if (l == r) return new long[] { w[l] };
                int mid = (l + r) >> 1;
                long[] L = InterpUp(node << 1, l, mid, w);
                long[] R = InterpUp((node << 1) | 1, mid + 1, r, w);
                long[] a = Ctx.PolyMulBigMod(L, Tree[(node << 1) | 1], r - l + 1);
                long[] b = Ctx.PolyMulBigMod(R, Tree[node << 1], r - l + 1);
                long[] sum = new long[Math.Max(a.Length, b.Length)];
                for (int i = 0; i < sum.Length; i++)
                {
                    long av = i < a.Length ? a[i] : 0;
                    long bv = i < b.Length ? b[i] : 0;
                    sum[i] = (av + bv) % M0;
                }
                return sum;
            }
        }

        // O(N^2) Baseline Lagrange/Newton evaluation + interpolation over Z / M0 Z
        static long[] BaselineEvalAll(long[] f, long[] xs, long M0)
        {
            long[] ys = new long[xs.Length];
            for (int j = 0; j < xs.Length; j++)
            {
                long x = xs[j];
                long acc = 0;
                for (int i = f.Length - 1; i >= 0; i--)
                {
                    acc = (acc * x + f[i]) % M0;
                }
                ys[j] = acc;
            }
            return ys;
        }

        static long[] BaselineNewtonInterp(long[] xs, long[] ys, long M0)
        {
            int n = xs.Length;
            long[] c = (long[])ys.Clone();
            for (int w = 1; w < n; w++)
            {
                for (int j = n - 1; j >= w; j--)
                {
                    long num = (c[j] - c[j - 1] + M0) % M0;
                    long den = (xs[j] - xs[j - w] + M0) % M0;
                    c[j] = (num * ExtendedGcdInv(den, M0)) % M0;
                }
            }
            long[] res = new long[n];
            res[0] = c[n - 1];
            int deg = 0;
            for (int i = n - 2; i >= 0; i--)
            {
                for (int k = deg + 1; k >= 1; k--) res[k] = res[k - 1];
                res[0] = 0;
                deg++;
                for (int k = 0; k < deg; k++)
                {
                    long sub = (xs[i] * res[k + 1]) % M0;
                    res[k] = (res[k] - sub + M0) % M0;
                }
                res[0] = (res[0] + c[i]) % M0;
            }
            return res;
        }

        static void RunPartBNttLiftingBenchmark()
        {
            Console.WriteLine("\n--- PART B: RNS-CRT + NTT Acceleration of lifting.tex over R = Z / p^3 Z (p = 67 & 12289) ---");

            // 1. Late-Division Equivalence Check matching lifting.tex / check_lift.py over Z / p^{e+1} Z (p = 67, e = 2, M0 = 67^3 = 300763)
            {
                long p = 67;
                long D = p * p; // e = 2
                long M0 = D * p; // 300763
                int K = 31;
                int N = 64; // > K, all N < p (actually pick 64 distinct units mod p -> 1..64!)
                RnsPolyContext ctx = new RnsPolyContext(M0, 2 * N);

                Random rng = new Random(777);
                long[] HcanLow = new long[K + 1];
                for (int i = 0; i <= K; i++) HcanLow[i] = rng.Next(0, (int)p);

                // H_hat(t) = D * H_can(t) (mod t^{K+1}) + t^{K+1} * junk(t) mod M0 (junk has nonzero residues mod D!)
                long[] Hhat = new long[N];
                for (int i = 0; i <= K; i++) Hhat[i] = (D * HcanLow[i]) % M0;
                for (int i = K + 1; i < N; i++) Hhat[i] = rng.Next(1, (int)M0);

                long[] xs = new long[N];
                for (int i = 0; i < N; i++) xs[i] = i + 1; // pairwise unit diffs since 64 < 67

                SubproductTree st = new SubproductTree(ctx, xs);
                long[] ys = st.Eval(Hhat);

                // Verify premature division is impossible at node values!
                int indivisibleNodes = 0;
                for (int i = 0; i < N; i++) if ((ys[i] % D) != 0) indivisibleNodes++;
                Assert(indivisibleNodes > N / 2, "Expected indivisible node values in late-division check");

                long[] rec = st.Interpolate(ys);
                for (int i = 0; i <= K; i++)
                {
                    Assert((rec[i] % D) == 0, "Cleared coefficient not divisible by D");
                    long recoveredModP = (rec[i] / D) % p;
                    Assert(recoveredModP == HcanLow[i], "Late-division recovery mismatch");
                }
                Console.WriteLine("[PASS] Late-division RNS-NTT check (p={0}, M0={1}, K={2}, N={3}): {4}/{3} nodes indivisible mod p^2, recovered exact H_can mod p!",
                    p, M0, K, N, indivisibleNodes);
            }

            // 2. Scaling Benchmark over M0 = 12289^2 = 151,019,521
            {
                long p = 12289;
                long M0 = p * p; // 151,019,521; 2 * 8192 * M0^2 ~ 3.74e20 < 2^69, fits in 3 NTT primes!
                Console.WriteLine("\nRing R = Z / ({0}^2) Z = Z / {1} Z:", p, M0);
                Console.WriteLine("   N  | Inv Base vs NTT (ms)   | Interp Base(ms) vs SubTree(ms) vs HenselNTT(ms) | Inv Spd | TreeSpd | HenselSpd | Diff");
                Console.WriteLine("------+------------------------+---------------------------------------------------+---------+---------+-----------+-----");

                // Find primitive root mod p
                long gp = 2;
                while (PowModLong(gp, (p - 1) / 2, p) == 1 || PowModLong(gp, (p - 1) / 3, p) == 1) gp++;

                int[] Ns = new int[] { 32, 64, 128, 256, 512, 1024, 2048, 4096 };
                RnsPolyContext ctx = new RnsPolyContext(M0, 8192);
                foreach (int N in Ns)
                {
                    Random rng = new Random(900 + N);
                    long[] f = new long[N];
                    f[0] = 1; // unit
                    for (int i = 1; i < N; i++) f[i] = rng.Next(0, (int)M0);

                    long[] xs = new long[N];
                    long[] ys = new long[N];
                    for (int i = 0; i < N; i++)
                    {
                        xs[i] = 10 + 2 * i; // pairwise diffs < 8192 < 12289 -> all units mod p^2!
                        ys[i] = rng.Next(0, (int)M0);
                    }

                    // Benchmark Series Inversion mod t^N
                    int invReps = (N <= 128) ? 20 : 2;
                    Stopwatch swIb = Stopwatch.StartNew();
                    long[] invBase = null;
                    for (int rep = 0; rep < invReps; rep++) invBase = SchoolbookSeriesInv(f, N, M0);
                    swIb.Stop();

                    Stopwatch swIn = Stopwatch.StartNew();
                    long[] invNtt = null;
                    for (int rep = 0; rep < invReps; rep++) invNtt = NttNewtonSeriesInv(ctx, f, N);
                    swIn.Stop();

                    for (int i = 0; i < N; i++) Assert(invBase[i] == invNtt[i], "Series inverse mismatch at N=" + N);
                    long[] chk = ctx.PolyMulBigMod(f, invNtt, N);
                    Assert(chk[0] == 1, "inv chk[0]");
                    for (int i = 1; i < N; i++) Assert(chk[i] == 0, "inv chk[i]");

                    // Benchmark Interpolation at N arbitrary nodes (Subproduct Tree + RNS-NTT vs O(N^2) Newton)
                    int intReps = (N <= 128) ? 10 : 1;
                    Stopwatch swNb = Stopwatch.StartNew();
                    long[] polyBase = null;
                    for (int rep = 0; rep < intReps; rep++) polyBase = BaselineNewtonInterp(xs, ys, M0);
                    swNb.Stop();

                    Stopwatch swNn = Stopwatch.StartNew();
                    long[] polyNtt = null;
                    for (int rep = 0; rep < intReps; rep++)
                    {
                        SubproductTree st = new SubproductTree(ctx, xs);
                        polyNtt = st.Interpolate(ys);
                    }
                    swNn.Stop();

                    long maxDiff = 0;
                    for (int i = 0; i < N; i++)
                    {
                        long d = Math.Abs(polyBase[i] - polyNtt[i]);
                        if (d > maxDiff) maxDiff = d;
                    }
                    Assert(maxDiff == 0, "SubproductTree interpolation mismatch at N=" + N);

                    // Hensel-lifted N-th root of unity nodes in Z/p^2 Z: zetaHat = g_p^{(p-1)/N * p} mod M0 -> O(N log N) direct NTT!
                    long zeta0 = PowModLong(gp, (p - 1) / N, M0);
                    long zetaHat = PowModLong(zeta0, p, M0);
                    Assert(PowModLong(zetaHat, N, M0) == 1 && PowModLong(zetaHat, N / 2, M0) != 1, "Hensel zetaHat check");

                    // Cross-check Hensel NTT interpolation against O(N^2) BaselineNewtonInterp at N <= 512 on powers of zetaHat!
                    long[] cycXs = new long[N];
                    long curZ = 1;
                    for (int i = 0; i < N; i++) { cycXs[i] = curZ; curZ = (curZ * zetaHat) % M0; }
                    if (N <= 512)
                    {
                        long[] cycRef = BaselineNewtonInterp(cycXs, ys, M0);
                        long[] cycNtt = (long[])ys.Clone();
                        HenselCyclicNtt(cycNtt, true, zetaHat, M0);
                        for (int i = 0; i < N; i++) Assert(cycRef[i] == cycNtt[i], "Hensel NTT interp mismatch");
                    }
                    int hReps = (N <= 512) ? 50 : 20;
                    Stopwatch swH = Stopwatch.StartNew();
                    for (int rep = 0; rep < hReps; rep++)
                    {
                        long[] buf = (long[])ys.Clone();
                        HenselCyclicNtt(buf, true, zetaHat, M0);
                    }
                    swH.Stop();

                    double ibMs = swIb.Elapsed.TotalMilliseconds / invReps;
                    double inMs = swIn.Elapsed.TotalMilliseconds / invReps;
                    double nbMs = swNb.Elapsed.TotalMilliseconds / intReps;
                    double nnMs = swNn.Elapsed.TotalMilliseconds / intReps;
                    double hMs = swH.Elapsed.TotalMilliseconds / hReps;

                    Console.WriteLine(" {0,4} | {1,8:F3} vs {2,8:F3}   | {3,11:F3} vs {4,11:F3} vs {5,11:F4}     | {6,6:F2}x | {7,6:F2}x | {8,8:F1}x | {9,3}",
                        N, ibMs, inMs, nbMs, nnMs, hMs, ibMs / inMs, nbMs / nnMs, nbMs / hMs, maxDiff);
                }
            }
        }

        static void HenselCyclicNtt(long[] a, bool invert, long zetaHat, long M0)
        {
            int n = a.Length;
            for (int i = 1, j = 0; i < n; i++)
            {
                int bit = n >> 1;
                for (; (j & bit) != 0; bit >>= 1) j ^= bit;
                j ^= bit;
                if (i < j) { long t = a[i]; a[i] = a[j]; a[j] = t; }
            }
            long root = invert ? ExtendedGcdInv(zetaHat, M0) : zetaHat;
            for (int len = 2; len <= n; len <<= 1)
            {
                long wlen = PowModLong(root, n / len, M0);
                int half = len >> 1;
                for (int i = 0; i < n; i += len)
                {
                    long w = 1;
                    for (int j = 0; j < half; j++)
                    {
                        long u = a[i + j];
                        long v = (a[i + j + half] * w) % M0;
                        long s = u + v;
                        if (s >= M0) s -= M0;
                        long d = u - v;
                        if (d < 0) d += M0;
                        a[i + j] = s;
                        a[i + j + half] = d;
                        w = (w * wlen) % M0;
                    }
                }
            }
            if (invert)
            {
                long invN = ExtendedGcdInv(n, M0);
                for (int i = 0; i < n; i++) a[i] = (a[i] * invN) % M0;
            }
        }

        public static void Main()
        {
            Console.WriteLine("===========================================================================");
            Console.WriteLine("EXPERIMENT 4: QUADRATIC PHASE RANK AUDIT & RNS-NTT LIFTING ACCELERATION");
            Console.WriteLine("===========================================================================");

            // Sanity-check NTT primes and primitive roots
            long[] pCheck = NttPrimes;
            foreach (long mp in pCheck)
            {
                Assert(PowModLong(3, (mp - 1) / 2, mp) != 1, "Primitive root check 2");
            }

            RunPartARankAndDecouplingAudit();
            RunPartBNttLiftingBenchmark();

            Console.WriteLine("\nEXPERIMENT 4 ALL CHECKS PASSED!");
        }
    }
}
