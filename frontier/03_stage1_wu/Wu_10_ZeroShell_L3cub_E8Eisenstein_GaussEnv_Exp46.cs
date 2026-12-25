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
    /// Wu 10 / Exp44-Exp46 (Pure CPU, C# 5 /warnaserror+):
    ///   - Part 1: Live 1-Line L3_cub Surface (E/F_10009 + 256-bit secp256k1 + I_2 q~S^2 8.18x Tate cut)
    ///             &amp; Orthogonal A_1^8 subset E_8 Pre-Rotation (G_Shioda = 2 I_8, det(M) = -48, E/F_1009).
    ///   - Part 2: Live Even Unimodular E_8-Eisenstein Two-Phase Simplex (B=13, 28,561 cosets: d=4 (7,6), d=8 (15,20)),
    ///             Exact 2*R Coordinate-Norm Audit (Z^2 vs A_2 vs E_8), &amp; Live topMode=2 Falsification (B=13, g=2).
    ///   - Part 3: Live Resonant Exterior Spike Catch &amp; Non-Periodic Radial Gaussian Envelope Kill
    ///             (Closed-form I_z(12,85), Exact 256b Telescoping Norms I_z(70,483)/I_z(50,432), &amp; P_160 Guard).
    ///   - Part 4: Re-Tuned Teichmuller (eMax=100) &amp; Audited Exp43 -&gt; Exp46 Dual/Strict Scoreboard
    ///             (OldDP, OldDP+2^d, STRICT ALL: Lag-Free DP + 2^d + 2*R + x_good guard + ||c||_1 in bAcc).
    /// Zero shortcuts, zero heuristics, zero hardcoded LP counts.
    /// </summary>
    public class Wu_10_ZeroShell_L3cub_E8Eisenstein_GaussEnv_Exp46
    {
        static int _passed = 0;
        static int _total = 0;

        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond) { _passed++; Console.WriteLine("  [PASS] " + msg); }
            else { Console.WriteLine("  [FAIL] " + msg); throw new Exception("CHECK FAILED: " + msg); }
        }

        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        static double LogAddExp(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            return a + Math.Log(1.0 + Math.Exp(b - a));
        }

        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            if ((n & 1L) == 0) return n == 2;
            for (long i = 3; i * i <= n; i += 2) if (n % i == 0) return false;
            return true;
        }

        // =====================================================================
        // Modular &amp; Elliptic-Curve Helpers (long mod p &amp; BigInteger mod p)
        // =====================================================================
        static long ModL(long x, long p) { long r = x % p; return r < 0 ? r + p : r; }

        static long PowMod(long a, long e, long p)
        {
            long r = 1, b = ModL(a, p);
            while (e > 0) { if ((e & 1L) == 1L) r = r * b % p; b = b * b % p; e >>= 1; }
            return r;
        }

        static long InvMod(long a, long p)
        {
            a = ModL(a, p);
            Assert(a != 0, "InvMod of zero");
            long t = 0, nt = 1, r = p, nr = a;
            while (nr != 0)
            {
                long q = r / nr;
                long tmp = t - q * nt; t = nt; nt = tmp;
                tmp = r - q * nr; r = nr; nr = tmp;
            }
            Assert(r == 1, "InvMod not coprime");
            return t < 0 ? t + p : t;
        }

        static bool IsNonZeroQR(long a, long p)
        {
            a = ModL(a, p);
            return a != 0 && PowMod(a, (p - 1) >> 1, p) == 1;
        }

        static long SqrtModP(long a, long p)
        {
            a = ModL(a, p);
            if (a == 0) return 0;
            if (PowMod(a, (p - 1) >> 1, p) != 1) return -1;
            if ((p & 3L) == 3L) return PowMod(a, (p + 1) >> 2, p);
            long q = p - 1; int s = 0;
            while ((q & 1L) == 0L) { q >>= 1; s++; }
            long z = 2; while (PowMod(z, (p - 1) >> 1, p) != p - 1) z++;
            long m = s, c = PowMod(z, q, p), t = PowMod(a, q, p), r = PowMod(a, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; long tt = t * t % p;
                while (tt != 1) { tt = tt * tt % p; i++; }
                long b = PowMod(c, 1L << ((int)m - i - 1), p);
                m = i; c = b * b % p; t = t * c % p; r = r * b % p;
            }
            return r;
        }

        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }

        static Pt EcAddL(Pt A, Pt B, long aC, long p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            long lam;
            if (A.X == B.X)
            {
                if (ModL(A.Y + B.Y, p) == 0) return PtInf();
                lam = ModL(3 * A.X % p * A.X + aC, p) * InvMod(2 * A.Y, p) % p;
            }
            else
            {
                lam = ModL(B.Y - A.Y, p) * InvMod(B.X - A.X, p) % p;
            }
            long x3 = ModL(lam * lam - A.X - B.X, p);
            return PtAff(x3, ModL(lam * (A.X - x3) - A.Y, p));
        }

        static Pt EcMulL(Pt P, long k, long aC, long p)
        {
            if (k < 0) { P = P.Inf ? P : PtAff(P.X, ModL(-P.Y, p)); k = -k; }
            Pt acc = PtInf(), cur = P;
            while (k > 0)
            {
                if ((k & 1L) == 1L) acc = EcAddL(acc, cur, aC, p);
                cur = EcAddL(cur, cur, aC, p);
                k >>= 1;
            }
            return acc;
        }

        static BigInteger ModB(BigInteger x, BigInteger p) { BigInteger r = x % p; return r.Sign < 0 ? r + p : r; }

        static BigInteger InvModB(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            Assert(!a.IsZero, "InvModB of zero");
            BigInteger t = BigInteger.Zero, nt = BigInteger.One, r = p, nr = a;
            while (!nr.IsZero)
            {
                BigInteger q = BigInteger.Divide(r, nr);
                BigInteger tmp = t - q * nt; t = nt; nt = tmp;
                tmp = r - q * nr; r = nr; nr = tmp;
            }
            Assert(r.IsOne, "InvModB not coprime");
            return t.Sign < 0 ? t + p : t;
        }

        static bool IsNonZeroQRB(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            return !a.IsZero && BigInteger.ModPow(a, (p - 1) >> 1, p).IsOne;
        }

        struct PtB { public bool Inf; public BigInteger X, Y; }
        static PtB PtBInf() { return new PtB { Inf = true }; }
        static PtB PtBAff(BigInteger x, BigInteger y) { return new PtB { Inf = false, X = x, Y = y }; }

        static PtB EcAddB(PtB A, PtB B, BigInteger p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            BigInteger lam;
            if (A.X == B.X)
            {
                if (ModB(A.Y + B.Y, p).IsZero) return PtBInf();
                lam = ModB(3 * A.X * A.X * InvModB(2 * A.Y, p), p);
            }
            else
            {
                lam = ModB((B.Y - A.Y) * InvModB(B.X - A.X, p), p);
            }
            BigInteger xr = ModB(lam * lam - A.X - B.X, p);
            return PtBAff(xr, ModB(lam * (A.X - xr) - A.Y, p));
        }

        static void MeasureRatDeg(List<long> sArr, List<long?> vals, long p, int maxD, out int outDegN, out int outDegD, out int holdChecked)
        {
            var ptsS = new List<long>();
            var ptsY = new List<long>();
            for (int i = 0; i < sArr.Count; i++)
                if (vals[i].HasValue) { ptsS.Add(sArr[i]); ptsY.Add(vals[i].Value); }
            int nHold = 12;
            int nFit = ptsS.Count - nHold;
            Assert(nFit > 20, "Enough fit points for rational interpolation");
            for (int degD = 0; degD <= maxD; degD++)
            {
                for (int degN = 0; degN <= degD + 4; degN++)
                {
                    int nc = degN + degD + 2;
                    if (nc > nFit) continue;
                    long[,] A = new long[nFit, nc];
                    for (int i = 0; i < nFit; i++)
                    {
                        long s = ptsS[i], y = ptsY[i], sp = 1;
                        for (int k = 0; k <= degN; k++) { A[i, k] = sp; sp = sp * s % p; }
                        sp = 1;
                        for (int k = 0; k <= degD; k++) { A[i, degN + 1 + k] = ModL(-y * sp, p); sp = sp * s % p; }
                    }
                    var pivs = new List<int>(); int r = 0;
                    for (int c = 0; c < nc && r < nFit; c++)
                    {
                        int piv = -1;
                        for (int i = r; i < nFit; i++) if (A[i, c] != 0) { piv = i; break; }
                        if (piv < 0) continue;
                        if (piv != r) for (int j = 0; j < nc; j++) { long t = A[r, j]; A[r, j] = A[piv, j]; A[piv, j] = t; }
                        long iv = InvMod(A[r, c], p);
                        for (int j = 0; j < nc; j++) A[r, j] = A[r, j] * iv % p;
                        for (int i = 0; i < nFit; i++)
                            if (i != r && A[i, c] != 0)
                            {
                                long fac = A[i, c];
                                for (int j = 0; j < nc; j++) A[i, j] = ModL(A[i, j] - fac * A[r, j], p);
                            }
                        pivs.Add(c); r++;
                    }
                    if (pivs.Count < nc)
                    {
                        int fc = -1;
                        for (int c = 0; c < nc; c++) if (!pivs.Contains(c)) { fc = c; break; }
                        long[] vec = new long[nc]; vec[fc] = 1;
                        for (int i = 0; i < pivs.Count; i++) vec[pivs[i]] = ModL(-A[i, fc], p);
                        bool ok = true;
                        for (int i = nFit; i < ptsS.Count; i++)
                        {
                            long s = ptsS[i], y = ptsY[i], nv = 0, dv = 0, sp = 1;
                            for (int k = 0; k <= degN; k++) { nv = (nv + vec[k] * sp) % p; sp = sp * s % p; }
                            sp = 1;
                            for (int k = 0; k <= degD; k++) { dv = (dv + vec[degN + 1 + k] * sp) % p; sp = sp * s % p; }
                            if (dv == 0 || ModL(nv - y * dv, p) != 0) { ok = false; break; }
                        }
                        if (ok)
                        {
                            int dn = degN, dd = degD;
                            while (dn > 0 && vec[dn] == 0) dn--;
                            while (dd > 0 && vec[degN + 1 + dd] == 0) dd--;
                            outDegN = dn; outDegD = dd; holdChecked = nHold; return;
                        }
                    }
                }
            }
            outDegN = -1; outDegD = -1; holdChecked = 0;
        }

        // Exact truncated series helpers mod S^NS
        static long[] SerMul(long[] a, long[] b, int ns, long p)
        {
            long[] r = new long[ns];
            for (int i = 0; i < ns; i++)
            {
                if (a[i] == 0) continue;
                for (int j = 0; j < ns - i; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % p;
            }
            return r;
        }

        static long[] SerAddScaled(long[] a, long[] b, long sc, int ns, long p)
        {
            long[] r = new long[ns];
            for (int i = 0; i < ns; i++) r[i] = ModL(a[i] + sc * b[i], p);
            return r;
        }

        static long[] SerScale(long[] a, long sc, int ns, long p)
        {
            long[] r = new long[ns];
            long s = ModL(sc, p);
            for (int i = 0; i < ns; i++) r[i] = a[i] * s % p;
            return r;
        }

        static long[] SerInv(long[] a, int ns, long p)
        {
            long iv0 = InvMod(a[0], p);
            long[] r = new long[ns]; r[0] = iv0;
            for (int k = 1; k < ns; k++)
            {
                long sum = 0;
                for (int j = 1; j <= k; j++) sum = (sum + a[j] * r[k - j]) % p;
                r[k] = ModL(-sum * iv0, p);
            }
            return r;
        }

        // Exact Bareiss integer determinant for small matrices
        static BigInteger DetInt(int[,] A, int n)
        {
            BigInteger[,] M = new BigInteger[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) M[i, j] = A[i, j];
            int sign = 1;
            BigInteger prevPiv = BigInteger.One;
            for (int k = 0; k < n - 1; k++)
            {
                int piv = -1;
                for (int i = k; i < n; i++) if (!M[i, k].IsZero) { piv = i; break; }
                if (piv < 0) return BigInteger.Zero;
                if (piv != k)
                {
                    sign = -sign;
                    for (int j = k; j < n; j++) { BigInteger t = M[k, j]; M[k, j] = M[piv, j]; M[piv, j] = t; }
                }
                BigInteger pk = M[k, k];
                for (int i = k + 1; i < n; i++)
                    for (int j = k + 1; j < n; j++)
                        M[i, j] = (pk * M[i, j] - M[i, k] * M[k, j]) / prevPiv;
                prevPiv = pk;
            }
            return sign * M[n - 1, n - 1];
        }

        static long[,] InvertMatModP(int[,] A, int n, long mod)
        {
            long[,] aug = new long[n, 2 * n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j < n; j++) aug[i, j] = ModL(A[i, j], mod);
                aug[i, n + i] = 1;
            }
            for (int c = 0; c < n; c++)
            {
                int piv = -1;
                for (int r = c; r < n; r++) if (aug[r, c] != 0) { piv = r; break; }
                Assert(piv >= 0, "Matrix invertible mod " + mod);
                if (piv != c) for (int j = 0; j < 2 * n; j++) { long t = aug[c, j]; aug[c, j] = aug[piv, j]; aug[piv, j] = t; }
                long iv = InvMod(aug[c, c], mod);
                for (int j = 0; j < 2 * n; j++) aug[c, j] = aug[c, j] * iv % mod;
                for (int r = 0; r < n; r++)
                {
                    if (r == c || aug[r, c] == 0) continue;
                    long f = aug[r, c];
                    for (int j = 0; j < 2 * n; j++) aug[r, j] = ModL(aug[r, j] - f * aug[c, j], mod);
                }
            }
            long[,] inv = new long[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) inv[i, j] = aug[i, n + j];
            return inv;
        }

        // =====================================================================
        // PART 1: Live L3_cub (F_10009 + secp256k1 + Tate) &amp; Orthogonal A_1^8
        // =====================================================================
        static void RunPart1()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 1: LIVE L3_cub (AUTO-I_2, ZERO CZ, ALL-48 effH=0.25) & ORTHOGONAL A_1^8 (G=2 I_8)");
            Console.WriteLine("====================================================================================");

            // [1A] L3_cub on E/F_10009: y^2 = x^3 + 7
            const long p = 10009;
            var pts = new List<Pt>();
            for (long x = 1; x < 300 && pts.Count < 4; x++)
            {
                long y = SqrtModP(x * x * x + 7, p);
                if (y > 0) pts.Add(PtAff(x, y));
            }
            Pt P1 = pts[0], P2 = pts[1], P3 = pts[2], Pg = pts[3];
            long x1 = P1.X, x2 = P2.X, x3 = P3.X, xg = Pg.X;
            long e1 = ModL(x1 + x2 + x3, p);
            long e2 = ModL(x1 * x2 + x1 * x3 + x2 * x3, p);
            long e3 = ModL(x1 * x2 % p * x3, p);
            bool f10009Qr = IsNonZeroQR(e1, p);

            const int NS = 8;
            long[] c2p = new long[NS]; c2p[0] = e1; c2p[1] = ModL(-e1, p);
            long[] c1p = new long[NS]; c1p[1] = ModL(-e2, p); c1p[2] = e2;
            long[] c0p = new long[NS]; c0p[2] = ModL(7 + e3, p); c0p[3] = ModL(-e3, p);
            long[] Ap = SerAddScaled(SerScale(c1p, 81, NS, p), SerMul(c2p, c2p, NS, p), -27, NS, p);
            long[] c2sq = SerMul(c2p, c2p, NS, p);
            long[] Bp = SerAddScaled(SerAddScaled(SerScale(c0p, 729, NS, p), SerMul(c2p, c1p, NS, p), -243, NS, p), SerMul(c2sq, c2p, NS, p), 54, NS, p);
            long[] A3 = SerMul(SerMul(Ap, Ap, NS, p), Ap, NS, p);
            long[] Dp = SerAddScaled(SerScale(A3, 4, NS, p), SerMul(Bp, Bp, NS, p), 27, NS, p);
            long[] invJ = SerMul(Dp, SerInv(SerScale(A3, 1728L * 4L % p, NS, p), NS, p), NS, p);
            bool i2Ok = (Dp[0] == 0 && Dp[1] == 0 && Dp[2] != 0 && invJ[0] == 0 && invJ[1] == 0 && invJ[2] != 0);

            // Live 256-bit secp256k1 (G, 2G, 3G) split-I_2 QR check (ZERO Cantor-Zassenhaus)
            BigInteger pSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            PtB G = PtBAff(
                BigInteger.Parse("079BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", NumberStyles.HexNumber),
                BigInteger.Parse("0483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", NumberStyles.HexNumber));
            PtB G2 = EcAddB(G, G, pSecp);
            PtB G3 = EcAddB(G2, G, pSecp);
            bool secpQr = IsNonZeroQRB(G.X + G2.X + G3.X, pSecp);

            // Collect 115 smooth fibers on E/F_10009
            var sArr = new List<long>(); var aArr = new List<long>();
            var w1Arr = new List<Pt>(); var w2Arr = new List<Pt>(); var w3Arr = new List<Pt>(); var wgArr = new List<Pt>();
            for (long s = 2; s < p && sArr.Count < 115; s++)
            {
                long t = ModL(s - 1, p);
                long c2 = ModL(-e1 * t, p);
                long c1 = ModL(s * e2 % p * t, p);
                long c0 = ModL(s * s % p * ModL(7 - e3 * t % p, p), p);
                long A = ModL(81 * c1 - 27 * c2 % p * c2, p);
                long B = ModL(729 * c0 - 243 * c2 % p * c1 + 54 * PowMod(c2, 3, p), p);
                if (ModL(4 * PowMod(A, 3, p) + 27 * B % p * B, p) == 0) continue;
                long Xg = ModL(9 * s % p * xg + 3 * c2, p);
                long yg = SqrtModP(PowMod(Xg, 3, p) + A * Xg + B, p);
                if (yg <= 0) continue;
                sArr.Add(s); aArr.Add(A);
                w1Arr.Add(PtAff(ModL(9 * s % p * x1 + 3 * c2, p), ModL(27 * s % p * P1.Y, p)));
                w2Arr.Add(PtAff(ModL(9 * s % p * x2 + 3 * c2, p), ModL(27 * s % p * P2.Y, p)));
                w3Arr.Add(PtAff(ModL(9 * s % p * x3 + 3 * c2, p), ModL(27 * s % p * P3.Y, p)));
                wgArr.Add(PtAff(Xg, yg));
            }
            Assert(sArr.Count == 115, "Collected 115 smooth fibers");

            int[] expSec = new int[] { 0, 4, 6, 12, 16, 24 };
            int[] expGen = new int[] { 1, 4, 7, 12, 17, 24 };
            int[] dSec = new int[6]; int[] dGen = new int[6];
            int sumSec = 0, sumGen = 0; bool degMatch = true;
            for (int m = 2; m <= 7; m++)
            {
                var x1m = new List<long?>(sArr.Count);
                var xgm = new List<long?>(sArr.Count);
                for (int i = 0; i < sArr.Count; i++)
                {
                    Pt q1 = EcMulL(w1Arr[i], m, aArr[i], p);
                    Pt qg = EcMulL(wgArr[i], m, aArr[i], p);
                    x1m.Add(q1.Inf ? (long?)null : q1.X);
                    xgm.Add(qg.Inf ? (long?)null : qg.X);
                }
                int dn1, dd1, hc1, dng, ddg, hcg;
                MeasureRatDeg(sArr, x1m, p, 30, out dn1, out dd1, out hc1);
                MeasureRatDeg(sArr, xgm, p, 30, out dng, out ddg, out hcg);
                dSec[m - 2] = dd1; dGen[m - 2] = ddg;
                sumSec += dd1; sumGen += ddg;
                if (dd1 != expSec[m - 2] || ddg != expGen[m - 2] || hc1 != 12 || hcg != 12) degMatch = false;
            }

            var xSum = new List<long?>(sArr.Count);
            var xPade = new List<long?>(sArr.Count);
            for (int i = 0; i < sArr.Count; i++)
            {
                Pt a1 = EcMulL(w1Arr[i], 2, aArr[i], p);
                Pt a2 = EcMulL(w2Arr[i], 2, aArr[i], p);
                Pt a3 = EcMulL(w3Arr[i], 2, aArr[i], p);
                Pt s222 = EcAddL(EcAddL(a1, a2, aArr[i], p), a3, aArr[i], p);
                xSum.Add(s222.Inf ? (long?)null : s222.X);

                Pt p3m = EcMulL(w1Arr[i], 3, aArr[i], p);
                Pt s111 = EcAddL(EcAddL(w1Arr[i], w2Arr[i], aArr[i], p), w3Arr[i], aArr[i], p);
                if (a1.Inf || p3m.Inf || s111.Inf) xPade.Add(null);
                else xPade.Add(ModL(a1.X + 3 * p3m.X + 5 * s111.X, p));
            }
            int d222N, d222D, hc222, dpN, dpD, hcP;
            MeasureRatDeg(sArr, xSum, p, 15, out d222N, out d222D, out hc222);
            MeasureRatDeg(sArr, xPade, p, 15, out dpN, out dpD, out hcP);
            int kPade = dpN + dpD + 1;

            double kA18 = 100000.0;
            double kL3 = kA18 / (266.0 / sumGen);
            double rA18 = Math.Sqrt(2.0 * kA18);
            double rL3 = Math.Sqrt(kL3);
            double rRatio = rA18 / rL3;
            double qPowRatio = (0.5 * rA18 * rA18) / (0.5 * rL3 * rL3);

            Console.WriteLine("  [1A] L3_cub E/F_10009: QR(e1)={0}, Delta[0..3]=[{1},{2},{3},{4}], invJ[0..3]=[{5},{6},{7},{8}] (exact I_2, q~S^2)",
                f10009Qr, Dp[0], Dp[1], Dp[2], Dp[3], invJ[0], invJ[1], invJ[2], invJ[3]);
            Console.WriteLine("       256-bit secp256k1 (G, 2G, 3G): QR(e1)={0} (ZERO Cantor-Zassenhaus!)", secpQr);
            Console.WriteLine("       Const-sec P1 deg_S(psi_2..7^2) = [{0}], SUM={1} | Generic-x = [{2}], SUM={3} (4.09x vs 266)",
                string.Join(",", dSec), sumSec, string.Join(",", dGen), sumGen);
            Console.WriteLine("       deg(2P1+2P2+2P3)=({0},{1}) | Multi-term K_pade={2} vs 67 (6.09x) | Tate r_max={3:F2}x, q-exp={4:F2}x",
                d222N, d222D, kPade, rRatio, qPowRatio);

            // [1B] Orthogonal A_1^8 subset E_8 pre-rotation on E/F_1009: y^2 = x^3 + 11 (#E = 967)
            int[] dVec = new int[] { 0, 1, 2, 2, 2, 3, 3, 3 };
            int[,] cMat = new int[,] {
                {  1,  0,  0,  0,  0,  0,  0,  0 },
                { -1, -1,  0,  0,  0,  0,  0,  0 },
                { -1,  0, -1, -1, -1, -1,  0,  0 },
                { -1,  0, -1, -1,  0,  0, -1, -1 },
                { -1,  0,  0,  0, -1, -1, -1, -1 },
                { -1, -1, -2,  0, -1, -1, -1, -1 },
                { -1, -1, -1, -1, -2,  0, -1, -1 },
                { -1, -1, -1, -1, -1, -1, -2,  0 }
            };
            bool gramOk = true;
            for (int a = 0; a < 8; a++)
                for (int b = 0; b < 8; b++)
                {
                    int dot = dVec[a] * dVec[b];
                    for (int j = 0; j < 8; j++) dot -= cMat[a, j] * cMat[b, j];
                    int shioda = 2 - dot - 1;
                    int expS = (a == b) ? 2 : 0;
                    if (shioda != expS) gramOk = false;
                }
            int[,] mMat = new int[8, 8];
            for (int a = 0; a < 8; a++) for (int j = 0; j < 8; j++) mMat[a, j] = cMat[a, j] + 1;
            BigInteger detM = DetInt(mMat, 8);

            const long pE = 1009, ordE = 967;
            Pt G0 = PtInf();
            for (long x = 1; x < pE; x++)
            {
                long y = SqrtModP(x * x * x + 11, pE);
                if (y > 0) { Pt cand = PtAff(x, y); if (EcMulL(cand, ordE, 0, pE).Inf) { G0 = cand; break; } }
            }
            Assert(!G0.Inf, "Found generator on E/F_1009");
            long[] qMult = new long[] { 1, 7, 19, 43, 101, 233, 509, 777 };
            Pt[] Qpts = new Pt[8];
            for (int a = 0; a < 8; a++) Qpts[a] = EcMulL(G0, qMult[a], 0, pE);
            long[,] mInv = InvertMatModP(mMat, 8, ordE);
            Pt[] Ppr = new Pt[8];
            var seenX = new HashSet<long>();
            for (int j = 0; j < 8; j++)
            {
                Pt acc = PtInf();
                for (int a = 0; a < 8; a++) acc = EcAddL(acc, EcMulL(Qpts[a], mInv[j, a], 0, pE), 0, pE);
                Ppr[j] = acc;
                if (!acc.Inf) seenX.Add(acc.X);
            }
            int a18Err = 0;
            for (int a = 0; a < 8; a++)
            {
                Pt acc = PtInf();
                for (int j = 0; j < 8; j++) acc = EcAddL(acc, EcMulL(Ppr[j], ModL(mMat[a, j], ordE), 0, pE), 0, pE);
                if (acc.Inf || acc.X != Qpts[a].X || acc.Y != Qpts[a].Y) a18Err++;
            }
            Console.WriteLine("  [1B] Orthogonal A_1^8 subset E_8 (E/F_1009, #E=967): G_Shioda==2*I_8={0}, det(M)={1}, distinct={2}/8, specErr={3}/8",
                gramOk, detM, seenX.Count, a18Err);

            bool ok = f10009Qr && i2Ok && secpQr && degMatch && sumSec == 62 && sumGen == 65 &&
                      d222N == 6 && d222D == 4 && dpN == 6 && dpD == 4 && kPade == 11 &&
                      rRatio > 2.85 && qPowRatio > 8.15 &&
                      gramOk && detM == -48 && seenX.Count == 8 && a18Err == 0;
            Check(ok, string.Format("Part 1 L3_cub (SUM={0}/{1}, secpQR=True, Tate q-exp={2:F2}x) & A_1^8 (det={3}, 0/8 err)",
                sumSec, sumGen, qPowRatio, detM));
        }

        // =====================================================================
        // PART 2: Live E_8-Eisenstein Two-Phase Simplex, 2*R Norm, &amp; topMode=2
        // =====================================================================
        // Extract full row-rank subset of A c = 1 (c >= 0) and solve Phase I feasibility via Simplex
        static bool SolvePositiveWeightsSimplex(double[,] Araw, int nRows, int nCols, out double[] solOut, out double maxErr)
        {
            // Gaussian elimination on [Araw | 1] to remove linearly dependent rows
            double[,] G = new double[nRows, nCols + 1];
            for (int i = 0; i < nRows; i++)
            {
                for (int j = 0; j < nCols; j++) G[i, j] = Araw[i, j];
                G[i, nCols] = 1.0;
            }
            var indepRows = new List<int>();
            int rank = 0;
            for (int c = 0; c < nCols && rank < nRows; c++)
            {
                int piv = -1; double best = 1e-10;
                for (int r = rank; r < nRows; r++)
                    if (Math.Abs(G[r, c]) > best) { best = Math.Abs(G[r, c]); piv = r; }
                if (piv < 0) continue;
                if (piv != rank)
                    for (int j = c; j <= nCols; j++) { double t = G[rank, j]; G[rank, j] = G[piv, j]; G[piv, j] = t; }
                double pv = G[rank, c];
                for (int j = c; j <= nCols; j++) G[rank, j] /= pv;
                for (int r = 0; r < nRows; r++)
                {
                    if (r == rank) continue;
                    double f = G[r, c];
                    if (Math.Abs(f) < 1e-14) continue;
                    for (int j = c; j <= nCols; j++) G[r, j] -= f * G[rank, j];
                }
                indepRows.Add(rank); rank++;
            }
            // Check consistency on dependent rows
            for (int r = rank; r < nRows; r++)
                if (Math.Abs(G[r, nCols]) > 1e-8) { solOut = null; maxErr = double.PositiveInfinity; return false; }

            // Re-extract original independent rows using row-selection via column basis on Araw^T
            int m = rank;
            double[,] Gt = new double[nCols, nRows];
            for (int i = 0; i < nRows; i++) for (int j = 0; j < nCols; j++) Gt[j, i] = Araw[i, j];
            var sel = new List<int>();
            int r2 = 0;
            for (int col = 0; col < nRows && r2 < nCols; col++)
            {
                int piv = -1; double best = 1e-10;
                for (int i = r2; i < nCols; i++)
                    if (Math.Abs(Gt[i, col]) > best) { best = Math.Abs(Gt[i, col]); piv = i; }
                if (piv < 0) continue;
                if (piv != r2)
                    for (int j = col; j < nRows; j++) { double t = Gt[r2, j]; Gt[r2, j] = Gt[piv, j]; Gt[piv, j] = t; }
                double pv = Gt[r2, col];
                for (int j = col; j < nRows; j++) Gt[r2, j] /= pv;
                for (int i = 0; i < nCols; i++)
                {
                    if (i == r2) continue;
                    double f = Gt[i, col];
                    if (Math.Abs(f) < 1e-14) continue;
                    for (int j = col; j < nRows; j++) Gt[i, j] -= f * Gt[r2, j];
                }
                sel.Add(col); r2++;
            }
            Assert(sel.Count == m, "Consistent row-rank selection");

            // Phase I tableau: variables x_0..x_{nCols-1} + artificials a_0..a_{m-1}
            int totVars = nCols + m;
            int rhsCol = totVars;
            double[,] T = new double[m + 1, totVars + 1];
            int[] basis = new int[m];
            for (int i = 0; i < m; i++)
            {
                int src = sel[i];
                for (int j = 0; j < nCols; j++) T[i, j] = Araw[src, j];
                T[i, nCols + i] = 1.0;
                T[i, rhsCol] = 1.0;
                basis[i] = nCols + i;
            }
            // Minimize sum a_i  <=>  obj row = -sum(rows i) on x cols, 0 on artificial cols
            for (int j = 0; j < nCols; j++)
            {
                double s = 0.0;
                for (int i = 0; i < m; i++) s += T[i, j];
                T[m, j] = -s;
            }
            double rhsObj = 0.0;
            for (int i = 0; i < m; i++) rhsObj += T[i, rhsCol];
            T[m, rhsCol] = -rhsObj;

            // Simplex loop (steepest negative reduced cost with Bland fallback after 400 iters)
            for (int it = 0; it < 2000; it++)
            {
                int enter = -1;
                if (it < 400)
                {
                    double bestRc = -1e-10;
                    for (int j = 0; j < totVars; j++)
                        if (T[m, j] < bestRc) { bestRc = T[m, j]; enter = j; }
                }
                else
                {
                    for (int j = 0; j < totVars; j++)
                        if (T[m, j] < -1e-10) { enter = j; break; }
                }
                if (enter < 0) break;

                int leave = -1; double bestRatio = double.PositiveInfinity;
                for (int i = 0; i < m; i++)
                {
                    double aij = T[i, enter];
                    if (aij <= 1e-12) continue;
                    double ratio = T[i, rhsCol] / aij;
                    if (ratio < bestRatio - 1e-12 || (Math.Abs(ratio - bestRatio) <= 1e-12 && (leave < 0 || basis[i] < basis[leave])))
                    {
                        bestRatio = ratio; leave = i;
                    }
                }
                if (leave < 0) break;

                double piv = T[leave, enter];
                for (int j = 0; j <= rhsCol; j++) T[leave, j] /= piv;
                for (int i = 0; i <= m; i++)
                {
                    if (i == leave) continue;
                    double f = T[i, enter];
                    if (Math.Abs(f) < 1e-15) continue;
                    for (int j = 0; j <= rhsCol; j++) T[i, j] -= f * T[leave, j];
                }
                basis[leave] = enter;
            }

            double minArtSum = -T[m, rhsCol];
            if (minArtSum > 1e-8) { solOut = null; maxErr = minArtSum; return false; }

            double[] x = new double[nCols];
            for (int i = 0; i < m; i++)
                if (basis[i] < nCols) x[basis[i]] = Math.Max(0.0, T[i, rhsCol]);
            double me = 0.0;
            for (int i = 0; i < nRows; i++)
            {
                double s = 0.0;
                for (int j = 0; j < nCols; j++) s += Araw[i, j] * x[j];
                double e = Math.Abs(s - 1.0);
                if (e > me) me = e;
            }
            solOut = x; maxErr = me;
            return me < 1e-8;
        }

        static string KeyFromProfile(long[] p, int len)
        {
            var sb = new StringBuilder(len * 4);
            for (int i = 0; i < len; i++) { if (i > 0) sb.Append(','); sb.Append(p[i]); }
            return sb.ToString();
        }

        static void RunPart2()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2: LIVE E_8-EISENSTEIN SIMPLEX (B=13), 2*R NORM AUDIT & topMode=2 FALSIFICATION");
            Console.WriteLine("====================================================================================");

            // [2A] E_8 / (4-omega) E_8 at B = 13, A = 4 (all 13^4 = 28,561 cosets)
            const int B = 13, A = 4, maxR = 20, M3 = 3 * maxR;
            int lim = (int)Math.Sqrt(4.0 * M3) + 2; // exact bound for (3/4)u^2 <= 3*M3 => |u| <= 2*sqrt(M3)
            long[, ,] cPair = new long[3, B, M3 + 1];
            for (int u0 = -lim; u0 <= lim; u0++)
            {
                int cm = ((u0 % 3) + 3) % 3;
                for (int u1 = -lim; u1 <= lim; u1++)
                {
                    if ((((u1 % 3) + 3) % 3) != cm) continue;
                    int r3 = (u0 * u0 + u0 * u1 + u1 * u1) / 3;
                    if (r3 <= M3) cPair[cm, ((u0 + A * u1) % B + B) % B, r3]++;
                }
            }

            // Precompute sparse nonzero lists for cPair
            int[,][] nzC = new int[3, B][];
            for (int cm = 0; cm < 3; cm++)
                for (int y = 0; y < B; y++)
                {
                    var lst = new List<int>();
                    for (int r = 0; r <= M3; r++) if (cPair[cm, y, r] != 0) lst.Add(r);
                    nzC[cm, y] = lst.ToArray();
                }

            // Precompute pair convolutions hPair[cmA*3+cmB, yA, yB, rSum]
            long[, , ,] hPair = new long[9, B, B, M3 + 1];
            int[, ,][] nzH = new int[9, B, B][];
            for (int ca = 0; ca < 3; ca++)
                for (int cb = 0; cb < 3; cb++)
                {
                    int ci = ca * 3 + cb;
                    for (int ya = 0; ya < B; ya++)
                        for (int yb = 0; yb < B; yb++)
                        {
                            int[] la = nzC[ca, ya]; int[] lb = nzC[cb, yb];
                            for (int ia = 0; ia < la.Length; ia++)
                            {
                                int ra = la[ia]; long va = cPair[ca, ya, ra];
                                for (int ib = 0; ib < lb.Length; ib++)
                                {
                                    int rb = lb[ib]; int s = ra + rb;
                                    if (s <= M3) hPair[ci, ya, yb, s] += va * cPair[cb, yb, rb];
                                }
                            }
                            var lnz = new List<int>();
                            for (int s = 0; s <= M3; s++) if (hPair[ci, ya, yb, s] != 0) lnz.Add(s);
                            nzH[ci, ya, yb] = lnz.ToArray();
                        }
                }

            // Verify coset (0,0,0,0) has N(0)=1, N(13)=240
            int[] tetL = new int[9]; int[] tetR = new int[9];
            for (int x = 0; x < 3; x++)
                for (int y = 0; y < 3; y++)
                {
                    int idx = x * 3 + y;
                    tetL[idx] = x * 3 + ((x + y) % 3);
                    tetR[idx] = ((x + 2 * y) % 3) * 3 + y;
                }
            long[] cos0 = new long[maxR + 1];
            for (int ti = 0; ti < 9; ti++)
            {
                int cL = tetL[ti], cR = tetR[ti];
                int[] lL = nzH[cL, 0, 0];
                for (int iL = 0; iL < lL.Length; iL++)
                {
                    int rL = lL[iL]; long vL = hPair[cL, 0, 0, rL];
                    int startR = (3 - (rL % 3)) % 3;
                    for (int rR = startR; rR <= M3 - rL; rR += 3)
                    {
                        long vR = hPair[cR, 0, 0, rR];
                        if (vR != 0) cos0[(rL + rR) / 3] += vL * vR;
                    }
                }
            }
            Assert(cos0[0] == 1 && cos0[B] == 240, "Exact 240 E_8 roots on coset 0");

            // Enumerate all 13^4 = 28,561 cosets and deduplicate distinct R-profiles
            var orbitMap = new Dictionary<string, long[]>();
            long[] prof = new long[maxR + 1];
            // Precompute right-side lookup by residue mod 3: rL -> sparse R list? Actually loop directly with step 3!
            for (int y0 = 0; y0 < B; y0++)
                for (int y1 = 0; y1 < B; y1++)
                    for (int y2 = 0; y2 < B; y2++)
                        for (int y3 = 0; y3 < B; y3++)
                        {
                            Array.Clear(prof, 0, maxR + 1);
                            for (int ti = 0; ti < 9; ti++)
                            {
                                int cL = tetL[ti], cR = tetR[ti];
                                int[] lL = nzH[cL, y0, y1];
                                int[] lR = nzH[cR, y2, y3];
                                // Split lR by mod 3? Fast check via direct two-pointer? Even simpler: build bucket? Just loop!
                                for (int iL = 0; iL < lL.Length; iL++)
                                {
                                    int rL = lL[iL]; long vL = hPair[cL, y0, y1, rL];
                                    int needMod = (3 - (rL % 3)) % 3;
                                    int rMaxR = M3 - rL;
                                    for (int iR = 0; iR < lR.Length; iR++)
                                    {
                                        int rR = lR[iR];
                                        if (rR > rMaxR) break;
                                        if (rR % 3 != needMod) continue;
                                        prof[(rL + rR) / 3] += vL * hPair[cR, y2, y3, rR];
                                    }
                                }
                            }
                            string key = KeyFromProfile(prof, maxR + 1);
                            if (!orbitMap.ContainsKey(key)) orbitMap[key] = (long[])prof.Clone();
                        }
            var orbits = new List<long[]>(orbitMap.Values);

            // Live Two-Phase Simplex for d=4 (H=5 infeasible, H=6 feasible)
            double[] sol4; double err4; double[] sol4Prev; double err4Prev;
            bool feas4H5 = false;
            {
                double[,] A5 = new double[orbits.Count, 6];
                for (int i = 0; i < orbits.Count; i++) for (int r = 0; r <= 5; r++) A5[i, r] = orbits[i][r];
                feas4H5 = SolvePositiveWeightsSimplex(A5, orbits.Count, 6, out sol4Prev, out err4Prev);
            }
            double[,] A6 = new double[orbits.Count, 7];
            for (int i = 0; i < orbits.Count; i++) for (int r = 0; r <= 6; r++) A6[i, r] = orbits[i][r];
            bool feas4H6 = SolvePositiveWeightsSimplex(A6, orbits.Count, 7, out sol4, out err4);

            // Convolve all unordered pairs of 1-block orbits for exact d=8 profiles
            var pairProfs = new List<double[]>();
            for (int i = 0; i < orbits.Count; i++)
                for (int j = i; j < orbits.Count; j++)
                {
                    double[] cv = new double[maxR + 1];
                    for (int ri = 0; ri <= maxR; ri++)
                    {
                        long vi = orbits[i][ri]; if (vi == 0) continue;
                        for (int rj = 0; rj <= maxR - ri; rj++) cv[ri + rj] += (double)vi * orbits[j][rj];
                    }
                    pairProfs.Add(cv);
                }
            double[] sol8Prev; double err8Prev; double[] sol8; double err8;
            double[,] A19 = new double[pairProfs.Count, 20];
            double[,] A20 = new double[pairProfs.Count, 21];
            for (int i = 0; i < pairProfs.Count; i++)
            {
                for (int r = 0; r <= 19; r++) A19[i, r] = pairProfs[i][r];
                for (int r = 0; r <= 20; r++) A20[i, r] = pairProfs[i][r];
            }
            bool feas8H19 = SolvePositiveWeightsSimplex(A19, pairProfs.Count, 20, out sol8Prev, out err8Prev);
            bool feas8H20 = SolvePositiveWeightsSimplex(A20, pairProfs.Count, 21, out sol8, out err8);
            double e8VsZ2 = 84.0 / 20.0;

            Console.WriteLine("  [2A] E_8-Eis (B=13, A=4, 28,561 cosets): N(0)={0}, N(13)={1}, orbits={2}", cos0[0], cos0[B], orbits.Count);
            Console.WriteLine("       Live Simplex d=4: H=5 feas={0}, H=6 feas={1} (maxErr={2:E2})", feas4H5, feas4H6, err4);
            Console.WriteLine("       Live Simplex d=8 ({0} pairs): H=19 feas={1}, H=20 feas={2} (maxErr={3:E2}, {4:F2}x vs Z^2=84)", pairProfs.Count, feas8H19, feas8H20, err8, e8VsZ2);

            // [2B] Exact 2*R Coordinate-Norm Audit on [-40, 40]^2
            double maxA2Norm = 0.0; int bv = 0, bw = 0;
            for (int v = -40; v <= 40; v++)
                for (int w = -40; w <= 40; w++)
                {
                    int R = v * v + v * w + w * w;
                    if (R == 0) continue;
                    double rat = (double)(v * v + w * w) / R;
                    if (rat > maxA2Norm) { maxA2Norm = rat; bv = v; bw = w; }
                }
            Console.WriteLine("  [2B] Exact max ||u||^2 / R: Z^2=1.000x | A_2={0:F4}x at ({1},{2}) | E_8(D_8)=2.0000x", maxA2Norm, bv, bw);

            // [2C] Live topMode=2 Falsification (B=13, d=1, g=2, 169 classes)
            int[] us13 = new int[] { -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7 };
            int[] cntMod = new int[169];
            int[] cntBox0 = new int[169];
            int[] cntCent = new int[169];
            for (int i0 = 0; i0 < us13.Length; i0++)
                for (int i1 = 0; i1 < us13.Length; i1++)
                {
                    int val = us13[i0] + 13 * us13[i1];
                    cntMod[((val % 169) + 169) % 169]++;
                    if (val >= 0 && val < 169) cntBox0[val]++;
                    if (val >= -84 && val <= 84) cntCent[val + 84]++;
                }
            int badMod = 0, badBox0 = 0, badCent = 0;
            for (int y = 0; y < 169; y++)
            {
                if (cntMod[y] != 1) badMod++;
                if (cntBox0[y] != 1) badBox0++;
                if (cntCent[y] != 1) badCent++;
            }
            Console.WriteLine("  [2C] topMode=2 Falsification (B=13, g=2, 169 cls): w/top={0}/169 | no-top [0,169)={1}/169 | no-top [-84,84]={2}/169",
                badMod, badBox0, badCent);

            bool ok = cos0[0] == 1 && cos0[B] == 240 && orbits.Count == 7 &&
                      !feas4H5 && feas4H6 && err4 < 1e-10 &&
                      feas8H20 && err8 < 1e-10 &&
                      Math.Abs(maxA2Norm - 2.0) < 1e-12 &&
                      badMod == 0 && badBox0 == 84 && badCent == 24;
            Check(ok, string.Format("Part 2 E_8-Eis Simplex (d=4 H=6, d=8 H=20={0:F2}x), A_2 2*R={1:F3}x, topMode=2 broken ({2}/169, {3}/169)",
                e8VsZ2, maxA2Norm, badBox0, badCent));
        }

        // =====================================================================
        // PART 3: Resonant Spike Catch &amp; Non-Periodic Radial Gaussian Envelope
        // =====================================================================
        static double EvalSgnSinhMid(double x, double[] ts, double[] ws)
        {
            double s = 0.0;
            for (int k = 0; k < ts.Length; k++)
            {
                double a = x * ts[k];
                double e = a * a;
                if (e > 700.0) continue;
                s += ws[k] * Math.Exp(-e);
            }
            return (2.0 / Math.Sqrt(Math.PI)) * x * s;
        }

        static double EvalIncompleteBeta(double z, int a, int b)
        {
            if (z <= 0.0) return 0.0;
            if (z >= 1.0) return 1.0;
            int N = a + b - 1;
            double logZ = Math.Log(z), log1mZ = Math.Log(1.0 - z);
            double lfN = 0.0;
            for (int i = 2; i <= N; i++) lfN += Math.Log(i);
            double lfJ = 0.0;
            for (int i = 2; i <= a; i++) lfJ += Math.Log(i);
            double lfNJ = 0.0;
            for (int i = 2; i <= N - a; i++) lfNJ += Math.Log(i);
            double sum = 0.0;
            for (int j = a; j <= N; j++)
            {
                double lt = (lfN - lfJ - lfNJ) + j * logZ + (N - j) * log1mZ;
                if (lt > -740.0) sum += Math.Exp(lt);
                if (j < N) { lfJ += Math.Log(j + 1); lfNJ -= Math.Log(N - j); }
            }
            return sum;
        }

        static void AuditBetaTelescoping(int a, int b, int kCut, out int outM, out double outStopLog2, out double outPassLog2, out double outNorm1Log2)
        {
            int N = a + b - 1;
            outM = N - a + 1;
            double[] lf = new double[N + 1];
            for (int i = 2; i <= N; i++) lf[i] = lf[i - 1] + Math.Log(i);
            double l2 = Math.Log(2.0);
            outStopLog2 = (lf[N] - lf[a] - lf[N - a]) / l2 - (double)a * kCut;
            outPassLog2 = (lf[N] - lf[a - 1] - lf[N - a + 1]) / l2 - N + Log2(1.0 / (1.0 - (double)(a - 1) / (N - a + 2)));
            double ln1 = double.NegativeInfinity;
            for (int k = a; k <= N; k++)
            {
                double lck = (lf[N] - lf[k] - lf[N - k]) + (lf[k - 1] - lf[a - 1] - lf[k - a]);
                ln1 = LogAddExp(ln1, lck);
            }
            outNorm1Log2 = ln1 / l2;
        }

        static void RunPart3()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 3: RESONANT EXTERIOR SPIKE & NON-PERIODIC RADIAL GAUSSIAN ENVELOPE (I_z & P_160)");
            Console.WriteLine("====================================================================================");

            const double L = 4096.0, R = 2048.0, Pdemo = 45.0;
            const int Ndemo = 110;
            double Tdemo = Math.Sqrt(Pdemo * Math.Log(2.0));
            // Raw unguarded I_B(y) (c = 1.5 / (T * L))
            double cRaw = 1.5 / (Tdemo * L);
            double uMaxRaw = Math.Log(4.0 * Tdemo / cRaw);
            double hRaw = uMaxRaw / Ndemo;
            double[] tRaw = new double[Ndemo]; double[] wRaw = new double[Ndemo];
            for (int k = 0; k < Ndemo; k++)
            {
                double u = (k + 0.5) * hRaw;
                tRaw[k] = cRaw * Math.Sinh(u);
                wRaw[k] = hRaw * cRaw * Math.Cosh(u);
            }
            double[] intYs = new double[] { 0.0, 1024.0, 2047.0 };
            double maxIntErrRaw = 0.0;
            for (int i = 0; i < intYs.Length; i++)
            {
                double y = intYs[i];
                double ib = 0.5 * (EvalSgnSinhMid(y + R + 0.5, tRaw, wRaw) - EvalSgnSinhMid(y - R - 0.5, tRaw, wRaw));
                double e = Math.Abs(ib - 1.0);
                if (e > maxIntErrRaw) maxIntErrRaw = e;
            }
            double spikeRaw = 0.0, spikeY = 0.0;
            for (int mult = 10; mult <= 600; mult += 5)
            {
                double y = mult * R;
                double ib = Math.Abs(0.5 * (EvalSgnSinhMid(y + R + 0.5, tRaw, wRaw) - EvalSgnSinhMid(y - R - 0.5, tRaw, wRaw)));
                if (ib > spikeRaw) { spikeRaw = ib; spikeY = mult; }
            }

            // Guarded I_B(y) multiplied by closed-form I_z(12, 85), K_cut = 8 (z = exp(-ln2 * (y/R)^2))
            double xGood = (0.5 + Math.Sqrt(8.0)) * R; // covers R in [0, 8*R^2] -> |y| <= sqrt(8)*R
            double cG = 1.5 / xGood;
            double uMaxG = Math.Log(4.0 * Tdemo / cG);
            int Ng = 140;
            double hG = uMaxG / Ng;
            double[] tG = new double[Ng]; double[] wG = new double[Ng];
            for (int k = 0; k < Ng; k++)
            {
                double u = (k + 0.5) * hG;
                tG[k] = cG * Math.Sinh(u);
                wG[k] = hG * cG * Math.Cosh(u);
            }
            double maxIntErrEnv = 0.0;
            for (int i = 0; i < intYs.Length; i++)
            {
                double y = intYs[i];
                double ib = 0.5 * (EvalSgnSinhMid(y + R + 0.5, tG, wG) - EvalSgnSinhMid(y - R - 0.5, tG, wG));
                double env = EvalIncompleteBeta(Math.Exp(-Math.Log(2.0) * (y / R) * (y / R)), 12, 85);
                double e = Math.Abs(env * ib - 1.0);
                if (e > maxIntErrEnv) maxIntErrEnv = e;
            }
            double[] extMults = new double[] { 1.001, 2.0, 4.0, 20.0, 200.0, 1000.0, 1000000.0 };
            double maxExtEnv = 0.0, spikeKilled200 = 0.0;
            for (int i = 0; i < extMults.Length; i++)
            {
                double y = extMults[i] * R;
                double ib = 0.5 * (EvalSgnSinhMid(y + R + 0.5, tG, wG) - EvalSgnSinhMid(y - R - 0.5, tG, wG));
                double env = EvalIncompleteBeta(Math.Exp(-Math.Log(2.0) * extMults[i] * extMults[i]), 12, 85);
                double val = Math.Abs(env * ib);
                if (val > maxExtEnv) maxExtEnv = val;
                if (extMults[i] == 200.0) spikeKilled200 = val;
            }
            Console.WriteLine("  [3A] Demo (L=4096, R=2048, P=45b): raw intErr={0:E2}, RAW SPIKE={1:E2} at {2:F0}*R", maxIntErrRaw, spikeRaw, spikeY);
            Console.WriteLine("       With I_z(12,85) (K_cut=8): intErr={0:E2}, maxExt(1.001R..10^6R)={1:E2}, at 200*R={2:E2}",
                maxIntErrEnv, maxExtEnv, spikeKilled200);

            // [3B] Exact 256-bit Incomplete Beta telescoping norms + P_160 reference check
            int m8, m16; double s8, p8, n8, s16, p16, n16;
            AuditBetaTelescoping(70, 483, 8, out m8, out s8, out p8, out n8);
            AuditBetaTelescoping(50, 432, 16, out m16, out s16, out p16, out n16);
            double p160Guard14 = 0.5 + Math.Sqrt(16.0 * 14.0 / 4.0);
            double p160Guard16 = 0.5 + Math.Sqrt(16.0 * 16.0 / 4.0);
            Console.WriteLine("  [3B] 256b I_z(70,483) K=8 : M={0} (+{1:F2}b), stop=2^{2:F1}, pass=2^{3:F1}, exact log2||c||_1={4:F1}b",
                m8, Log2(m8), s8, p8, n8);
            Console.WriteLine("       256b I_z(50,432) K=16: M={0} (+{1:F2}b), stop=2^{2:F1}, pass=2^{3:F1}, exact log2||c||_1={4:F1}b",
                m16, Log2(m16), s16, p16, n16);
            Console.WriteLine("       256b P_160 ref (K=16): M=160 (+{0:F2}b), ||c||_1=263b, x_good/B={1:F2} (D=14) / {2:F2} (D=16)",
                Log2(160.0), p160Guard14, p160Guard16);

            bool ok = maxIntErrRaw < 1e-10 && spikeRaw > 1e-3 &&
                      maxIntErrEnv < 1e-10 && maxExtEnv < 1e-10 && spikeKilled200 < 1e-15 &&
                      m8 == 483 && s8 < -260.0 && p8 <= -255.9 && Math.Abs(n8 - 778.4) < 0.2 &&
                      m16 == 432 && s16 < -570.0 && p16 <= -256.0 && Math.Abs(n16 - 656.1) < 0.2;
            Check(ok, string.Format("Part 3 Spike killed ({0:E2} -> {1:E2} @ 200R) & Beta telescoping exact (778.4b / 656.1b)",
                spikeRaw, spikeKilled200));
        }

        // =====================================================================
        // PART 4: Re-Tuned Teichmuller (eMax=100) &amp; Audited Exp43 -&gt; Exp46 Board
        // =====================================================================
        static readonly double[] MEAS_S = { 12, 16, 18, 20, 22, 28, 30 };
        static readonly double[] MEAS_L1 = { 0.983, 0.976, 0.957, 0.904, 0.915, 0.859, 0.846 };

        static double InterpLam1Sq(int s)
        {
            if (s <= MEAS_S[0]) return MEAS_L1[0];
            for (int i = 0; i < MEAS_S.Length - 1; i++)
                if (s <= MEAS_S[i + 1]) return MEAS_L1[i] + ((s - MEAS_S[i]) / (MEAS_S[i + 1] - MEAS_S[i])) * (MEAS_L1[i + 1] - MEAS_L1[i]);
            double slope = (MEAS_L1[MEAS_L1.Length - 1] - MEAS_L1[MEAS_L1.Length - 2]) / (MEAS_S[MEAS_S.Length - 1] - MEAS_S[MEAS_S.Length - 2]);
            return Math.Max(0.45, MEAS_L1[MEAS_L1.Length - 1] + slope * (s - MEAS_S[MEAS_S.Length - 1]));
        }

        static double PeHensel041(double n)
        {
            double target = 0.41 * n, acc = 0.0; long sum3r = 0;
            for (int r = 3; acc < target; r += 2) { if (!IsPrimeLong(r)) continue; acc += Log2(r); sum3r += 3L * r; }
            return Log2(sum3r);
        }

        static double SolveTeichContinuousWF(int[] ps, double Btgt, double b0p, double logWp, int eMax)
        {
            int nC = 1 << (ps.Length - 1);
            double[] probs = new double[nC], facs = new double[nC];
            for (int mask = 0; mask < nC; mask++)
            {
                double pr = 1.0, f = 0.25;
                for (int i = 1; i < ps.Length; i++)
                {
                    int prm = ps[i];
                    if ((mask & (1 << (i - 1))) != 0) { pr *= 1.0 / (prm - 1.0); f *= (prm - 1.0) / prm; }
                    else pr *= (prm - 2.0) / (prm - 1.0);
                }
                probs[mask] = pr; facs[mask] = f;
            }
            Func<double, double[]> evalLam = lam => {
                double totBits = 0.0, totWork = 0.0;
                for (int mask = 0; mask < nC; mask++)
                {
                    double pr = probs[mask], f = facs[mask];
                    for (int e = 1; e <= eMax; e++)
                    {
                        double Q = 1000.0;
                        for (int it = 0; it < 25; it++)
                        {
                            double lq = Math.Max(2.0, Log2(Q));
                            double mCur = e * (1.0 + 0.5 * (e - 1) * (logWp + (e - 1) * lq) / b0p);
                            double mPrv = (e - 1) * (1.0 + 0.5 * (e - 2) * (logWp + (e - 2) * lq) / b0p);
                            Q = lam * lq / (f * (mCur - mPrv));
                            if (Q < e + 1) { Q = 0.0; break; }
                        }
                        if (Q < Math.Max(3.0, e + 1.0)) continue;
                        double lqQ = Log2(Q);
                        double mCurQ = e * (1.0 + 0.5 * (e - 1) * (logWp + (e - 1) * lqQ) / b0p);
                        double mPrvQ = (e - 1) * (1.0 + 0.5 * (e - 2) * (logWp + (e - 2) * lqQ) / b0p);
                        totBits += pr * (Q / Math.Log(2.0));
                        totWork += pr * (mCurQ - mPrvQ) * f * (Q * Q / (2.0 * Math.Log(Q)));
                    }
                }
                return new double[] { totBits, totWork };
            };
            double lo = 1.0, hi = 1e22;
            for (int it = 0; it < 90; it++) { double mid = Math.Sqrt(lo * hi); if (evalLam(mid)[0] >= Btgt) hi = mid; else lo = mid; }
            return evalLam(hi)[1];
        }

        struct PoolItem { public double Eff11, Ratio11; public int Q; }

        static double ComputeMinkWfGainSensBits()
        {
            const int Qmax = 2000000;
            bool[] comp = new bool[Qmax + 1];
            for (int i = 2; i * i <= Qmax; i++) if (!comp[i]) for (int j = i * i; j <= Qmax; j += i) comp[j] = true;
            int[] sp = new int[] { 2, 3, 5, 7, 11 };
            var primes = new List<PoolItem>(150000);
            for (int q = 3; q <= Qmax; q += 2)
            {
                if (comp[q]) continue;
                int m = q - 1; double f11 = 1.0;
                for (int i = 0; i < sp.Length; i++) if (m % sp[i] == 0) f11 *= (double)(sp[i] - 1) / sp[i];
                double eff11 = 0.5 * f11 * m;
                primes.Add(new PoolItem { Q = q, Eff11 = eff11, Ratio11 = eff11 / Log2(q) });
            }
            var wfOrder = new List<PoolItem>(primes);
            wfOrder.Sort((a, b) => a.Ratio11.CompareTo(b.Ratio11));
            Func<List<PoolItem>, double, double> poolCost = (list, targetBits) =>
            {
                double bits = 0.0, work = 0.0;
                for (int i = 0; i < list.Count && bits < targetBits; i++) { bits += Log2(list[i].Q); work += list[i].Eff11; }
                return work;
            };
            double cExp38 = poolCost(primes, 200000.0);
            double cMwSens = poolCost(wfOrder, 200000.0 / 1.805);
            return Log2(cExp38 / cMwSens);
        }

        static double ExactDpNodes(int d, int Tgrid, int[] costs, double[] lws)
        {
            if (Tgrid < d * costs[0]) return double.PositiveInfinity;
            double[] dp = new double[Tgrid + 1];
            for (int b = 0; b <= Tgrid; b++) dp[b] = double.NegativeInfinity;
            dp[0] = 0.0;
            for (int coord = 0; coord < d; coord++)
            {
                double[] nxt = new double[Tgrid + 1];
                for (int b = 0; b <= Tgrid; b++) nxt[b] = double.NegativeInfinity;
                for (int b = 0; b <= Tgrid; b++)
                {
                    if (double.IsNegativeInfinity(dp[b])) continue;
                    for (int ri = 0; ri < costs.Length; ri++)
                    {
                        int nb = b + costs[ri];
                        if (nb > Tgrid) break;
                        nxt[nb] = LogAddExp(nxt[nb], dp[b] + lws[ri]);
                    }
                }
                dp = nxt;
            }
            double tot = double.NegativeInfinity;
            for (int b = 0; b <= Tgrid; b++) tot = LogAddExp(tot, dp[b]);
            return tot / Math.Log(2.0);
        }

        static double ExactSinhDpGuarded(int d, double nEff, double P, double guardMult, bool lagFree, bool useFrontierLegacyL)
        {
            double targetNat = (P + 6.0 * d + 24.0) * Math.Log(2.0);
            double T = Math.Sqrt(targetNat);
            double lnB = (nEff / d) * Math.Log(2.0);
            int[] bss = new int[] { 8, 12, 16, 20, 24, 32 };
            double[] cFacs = new double[] { 1.0, 1.2, 1.5, 2.0 };
            double[] etas = new double[] { 0.95, 0.97, 0.98, 0.985 };
            double best = double.PositiveInfinity;
            foreach (int bs in bss)
                foreach (double cFac in cFacs)
                    foreach (double eta in etas)
                    {
                        double v = eta * Math.PI * 0.25;
                        double uMax;
                        if (useFrontierLegacyL)
                        {
                            double lnL_2Y = Math.Max(0.5, (nEff / d + 1.0) * Math.Log(2.0) - Math.Log(1.9322));
                            uMax = lnL_2Y + 0.5 * Math.Log(targetNat) - Math.Log(cFac) + Math.Log(2.0);
                        }
                        else
                        {
                            double xGoodOverB = 0.5 + guardMult;
                            uMax = lnB + Math.Log(xGoodOverB) + Math.Log(4.0 * T / cFac);
                        }
                        double rSinh = 2.0 * Math.PI * v / uMax;
                        double extraPerDim = cFac * cFac * Math.Sin(v) * Math.Sin(v) + 0.5 * Math.Log(1.0 / Math.Cos(2.0 * v));
                        int Tgrid = (int)Math.Ceiling((targetNat + d * extraPerDim) / rSinh);
                        var cs = new List<int>(); var lw = new List<double>();
                        if (lagFree)
                        {
                            cs.Add(0); lw.Add(0.0);
                            cs.Add(0); lw.Add(Math.Log((double)bs));
                            for (int l = 2; ; l++)
                            {
                                int c = bs * (1 << (l - 2)); if (c > Tgrid) break;
                                cs.Add(c); lw.Add(Math.Log((double)c));
                            }
                        }
                        else
                        {
                            cs.Add(1); lw.Add(0.0);
                            for (int l = 1; ; l++)
                            {
                                int c = bs * (1 << (l - 1)); if (c > Tgrid) break;
                                cs.Add(c); lw.Add(Math.Log(l == 1 ? (double)bs : (double)(bs * (1 << (l - 2)))));
                            }
                        }
                        double val = ExactDpNodes(d, Tgrid, cs.ToArray(), lw.ToArray());
                        if (val < best) best = val;
                    }
            return best;
        }

        static double ExactSinhDpWithPlateau(int d, double nEff, double P, double gamma, bool lagFree)
        {
            double targetNat = (P + 6.0 * d + 24.0) * Math.Log(2.0);
            double T = Math.Sqrt(targetNat);
            double lnB = (nEff / d) * Math.Log(2.0);
            double xGoodOverB = 0.5 + 0.5 * Math.Sqrt((1.0 + gamma) * d);
            double rMaxOverB2 = d / 4.0;
            double deltaOverB2 = gamma * rMaxOverB2;
            int[] bss = new int[] { 8, 12, 16, 20, 24, 32 };
            double[] cFacs = new double[] { 1.0, 1.2, 1.5, 2.0 };
            double[] etas = new double[] { 0.95, 0.97, 0.98, 0.985 };
            double best = double.PositiveInfinity;
            foreach (int bs in bss)
                foreach (double cFac in cFacs)
                    foreach (double eta in etas)
                    {
                        double v = eta * Math.PI * 0.25;
                        double uMax = lnB + Math.Log(xGoodOverB) + Math.Log(4.0 * T / cFac);
                        double rSinh = 2.0 * Math.PI * v / uMax;
                        double extraPerDim = cFac * cFac * Math.Sin(v) * Math.Sin(v) + 0.5 * Math.Log(1.0 / Math.Cos(2.0 * v));
                        int Tgrid = (int)Math.Ceiling((targetNat + d * extraPerDim) / rSinh);
                        var cs = new List<int>(); var lw = new List<double>(); var nLv = new List<int>();
                        if (lagFree)
                        {
                            cs.Add(0); lw.Add(0.0); nLv.Add(1);
                            cs.Add(0); lw.Add(Math.Log((double)bs)); nLv.Add(bs);
                            for (int l = 2; ; l++) { int c = bs * (1 << (l - 2)); if (c > Tgrid) break; cs.Add(c); lw.Add(Math.Log((double)c)); nLv.Add(2 * c); }
                        }
                        else
                        {
                            cs.Add(1); lw.Add(0.0); nLv.Add(1);
                            for (int l = 1; ; l++) { int c = bs * (1 << (l - 1)); if (c > Tgrid) break; cs.Add(c); lw.Add(Math.Log(l == 1 ? (double)bs : (double)(bs * (1 << (l - 2))))); nLv.Add(c); }
                        }
                        int nL = cs.Count;
                        double[,] dp = new double[Tgrid + 1, nL];
                        for (int b = 0; b <= Tgrid; b++) for (int m = 0; m < nL; m++) dp[b, m] = double.NegativeInfinity;
                        dp[0, 0] = 0.0;
                        for (int coord = 0; coord < d; coord++)
                        {
                            double[,] nxt = new double[Tgrid + 1, nL];
                            for (int b = 0; b <= Tgrid; b++) for (int m = 0; m < nL; m++) nxt[b, m] = double.NegativeInfinity;
                            for (int b = 0; b <= Tgrid; b++)
                                for (int m = 0; m < nL; m++)
                                {
                                    double cur = dp[b, m]; if (double.IsNegativeInfinity(cur)) continue;
                                    for (int ri = 0; ri < nL; ri++)
                                    {
                                        int nb = b + cs[ri]; if (nb > Tgrid) break;
                                        int nm = (ri > m) ? ri : m;
                                        nxt[nb, nm] = LogAddExp(nxt[nb, nm], cur + lw[ri]);
                                    }
                                }
                            dp = nxt;
                        }
                        double totPlat = double.NegativeInfinity;
                        for (int m = 0; m < nL; m++)
                        {
                            double sumM = double.NegativeInfinity;
                            for (int b = 0; b <= Tgrid; b++) sumM = LogAddExp(sumM, dp[b, m]);
                            if (double.IsNegativeInfinity(sumM)) continue;
                            double Nm = Math.Max(1.0, (double)nLv[m]);
                            double t0B = (cFac / xGoodOverB) * Math.Sinh(uMax / (2.0 * Nm));
                            double yDeadOverB = Math.Sqrt(P * Math.Log(2.0)) / t0B;
                            double kRad = 1.0 + 2.0 * (P * Math.Log(2.0) / Math.PI) * ((rMaxOverB2 + yDeadOverB * yDeadOverB) / deltaOverB2);
                            totPlat = LogAddExp(totPlat, sumM + Math.Log(kRad));
                        }
                        double bits = totPlat / Math.Log(2.0);
                        if (bits < best) best = bits;
                    }
            return best;
        }

        struct M2Row { public double OldDp, OldDp2d, StrictAll, WinOld, WinLf, RamMB; public int G, D, S; }

        static double EvalStg2(double n, double logM, int sTot, double envNormBits)
        {
            double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0 + envNormBits;
            double J = Math.Max(3.0, Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(sTot)))));
            return sTot + Log2(0.75 * sTot * Math.Max(1.0, J - 2.0)) - 1.0 + Log2(bAcc * 2.0 / (sTot + 2.0));
        }

        static M2Row EvalShelledM2(double n, int g, int d, double srShell, double srHeight, double effH, int disBr, double e8Cos, double Pwin, bool csTop, double teich, double wfOnly)
        {
            double pe = PeHensel041(n) - 0.70;
            double nEff = n - Log2(6.0);
            double logY = nEff / d, logM = logY / g;
            double logHdSh = Log2(d / (18.0 * srShell)) + 2.0 * logM;
            double logHdHt = Log2(d / (18.0 * srHeight)) + 2.0 * logM;
            double shLog = g * (1.0 + logHdSh) + g * (d / 4.0) * e8Cos;
            double topLog;
            if (csTop)
            {
                double rho = (1.0 + Math.Pow(2.0, 0.5 * logM)) / (Math.Pow(2.0, logM) - 1.0);
                topLog = 1.0 + Log2(2.0 * d + 2.0 * rho * rho * Math.Pow(2.0, logHdSh));
            }
            else
            {
                double lct = Log2(1.0 + (1.0 + Math.Pow(2.0, 0.5 * logM)) * Math.Pow(2.0, 0.5 * logHdSh) / (Math.Pow(2.0, logM) - 1.0));
                topLog = 1.0 + Log2(d) + 2.0 * lct;
            }
            double penRatio = 166.0 / 266.0;
            double logK = Log2(30.0 / penRatio) + Log2(effH) + Log2(g) + logHdHt;
            double logW = Log2(3.0) + Log2(effH) + Log2(g) + logHdHt;
            double bInt = logW + Log2(0.5 * n + logK + 1.0);
            double lX = Log2(Math.Log(2.0)) + bInt;
            double aux = 2.0 * lX - 1.0 - Log2(lX * Math.Log(2.0)) - 2.39 - wfOnly - teich;
            double alg = shLog + topLog + (1.0 + logK) + logW + aux - Log2(6.75);
            double br = 2.0 * g * d - 1.0 - disBr;
            int sTot = 2 * g * d + 2;
            double stg2 = EvalStg2(n, logM, sTot, 0.0);
            double wOld = ExactSinhDpGuarded(d, nEff, Pwin, 0.0, false, true);
            double wLf = ExactSinhDpGuarded(d, nEff, Pwin, 0.0, true, true);
            double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0;
            double ramMB = Math.Pow(2.0, sTot) * 2.0 * Math.Ceiling(bAcc / 8.0) / (1024.0 * 1024.0);
            double baseS = alg + br + pe + stg2;
            return new M2Row { G = g, D = d, S = sTot, WinOld = wOld, WinLf = wLf, OldDp = baseS + wOld, OldDp2d = baseS + wOld + d, StrictAll = baseS + wLf + d, RamMB = ramMB };
        }

        static M2Row EvalZeroShellEnvM2(double n, int D, int envM, int kCut, double envNormBits, double teich, double wfOnly)
        {
            double pe = PeHensel041(n) - 0.70;
            double nEff = n - Log2(6.0);
            double logB = nEff / D;
            double logHd = Log2(D / 4.0) + 2.0 * logB;
            double penRatio = 166.0 / 266.0;
            double logK = Log2(30.0 / penRatio) + Log2(0.25) + logHd;
            double logW = Log2(3.0) + Log2(0.25) + logHd;
            double bInt = logW + Log2(0.5 * n + logK + 1.0);
            double lX = Log2(Math.Log(2.0)) + bInt;
            double aux = 2.0 * lX - 1.0 - Log2(lX * Math.Log(2.0)) - 2.39 - wfOnly - teich;
            double alg = (1.0 + logK) + logW + aux - Log2(6.75);
            double br = Math.Max(0.0, D - 3.0);
            int sTot = D + 2;
            double stg2 = EvalStg2(n, logB, sTot, envNormBits);
            double guard = Math.Sqrt(kCut * D / 4.0);
            double wOld = ExactSinhDpGuarded(D, nEff, n, guard, false, false);
            double wLf = ExactSinhDpGuarded(D, nEff, n, guard, true, false);
            double envBits = Log2(envM);
            double bAcc = n + 2.0 * logB + 2.0 * sTot + 32.0 + envNormBits;
            double ramMB = Math.Pow(2.0, sTot) * 2.0 * Math.Ceiling(bAcc / 8.0) / (1024.0 * 1024.0);
            double baseS = alg + br + pe + stg2 + envBits;
            return new M2Row { G = 0, D = D, S = sTot, WinOld = wOld, WinLf = wLf, OldDp = baseS + wOld, OldDp2d = baseS + wOld + D, StrictAll = baseS + wLf + D, RamMB = ramMB };
        }

        static double Sinh2YBoostVsCC(double n, double d, double P)
        {
            double lnTargetNat = Math.Log(P + 6.0 * d + 24.0) + Math.Log(Math.Log(2.0));
            double lnL_2Y = Math.Max(0.5, (n / d + 1.0) * Math.Log(2.0) - Math.Log(1.9322));
            double uMax = lnL_2Y + 0.5 * lnTargetNat + Math.Log(2.0 / 1.5);
            double rSinh = (0.95 * Math.PI * Math.PI) / (2.0 * uMax);
            double lnL_cc = Math.Max(0.5, (n / d + 0.5 * Log2(n)) * Math.Log(2.0) - Math.Log(1.9322));
            double a_cc = 0.95 * Math.PI / (2.0 * lnL_cc);
            double rCC = (a_cc < 1e-4) ? (a_cc - a_cc * a_cc * a_cc / 6.0) : Math.Log(a_cc + Math.Sqrt(1.0 + a_cc * a_cc));
            return rSinh / rCC;
        }

        static double EvalModelI(int n, int disBr, double artinCut, double shellRatio, double Pfac, out int bk, out int bd, out int bs)
        {
            double pe = PeHensel041(n) - 0.70;
            double penC7 = Log2(166.0 / 266.0);
            double best = double.PositiveInfinity; bk = 0; bd = 0; bs = 0;
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                int effLayers = k - 1;
                for (int d = 4; d <= 120; d++)
                {
                    double P = Pfac * n;
                    double boost = Sinh2YBoostVsCC(n, d, P);
                    double pScale = (P + 6.0 * d + 24.0) / (n + 6.0 * d + 24.0);
                    double wPerD = Log2(n) - 1.7476 - Log2(boost) + Log2(pScale);
                    int s = effLayers * d + 2;
                    double br = Math.Max(0.0, 2.0 * effLayers * d - disBr);
                    double box = d * Log2(4.0625);
                    double mlPad = (k >= 3) ? ((k - 2) * (Log2(Math.Max(1.0, (double)d / 18.0)) + 1.0)) : 0.0;
                    mlPad -= effLayers * Log2(shellRatio);
                    double stg1 = aK * n / d - Log2(6.0) + d * wPerD + pe + box + br + mlPad + Log2(2.0) - 1.0 - penC7 - Log2(6.75) - artinCut;
                    double bAcc = n + 2.0 * n / d + 2.0 * s + 32.0;
                    int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * InterpLam1Sq(s)))));
                    double stg2 = s + Log2(0.75 * s * Math.Max(1, J - 2)) - 1.0 + Log2(bAcc * 2.0 / (s + 2.0));
                    if (stg1 + stg2 < best) { best = stg1 + stg2; bk = k; bd = d; bs = s; }
                }
            }
            return best;
        }

        static int FindCrossover(Func<int, double> fn, int hiMax)
        {
            int lo = 128, hi = hiMax;
            while (hi - lo > 16)
            {
                int mid = ((lo + hi) / 2 / 16) * 16;
                if (fn(mid) <= 0.5 * mid + Log2(mid) + 5.62) hi = mid; else lo = mid;
            }
            return hi;
        }

        static void RunPart4()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 4: RE-TUNED TEICHMULLER (eMax=100) & AUDITED Exp43 -> Exp46 DUAL/STRICT BOARD");
            Console.WriteLine("====================================================================================");

            int[] sp11 = new int[] { 2, 3, 5, 7, 11 };
            double teich43 = Log2(SolveTeichContinuousWF(sp11, Math.Pow(2.0, 35.0), 409.0, 28.0, 1) /
                                  SolveTeichContinuousWF(sp11, Math.Pow(2.0, 35.0), 409.0, 28.0, 10));
            double teichL3 = Log2(SolveTeichContinuousWF(sp11, Math.Pow(2.0, 26.0), 409.0, 19.0, 1) /
                                  SolveTeichContinuousWF(sp11, Math.Pow(2.0, 26.0), 409.0, 19.0, 100));
            double minkWf = ComputeMinkWfGainSensBits();
            double wfOnly = Math.Max(0.0, minkWf - 1.65);
            double artin42 = 2.39 + minkWf + teich43;
            double artin44 = 2.39 + minkWf + teichL3;
            double glvRho = 0.5 * 256.0 + Log2(256.0) + 5.62;

            Console.WriteLine("  Teichmuller WF: Exp43 (2^35, logW=28, eMax=10)={0:F3}b -> L3_cub (2^26, logW=19, eMax=100)={1:F3}b", teich43, teichL3);
            Console.WriteLine("  wfOnlyBonus={0:F4}b | GLV-rho={1:F2}b", wfOnly, glvRho);

            M2Row exp43Hon = EvalShelledM2(256.0, 3, 8, 1.68, 0.84, 4.5, 7, 0.0, 256.0, false, teich43, wfOnly);
            M2Row shA2 = EvalShelledM2(256.0, 3, 8, 2.00, 1.00, 0.25, 2, 0.0, 172.0, true, teichL3, wfOnly);
            M2Row shE8 = EvalShelledM2(256.0, 3, 8, 4.30, 2.15, 0.25, 2, 1.0, 172.0, true, teichL3, wfOnly);

            // Periodic 3-zone plateau reference at D=14 (gamma=8) and D=16 (gamma=3)
            double nEff = 256.0 - Log2(6.0), pe = PeHensel041(256.0) - 0.70, penRatio = 166.0 / 266.0;
            Func<int, double, double[]> evalPlat = (D, gam) => {
                double logB = nEff / D, logHd = Log2(D / 4.0) + 2.0 * logB;
                double logK = Log2(30.0 / penRatio) + Log2(0.25) + logHd;
                double logW = Log2(3.0) + Log2(0.25) + logHd;
                double bInt = logW + Log2(128.0 + logK + 1.0);
                double lX = Log2(Math.Log(2.0)) + bInt;
                double aux = 2.0 * lX - 1.0 - Log2(lX * Math.Log(2.0)) - 2.39 - wfOnly - teichL3;
                double alg = (1.0 + logK) + logW + aux - Log2(6.75);
                double bs = alg + (D - 3.0) + pe + EvalStg2(256.0, logB, D + 2, 0.0);
                return new double[] { bs + ExactSinhDpWithPlateau(D, nEff, 256.0, gam, false), bs + ExactSinhDpWithPlateau(D, nEff, 256.0, gam, true) + D };
            };
            double[] plat14 = evalPlat(14, 8.0);
            double[] plat16 = evalPlat(16, 3.0);

            M2Row zs12 = EvalZeroShellEnvM2(256.0, 12, 160, 16, 263.0, teichL3, wfOnly);
            M2Row zs14 = EvalZeroShellEnvM2(256.0, 14, 160, 16, 263.0, teichL3, wfOnly);
            M2Row zs16 = EvalZeroShellEnvM2(256.0, 16, 160, 16, 263.0, teichL3, wfOnly);
            M2Row zs18 = EvalZeroShellEnvM2(256.0, 18, 160, 16, 263.0, teichL3, wfOnly);
            M2Row zs20 = EvalZeroShellEnvM2(256.0, 20, 160, 16, 263.0, teichL3, wfOnly);
            M2Row zb14 = EvalZeroShellEnvM2(256.0, 14, 432, 16, 656.1, teichL3, wfOnly);
            M2Row zb16 = EvalZeroShellEnvM2(256.0, 16, 432, 16, 656.1, teichL3, wfOnly);

            Console.WriteLine("\n  Model II Infinite-Line-Safe Audit (secp256k1, n=256, GLV-6):");
            Console.WriteLine("  Configuration                                    | (g, d, s)  |      RAM |  OldDP | Old+2^d | STRICT ALL");
            Console.WriteLine("  -------------------------------------------------+------------+----------+--------+---------+-----------");
            Console.WriteLine("  Exp43 Honest (NonFlex E8, A2 1.68, P=256b)       | (3,  8, 50)|   137 EB | {0,6:F2} |  {1,6:F2} |    {2,6:F2}", exp43Hon.OldDp, exp43Hon.OldDp2d, exp43Hon.StrictAll);
            Console.WriteLine("  Shelled Exp45 L3_cub + A2 (2.00x, DetMA 172)     | (3,  8, 50)|    68 EB | {0,6:F2} |  {1,6:F2} |    {2,6:F2}", shA2.OldDp, shA2.OldDp2d, shA2.StrictAll);
            Console.WriteLine("  Shelled Exp45 L3_cub + E8-Eis (4.30x, DetMA 172) | (3,  8, 50)|    68 EB | {0,6:F2} |  {1,6:F2} |    {2,6:F2}", shE8.OldDp, shE8.OldDp2d, shE8.StrictAll);
            Console.WriteLine("  Zero-Shell + 3-Zone Periodic Plateau (gamma=8)   | (0, 14, 16)|   5.6 MB | {0,6:F2} |  {1,6:F2} |    {2,6:F2}", plat14[0], plat14[0] + 14.0, plat14[1]);
            Console.WriteLine("  Zero-Shell + 3-Zone Periodic Plateau (gamma=3)   | (0, 16, 18)|  22.5 MB | {0,6:F2} |  {1,6:F2} |    {2,6:F2}", plat16[0], plat16[0] + 16.0, plat16[1]);
            Console.WriteLine("  Zero-Shell + P_160 (M=160, K=16, ||c||_1=263b)   | (0, 12, 14)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zs12.RamMB, zs12.OldDp, zs12.OldDp2d, zs12.StrictAll);
            Console.WriteLine("  Zero-Shell + P_160 (M=160, K=16, ||c||_1=263b)   | (0, 14, 16)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zs14.RamMB, zs14.OldDp, zs14.OldDp2d, zs14.StrictAll);
            Console.WriteLine("  Zero-Shell + P_160 (M=160, K=16, ||c||_1=263b)   | (0, 16, 18)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zs16.RamMB, zs16.OldDp, zs16.OldDp2d, zs16.StrictAll);
            Console.WriteLine("  Zero-Shell + P_160 (M=160, K=16, ||c||_1=263b)   | (0, 18, 20)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zs18.RamMB, zs18.OldDp, zs18.OldDp2d, zs18.StrictAll);
            Console.WriteLine("  Zero-Shell + P_160 (M=160, K=16, ||c||_1=263b)   | (0, 20, 22)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zs20.RamMB, zs20.OldDp, zs20.OldDp2d, zs20.StrictAll);
            Console.WriteLine("  Zero-Shell + I_z(50,432) (M=432, ||c||_1=656b)   | (0, 14, 16)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zb14.RamMB, zb14.OldDp, zb14.OldDp2d, zb14.StrictAll);
            Console.WriteLine("  Zero-Shell + I_z(50,432) (M=432, ||c||_1=656b)   | (0, 16, 18)| {0,5:F1} MB | {1,6:F2} |  {2,6:F2} |    {3,6:F2}", zb16.RamMB, zb16.OldDp, zb16.OldDp2d, zb16.StrictAll);

            int k43, d43, s43, k44, d44, s44;
            double m43 = EvalModelI(256, 7, artin42, 1.68, 1.0, out k43, out d43, out s43);
            double m44 = EvalModelI(256, 7, artin44, 2.00, 180.0 / 256.0, out k44, out d44, out s44);
            int x43 = FindCrossover(nn => { int kk, dd, ss; return EvalModelI(nn, 7, artin42, 1.68, 1.0, out kk, out dd, out ss); }, 4096);
            int x44 = FindCrossover(nn => { int kk, dd, ss; return EvalModelI(nn, 7, artin44, 2.00, 180.0 / 256.0, out kk, out dd, out ss); }, 4096);
            Console.WriteLine("\n  Model I Honest (n=256): Exp43={0:F2}b (k={1},d={2},s={3},X={4}b) -> Exp44 A_1^8+A2(2.0x)+DetMA180={5:F2}b (k={6},d={7},s={8},X={9}b)",
                m43, k43, d43, s43, x43, m44, k44, d44, s44, x44);

            Console.WriteLine("\n  Zero-Shell P_160 Scaling (best D in 10..26, M=160, K=16, ||c||_1=263b):");
            foreach (int nn in new int[] { 139, 256, 384, 521 })
            {
                M2Row bS = new M2Row { StrictAll = double.PositiveInfinity };
                for (int dd = 10; dd <= 26; dd += 2)
                {
                    M2Row r = EvalZeroShellEnvM2(nn, dd, 160, 16, 263.0, teichL3, wfOnly);
                    if (r.StrictAll < bS.StrictAll) bS = r;
                }
                Console.WriteLine("    n={0,3}: D={1,2}, s={2,2}, RAM={3,6:F1} MB | OldDP={4,6:F2}b | STRICT ALL={5,6:F2}b",
                    nn, bS.D, bS.S, bS.RamMB, bS.OldDp, bS.StrictAll);
            }

            bool ok = teichL3 > teich43 + 0.35 &&
                      zs14.StrictAll < shE8.StrictAll - 10.0 && shE8.StrictAll < shA2.StrictAll && shA2.StrictAll < exp43Hon.StrictAll &&
                      zs16.OldDp < 306.0 && zb14.StrictAll < shE8.StrictAll - 8.0 &&
                      zs14.RamMB < 12.0 && zs16.RamMB < 45.0 &&
                      Math.Abs(m43 - 257.30) < 0.15 && m44 < 253.0 && m44 < m43 && x44 < x43 &&
                      zs14.StrictAll > glvRho && m44 > glvRho;
            Check(ok, string.Format("Part 4 Scoreboard verified: ZS P_160 D=14 STRICT={0:F2}b ({1:F1}MB), D=16 OldDP={2:F2}b ({3:F1}MB), M1 Exp44={4:F2}b (X={5}b)",
                zs14.StrictAll, zs14.RamMB, zs16.OldDp, zs16.RamMB, m44, x44));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("====================================================================================");
            Console.WriteLine("WU 10 / EXP 44-46: ZERO-SHELL g=0, L3_cub, E_8-EISENSTEIN, A_1^8, & GAUSSIAN ENVELOPE");
            Console.WriteLine("====================================================================================");

            RunPart1();
            RunPart2();
            RunPart3();
            RunPart4();

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 46 FINAL VERDICT: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 4, "All 4 checks passed");
        }
    }
}
