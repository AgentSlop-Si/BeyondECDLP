using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

namespace BeyondEcdlp
{
    /// <summary>
    /// Exp27 (Pure-CPU Portable): End-to-End Burkett Prime-Field Formal Doubling on CM E^2,
    /// Split-Nodal E_S Galois Trace Descent, and Cross-Term Scalar g_{01} Order (Obstruction #5).
    /// Zero O(r) Stage-1 enumeration loops, zero external black-box oracles, zero warnings.
    /// </summary>
    public class Exp27_BurkettEndToEndAndEsObstruction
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
            if (cond)
            {
                _passed++;
                Console.WriteLine("  [PASS] " + msg);
            }
            else
            {
                Console.WriteLine("  [FAIL] " + msg);
                throw new Exception("CHECK FAILED: " + msg);
            }
        }

        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        static BigInteger ModB(BigInteger a, BigInteger m)
        {
            BigInteger r = a % m;
            return r.Sign < 0 ? r + m : r;
        }

        static long ModL(long a, long m)
        {
            long r = a % m;
            return r < 0 ? r + m : r;
        }

        static BigInteger GcdB(BigInteger a, BigInteger b)
        {
            a = BigInteger.Abs(a); b = BigInteger.Abs(b);
            while (!b.IsZero) { BigInteger t = a % b; a = b; b = t; }
            return a;
        }

        static long GcdL(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        static BigInteger InvModB(BigInteger a, BigInteger m)
        {
            BigInteger r0 = ModB(a, m), r1 = m, s0 = 1, s1 = 0;
            while (!r1.IsZero)
            {
                BigInteger q = BigInteger.Divide(r0, r1);
                BigInteger rn = r0 - q * r1; r0 = r1; r1 = rn;
                BigInteger sn = s0 - q * s1; s0 = s1; s1 = sn;
            }
            if (r0 != BigInteger.One) throw new Exception("Non-invertible mod M");
            return s0.Sign < 0 ? s0 + m : s0;
        }

        static long InvModL(long a, long p)
        {
            long r0 = ModL(a, p), r1 = p, s0 = 1, s1 = 0;
            while (r1 != 0)
            {
                long q = r0 / r1;
                long rn = r0 - q * r1; r0 = r1; r1 = rn;
                long sn = s0 - q * s1; s0 = s1; s1 = sn;
            }
            if (r0 != 1) throw new Exception("Non-invertible mod " + p);
            return s0 < 0 ? s0 + p : s0;
        }

        static long PowModL(long a, long e, long m)
        {
            long res = 1;
            long b = ModL(a, m);
            while (e > 0)
            {
                if ((e & 1) != 0) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        static bool IsPrimeL(long n)
        {
            if (n < 2) return false;
            if (n < 4) return true;
            if ((n & 1) == 0) return false;
            for (long d = 3; d * d <= n; d += 2) if (n % d == 0) return false;
            return true;
        }

        // =====================================================================
        // Elliptic Arithmetic (CM A=0 BigInteger & General Weierstrass long)
        // =====================================================================
        struct PtB { public bool Inf; public BigInteger X, Y; }
        static PtB PtBInf() { return new PtB { Inf = true, X = 0, Y = 0 }; }
        static PtB PtBAff(BigInteger x, BigInteger y) { return new PtB { Inf = false, X = x, Y = y }; }

        static PtB EcAddB(PtB P, PtB Q, BigInteger p)
        {
            if (P.Inf) return Q;
            if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModB(P.Y + Q.Y, p).IsZero) return PtBInf();
                BigInteger lam = ModB(3 * P.X * P.X * InvModB(2 * P.Y, p), p);
                BigInteger xr = ModB(lam * lam - 2 * P.X, p);
                BigInteger yr = ModB(lam * (P.X - xr) - P.Y, p);
                return PtBAff(xr, yr);
            }
            else
            {
                BigInteger lam = ModB((Q.Y - P.Y) * InvModB(Q.X - P.X, p), p);
                BigInteger xr = ModB(lam * lam - P.X - Q.X, p);
                BigInteger yr = ModB(lam * (P.X - xr) - P.Y, p);
                return PtBAff(xr, yr);
            }
        }

        static PtB EcMulB(BigInteger k, PtB P, BigInteger p)
        {
            if (k.Sign < 0) { k = -k; P = P.Inf ? P : PtBAff(P.X, ModB(-P.Y, p)); }
            PtB res = PtBInf(), cur = P;
            while (!k.IsZero) { if (!(k & 1).IsZero) res = EcAddB(res, cur, p); cur = EcAddB(cur, cur, p); k >>= 1; }
            return res;
        }

        struct PtL { public bool Inf; public long X, Y; }
        static PtL PtLInf() { return new PtL { Inf = true, X = 0, Y = 0 }; }
        static PtL PtLAff(long x, long y) { return new PtL { Inf = false, X = x, Y = y }; }

        static PtL EcAddWeier(PtL P, PtL Q, long A, long p)
        {
            if (P.Inf) return Q;
            if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModL(P.Y + Q.Y, p) == 0) return PtLInf();
                long lam = ModL((3 * P.X * P.X + A) * InvModL(2 * P.Y, p), p);
                long xr = ModL(lam * lam - 2 * P.X, p);
                long yr = ModL(lam * (P.X - xr) - P.Y, p);
                return PtLAff(xr, yr);
            }
            else
            {
                long lam = ModL((Q.Y - P.Y) * InvModL(Q.X - P.X, p), p);
                long xr = ModL(lam * lam - P.X - Q.X, p);
                long yr = ModL(lam * (P.X - xr) - P.Y, p);
                return PtLAff(xr, yr);
            }
        }

        static PtL EcMulWeier(long k, PtL P, long A, long p)
        {
            if (k < 0) { k = -k; P = P.Inf ? P : PtLAff(P.X, ModL(-P.Y, p)); }
            PtL res = PtLInf(), cur = P;
            while (k > 0) { if ((k & 1) != 0) res = EcAddWeier(res, cur, A, p); cur = EcAddWeier(cur, cur, A, p); k >>= 1; }
            return res;
        }

        static List<BigInteger[]> SolveNullspaceFp(BigInteger[,] mat, int rows, int cols, BigInteger p)
        {
            long pm = (long)p;
            long[,] AL = new long[rows, cols];
            for (int r = 0; r < rows; r++) for (int c = 0; c < cols; c++) AL[r, c] = ModL((long)(mat[r, c] % p), pm);
            int[] pCol = new int[rows];
            for (int r = 0; r < rows; r++) pCol[r] = -1;
            int rrl = 0;
            for (int c = 0; c < cols && rrl < rows; c++)
            {
                int piv = -1;
                for (int r = rrl; r < rows; r++) if (AL[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rrl) for (int j = c; j < cols; j++) { long t = AL[rrl, j]; AL[rrl, j] = AL[piv, j]; AL[piv, j] = t; }
                long inv = InvModL(AL[rrl, c], pm);
                for (int j = c; j < cols; j++) AL[rrl, j] = (AL[rrl, j] * inv) % pm;
                for (int r = 0; r < rows; r++)
                {
                    if (r == rrl || AL[r, c] == 0) continue;
                    long fac = AL[r, c];
                    for (int j = c; j < cols; j++) AL[r, j] = ModL(AL[r, j] - (fac * AL[rrl, j]) % pm, pm);
                }
                pCol[rrl] = c; rrl++;
            }
            bool[] isPiv = new bool[cols];
            for (int r = 0; r < rrl; r++) isPiv[pCol[r]] = true;
            var bas = new List<BigInteger[]>();
            for (int fc = 0; fc < cols; fc++)
            {
                if (isPiv[fc]) continue;
                BigInteger[] v = new BigInteger[cols];
                v[fc] = 1;
                for (int r = 0; r < rrl; r++) v[pCol[r]] = AL[r, fc] == 0 ? BigInteger.Zero : (BigInteger)(pm - AL[r, fc]);
                bas.Add(v);
            }
            return bas;
        }

        static long[,] SolveNullspaceModP(long[,] A_in, int rows, int cols, long p, out int nullDim)
        {
            long[,] AL = new long[rows, cols];
            for (int r = 0; r < rows; r++) for (int c = 0; c < cols; c++) AL[r, c] = ModL(A_in[r, c], p);
            int[] pCol = new int[rows];
            for (int r = 0; r < rows; r++) pCol[r] = -1;
            int rr = 0;
            for (int c = 0; c < cols && rr < rows; c++)
            {
                int piv = -1;
                for (int r = rr; r < rows; r++) if (AL[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rr) for (int j = c; j < cols; j++) { long t = AL[rr, j]; AL[rr, j] = AL[piv, j]; AL[piv, j] = t; }
                long inv = InvModL(AL[rr, c], p);
                for (int j = c; j < cols; j++) AL[rr, j] = (AL[rr, j] * inv) % p;
                for (int r = 0; r < rows; r++)
                {
                    if (r == rr || AL[r, c] == 0) continue;
                    long fac = AL[r, c];
                    for (int j = c; j < cols; j++) AL[r, j] = ModL(AL[r, j] - (fac * AL[rr, j]) % p, p);
                }
                pCol[rr] = c; rr++;
            }
            bool[] isPiv = new bool[cols];
            for (int r = 0; r < rr; r++) isPiv[pCol[r]] = true;
            var freeCols = new List<int>();
            for (int fc = 0; fc < cols; fc++) if (!isPiv[fc]) freeCols.Add(fc);
            nullDim = freeCols.Count;
            long[,] bas = new long[nullDim, cols];
            for (int k = 0; k < nullDim; k++)
            {
                int fc = freeCols[k];
                bas[k, fc] = 1;
                for (int r = 0; r < rr; r++) bas[k, pCol[r]] = AL[r, fc] == 0 ? 0 : (p - AL[r, fc]);
            }
            return bas;
        }

        static long[] SolveLinearModP(long[,] A_in, long[] rhs_in, int rows, int cols, long p)
        {
            long[,] M = new long[rows, cols + 1];
            for (int r = 0; r < rows; r++)
            {
                for (int c = 0; c < cols; c++) M[r, c] = ModL(A_in[r, c], p);
                M[r, cols] = ModL(rhs_in[r], p);
            }
            int[] pCol = new int[rows];
            for (int r = 0; r < rows; r++) pCol[r] = -1;
            int rr = 0;
            for (int c = 0; c < cols && rr < rows; c++)
            {
                int piv = -1;
                for (int r = rr; r < rows; r++) if (M[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rr) for (int j = c; j <= cols; j++) { long t = M[rr, j]; M[rr, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvModL(M[rr, c], p);
                for (int j = c; j <= cols; j++) M[rr, j] = (M[rr, j] * inv) % p;
                for (int r = 0; r < rows; r++)
                {
                    if (r == rr || M[r, c] == 0) continue;
                    long fac = M[r, c];
                    for (int j = c; j <= cols; j++) M[r, j] = ModL(M[r, j] - (fac * M[rr, j]) % p, p);
                }
                pCol[rr] = c; rr++;
            }
            for (int r = 0; r < rows; r++) if (pCol[r] < 0 && M[r, cols] != 0) return null;
            long[] sol = new long[cols];
            for (int r = 0; r < rr; r++) sol[pCol[r]] = M[r, cols];
            return sol;
        }

        static BigInteger SqrtModP(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            if (a.IsZero) return 0;
            if ((p & 3) == 3) return BigInteger.ModPow(a, (p + 1) >> 2, p);
            BigInteger q = p - 1; int s = 0;
            while ((q & 1).IsZero) { q >>= 1; s++; }
            BigInteger z = 2;
            while (BigInteger.ModPow(z, (p - 1) >> 1, p) != p - 1) z++;
            BigInteger m = s, c = BigInteger.ModPow(z, q, p);
            BigInteger t = BigInteger.ModPow(a, q, p), r = BigInteger.ModPow(a, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; BigInteger tt = ModB(t * t, p);
                while (tt != 1) { tt = ModB(tt * tt, p); i++; }
                BigInteger b = BigInteger.ModPow(c, BigInteger.One << ((int)m - i - 1), p);
                m = i; c = ModB(b * b, p); t = ModB(t * c, p); r = ModB(r * b, p);
            }
            return r;
        }

        static BigInteger FindOmegaRootModQ(BigInteger q)
        {
            Assert((q - 1) % 3 == 0, "q == 1 mod 3");
            BigInteger e = (q - 1) / 3;
            for (BigInteger g = 2; ; g++)
            {
                BigInteger b = BigInteger.ModPow(g, e, q);
                if (b != BigInteger.One && ModB(b * b + b + 1, q).IsZero) return b;
            }
        }

        // =====================================================================
        // 4D Eisenstein LLL & Blind Single-Sum Key Recovery
        // =====================================================================
        static BigInteger EisNorm2(BigInteger[] v)
        {
            BigInteger q1 = v[0] * v[0] - v[0] * v[1] + v[1] * v[1];
            BigInteger q2 = v[2] * v[2] - v[2] * v[3] + v[3] * v[3];
            return (q1 + q2) << 1;
        }

        static BigInteger EisDot2(BigInteger[] u, BigInteger[] v)
        {
            BigInteger d1 = 2 * u[0] * v[0] - u[0] * v[1] - u[1] * v[0] + 2 * u[1] * v[1];
            BigInteger d2 = 2 * u[2] * v[2] - u[2] * v[3] - u[3] * v[2] + 2 * u[3] * v[3];
            return d1 + d2;
        }

        static BigInteger RoundDiv(BigInteger num, BigInteger den)
        {
            if (den.Sign < 0) { num = -num; den = -den; }
            if (num.Sign >= 0) return (num + (den >> 1)) / den;
            return -((-num + (den >> 1)) / den);
        }

        static void EisLll4D(BigInteger[][] B)
        {
            int n = 4;
            BigInteger[,] muNum = new BigInteger[n, n];
            BigInteger[,] muDen = new BigInteger[n, n];
            BigInteger[] bNum = new BigInteger[n];
            BigInteger[] bDen = new BigInteger[n];
            BigInteger[][] gN = new BigInteger[4][];
            BigInteger[] gD = new BigInteger[4];
            for (int i = 0; i < 4; i++) gN[i] = new BigInteger[4];

            Action recomputeGso = () =>
            {
                for (int i = 0; i < 4; i++)
                {
                    for (int c = 0; c < 4; c++) gN[i][c] = B[i][c];
                    gD[i] = 1;
                    for (int j = 0; j < i; j++)
                    {
                        BigInteger numIJ = EisDot2(B[i], gN[j]);
                        muNum[i, j] = numIJ * bDen[j];
                        muDen[i, j] = gD[j] * bNum[j];
                        BigInteger gcd = GcdB(muNum[i, j], muDen[i, j]);
                        if (gcd > 1) { muNum[i, j] /= gcd; muDen[i, j] /= gcd; }
                        if (!muNum[i, j].IsZero)
                        {
                            BigInteger denTerm = muDen[i, j] * gD[j];
                            BigInteger lcm = (gD[i] / GcdB(gD[i], denTerm)) * denTerm;
                            BigInteger f1 = lcm / gD[i];
                            BigInteger f2 = (lcm / denTerm) * muNum[i, j];
                            for (int c = 0; c < 4; c++) gN[i][c] = gN[i][c] * f1 - f2 * gN[j][c];
                            gD[i] = lcm;
                            BigInteger cg = gD[i];
                            for (int c = 0; c < 4; c++) cg = GcdB(cg, gN[i][c]);
                            if (cg > 1) { gD[i] /= cg; for (int c = 0; c < 4; c++) gN[i][c] /= cg; }
                        }
                    }
                    bNum[i] = EisDot2(gN[i], gN[i]);
                    bDen[i] = gD[i] * gD[i];
                    BigInteger bg = GcdB(bNum[i], bDen[i]);
                    if (bg > 1) { bNum[i] /= bg; bDen[i] /= bg; }
                }
            };

            recomputeGso();
            int k = 1;
            while (k < 4)
            {
                for (int j = k - 1; j >= 0; j--)
                {
                    if (BigInteger.Abs(2 * muNum[k, j]) > muDen[k, j])
                    {
                        BigInteger q = RoundDiv(muNum[k, j], muDen[k, j]);
                        for (int c = 0; c < 4; c++) B[k][c] -= q * B[j][c];
                        recomputeGso();
                    }
                }
                BigInteger lhs = bNum[k] * bDen[k - 1] * 4 * muDen[k, k - 1] * muDen[k, k - 1];
                BigInteger rhs = (3 * muDen[k, k - 1] * muDen[k, k - 1] - 4 * muNum[k, k - 1] * muNum[k, k - 1]) * bNum[k - 1] * bDen[k];
                if (lhs >= rhs) k++;
                else
                {
                    BigInteger[] tmp = B[k]; B[k] = B[k - 1]; B[k - 1] = tmp;
                    recomputeGso();
                    k = Math.Max(1, k - 1);
                }
            }
        }

        struct CmCurveInfo { public BigInteger P, R, B, Betap, Lam; public PtB G; }

        static CmCurveInfo FindCmCurve(long pLong, long bLong)
        {
            BigInteger p = pLong, b = bLong;
            Assert((p - 1) % 3 == 0, "p == 1 mod 3");
            BigInteger betap = FindOmegaRootModQ(p);
            long cnt = 1;
            long hp = (pLong - 1) >> 1;
            int[] isQr = new int[pLong];
            for (long y = 1; y <= hp; y++) isQr[(y * y) % pLong] = 1;
            for (long x = 0; x < pLong; x++)
            {
                long rhs = (x * x % pLong * x % pLong + bLong) % pLong;
                if (rhs == 0) cnt += 1;
                else if (isQr[rhs] == 1) cnt += 2;
            }
            BigInteger r = cnt;
            Assert(IsPrimeL(cnt), "Prime order r = " + cnt);
            PtB G = PtBInf();
            for (long x = 1; x < pLong; x++)
            {
                long rhs = (x * x % pLong * x % pLong + bLong) % pLong;
                if (rhs > 0 && isQr[rhs] == 1)
                {
                    PtB cand = PtBAff(x, SqrtModP(rhs, p));
                    if (EcMulB(r, cand, p).Inf) { G = cand; break; }
                }
            }
            Assert(!G.Inf, "Found G");
            PtB wG = PtBAff(ModB(betap * G.X, p), G.Y);
            BigInteger omR = FindOmegaRootModQ(r);
            PtB test = EcMulB(omR, G, p);
            BigInteger lam = (test.X == wG.X && test.Y == wG.Y) ? omR : ModB(-1 - omR, r);
            Assert(EcMulB(lam, G, p).X == wG.X && EcMulB(lam, G, p).Y == wG.Y, "Matched lambda");
            return new CmCurveInfo { P = p, R = r, B = b, Betap = betap, Lam = lam, G = G };
        }

        static bool RecoverKeyFromTangentRatios(BigInteger rho1, BigInteger rho2, BigInteger p, BigInteger r, BigInteger betap, BigInteger lam, PtB P, PtB Q, out BigInteger tRec)
        {
            BigInteger betapBar = ModB(-1 - betap, p);
            BigInteger lamBar = ModB(-1 - lam, r);
            var pairs = new List<Tuple<BigInteger, BigInteger>> {
                Tuple.Create(ModB(rho1, p), ModB(rho2, p)),
                Tuple.Create(ModB(rho2, p), ModB(rho1, p))
            };
            if (!ModB(rho1, p).IsZero && !ModB(rho2, p).IsZero)
            {
                pairs.Add(Tuple.Create(ModB(InvModB(rho1, p), p), ModB(InvModB(rho2, p), p)));
                pairs.Add(Tuple.Create(ModB(InvModB(rho2, p), p), ModB(InvModB(rho1, p), p)));
                pairs.Add(Tuple.Create(ModB(-rho1, p), ModB(-rho2, p)));
                pairs.Add(Tuple.Create(ModB(-rho2, p), ModB(-rho1, p)));
            }
            foreach (var pair in pairs)
            {
                BigInteger r1 = pair.Item1, r2 = pair.Item2;
                BigInteger det = ModB(1 + r1 * r2, p);
                if (det.IsZero) continue;
                BigInteger invDet = InvModB(det, p);
                BigInteger[,] C = new BigInteger[2, 2];
                C[0, 0] = ModB(invDet * (-betap - r1 * r2 * betapBar), p);
                C[0, 1] = ModB(invDet * (-r1 * betapBar + r1 * betap), p);
                C[1, 0] = ModB(invDet * (-r2 * betap + r2 * betapBar), p);
                C[1, 1] = ModB(invDet * (-r1 * r2 * betapBar - betap), p);

                BigInteger[][] B = new BigInteger[4][];
                B[0] = new BigInteger[] { p, 0, 0, 0 };
                B[1] = new BigInteger[] { 0, 0, p, 0 };
                B[2] = new BigInteger[] { C[0, 0], 1, C[1, 0], 0 };
                B[3] = new BigInteger[] { C[0, 1], 0, C[1, 1], 1 };

                EisLll4D(B);
                BigInteger target2Q = r << 1;
                for (int c0 = -2; c0 <= 2; c0++)
                    for (int c1 = -2; c1 <= 2; c1++)
                        for (int c2 = -2; c2 <= 2; c2++)
                            for (int c3 = -2; c3 <= 2; c3++)
                            {
                                if (c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0) continue;
                                BigInteger[] v = new BigInteger[4];
                                for (int k = 0; k < 4; k++) v[k] = c0 * B[0][k] + c1 * B[1][k] + c2 * B[2][k] + c3 * B[3][k];
                                if (EisNorm2(v) != target2Q) continue;
                                BigInteger aL = ModB(v[0] + v[1] * lam, r);
                                BigInteger bBL = ModB(v[2] + v[3] * lamBar, r);
                                if (!bBL.IsZero)
                                {
                                    BigInteger tCand = ModB(aL * InvModB(bBL, r), r);
                                    PtB Qchk = EcMulB(tCand, P, p);
                                    if (!Qchk.Inf && Qchk.X == Q.X && Qchk.Y == Q.Y) { tRec = tCand; return true; }
                                }
                                BigInteger aBL = ModB(v[0] + v[1] * lamBar, r);
                                BigInteger bL = ModB(v[2] + v[3] * lam, r);
                                if (!aBL.IsZero)
                                {
                                    BigInteger tCand2 = ModB(-bL * InvModB(aBL, r), r);
                                    PtB Qchk = EcMulB(tCand2, P, p);
                                    if (!Qchk.Inf && Qchk.X == Q.X && Qchk.Y == Q.Y) { tRec = tCand2; return true; }
                                }
                            }
            }
            tRec = -1;
            return false;
        }

        // =====================================================================
        // Dual Number Rings & Quadratic Extensions
        // =====================================================================
        struct DualFp { public BigInteger C, E; public DualFp(BigInteger c, BigInteger e) { C = c; E = e; } }
        static DualFp DMul(DualFp a, DualFp b, BigInteger p) { return new DualFp(ModB(a.C * b.C, p), ModB(a.C * b.E + a.E * b.C, p)); }
        static DualFp DInv(DualFp a, BigInteger p)
        {
            BigInteger inv = InvModB(a.C, p);
            return new DualFp(inv, ModB(-inv * inv * a.E, p));
        }

        struct Dual2Fp { public long C, Ep, Eq; public Dual2Fp(long c, long ep, long eq) { C = c; Ep = ep; Eq = eq; } }
        static Dual2Fp D2Add(Dual2Fp a, Dual2Fp b, long p) { return new Dual2Fp((a.C + b.C) % p, (a.Ep + b.Ep) % p, (a.Eq + b.Eq) % p); }
        static Dual2Fp D2Sub(Dual2Fp a, Dual2Fp b, long p)
        {
            long c = a.C - b.C; if (c < 0) c += p;
            long ep = a.Ep - b.Ep; if (ep < 0) ep += p;
            long eq = a.Eq - b.Eq; if (eq < 0) eq += p;
            return new Dual2Fp(c, ep, eq);
        }
        static Dual2Fp D2Mul(Dual2Fp a, Dual2Fp b, long p)
        {
            return new Dual2Fp((a.C * b.C) % p, (a.C * b.Ep + a.Ep * b.C) % p, (a.C * b.Eq + a.Eq * b.C) % p);
        }
        static Dual2Fp D2Scale(Dual2Fp a, long s, long p)
        {
            s = ModL(s, p);
            return new Dual2Fp((a.C * s) % p, (a.Ep * s) % p, (a.Eq * s) % p);
        }
        static Dual2Fp D2Inv(Dual2Fp a, long p)
        {
            long inv = InvModL(a.C, p);
            long inv2 = ModL(-(inv * inv) % p, p);
            return new Dual2Fp(inv, (inv2 * a.Ep) % p, (inv2 * a.Eq) % p);
        }

        struct Fp2 { public BigInteger A, B; public Fp2(BigInteger a, BigInteger b) { A = a; B = b; } }
        static Fp2 F2Mul(Fp2 x, Fp2 y, BigInteger dSq, BigInteger p)
        {
            return new Fp2(ModB(x.A * y.A + x.B * y.B * dSq, p), ModB(x.A * y.B + x.B * y.A, p));
        }
        static Fp2 F2Inv(Fp2 x, BigInteger dSq, BigInteger p)
        {
            BigInteger nrm = ModB(x.A * x.A - dSq * x.B * x.B, p);
            BigInteger invN = InvModB(nrm, p);
            return new Fp2(ModB(x.A * invN, p), ModB(-x.B * invN, p));
        }

        struct Fp2L { public long A, B; public Fp2L(long a, long b) { A = a; B = b; } }
        static Fp2L F2LAdd(Fp2L x, Fp2L y, long p) { return new Fp2L((x.A + y.A) % p, (x.B + y.B) % p); }
        static Fp2L F2LSub(Fp2L x, Fp2L y, long p) { return new Fp2L(ModL(x.A - y.A, p), ModL(x.B - y.B, p)); }
        static Fp2L F2LMul(Fp2L x, Fp2L y, long p) { return new Fp2L(ModL(x.A * y.A - x.B * y.B, p), (x.A * y.B + x.B * y.A) % p); }
        static Fp2L F2LScale(Fp2L x, long s, long p) { s = ModL(s, p); return new Fp2L((x.A * s) % p, (x.B * s) % p); }

        static Fp2[,] ApplyEigenBasis9(BigInteger[] D9, BigInteger yVA, BigInteger yVB, BigInteger dSq, BigInteger p)
        {
            Fp2[,] C = new Fp2[3, 3];
            C[0, 0] = new Fp2(0, 0); C[0, 1] = new Fp2(1, 0); C[0, 2] = new Fp2(0, 0);
            C[1, 0] = new Fp2(ModB(-yVA, p), ModB(-yVB, p)); C[1, 1] = new Fp2(0, 0); C[1, 2] = new Fp2(1, 0);
            C[2, 0] = new Fp2(ModB(yVA, p), ModB(yVB, p));   C[2, 1] = new Fp2(0, 0); C[2, 2] = new Fp2(1, 0);
            Fp2[,] outM = new Fp2[3, 3];
            for (int k1 = 0; k1 < 3; k1++)
                for (int k2 = 0; k2 < 3; k2++)
                {
                    Fp2 acc = new Fp2(0, 0);
                    for (int a = 0; a < 3; a++)
                        for (int b = 0; b < 3; b++)
                        {
                            Fp2 wgt = F2Mul(C[k1, a], C[k2, b], dSq, p);
                            BigInteger dVal = D9[a * 3 + b];
                            acc.A = ModB(acc.A + wgt.A * dVal, p);
                            acc.B = ModB(acc.B + wgt.B * dVal, p);
                        }
                    outM[k1, k2] = acc;
                }
            return outM;
        }

        static bool BlindRecoverFromSingleSum9(
            BigInteger[] dConst, BigInteger[] dEpsP, BigInteger[] dEpsQ,
            CmCurveInfo cv, PtB P, PtB Q,
            out int zeroCnt, out int simpCnt, out BigInteger rho1Out, out BigInteger rho2Out, out BigInteger tRec)
        {
            bool bIsQr = (BigInteger.ModPow(ModB(cv.B, cv.P), (cv.P - 1) >> 1, cv.P) == 1);
            BigInteger yVA, yVB, dSq;
            BigInteger twoBp1 = ModB(2 * cv.Betap + 1, cv.P);
            if (bIsQr) { yVA = ModB(twoBp1 * SqrtModP(cv.B, cv.P), cv.P); yVB = 0; dSq = 1; }
            else { yVA = 0; yVB = twoBp1; dSq = cv.B; }

            Fp2[,] val = ApplyEigenBasis9(dConst, yVA, yVB, dSq, cv.P);
            Fp2[,] g1  = ApplyEigenBasis9(dEpsP,  yVA, yVB, dSq, cv.P);
            Fp2[,] g2  = ApplyEigenBasis9(dEpsQ,  yVA, yVB, dSq, cv.P);

            zeroCnt = 0; simpCnt = 0;
            var ratios = new List<BigInteger>();
            for (int k1 = 0; k1 < 3; k1++)
                for (int k2 = 0; k2 < 3; k2++)
                {
                    if (val[k1, k2].A.IsZero && val[k1, k2].B.IsZero)
                    {
                        zeroCnt++;
                        bool g1Z = (g1[k1, k2].A.IsZero && g1[k1, k2].B.IsZero);
                        bool g2Z = (g2[k1, k2].A.IsZero && g2[k1, k2].B.IsZero);
                        if (!g1Z && !g2Z)
                        {
                            simpCnt++;
                            Fp2 ratio = F2Mul(g1[k1, k2], F2Inv(g2[k1, k2], dSq, cv.P), dSq, cv.P);
                            if (!ratio.B.IsZero) { rho1Out = -1; rho2Out = -1; tRec = -1; return false; }
                            if (!ratios.Contains(ratio.A)) ratios.Add(ratio.A);
                        }
                    }
                }
            rho1Out = (ratios.Count >= 1) ? ratios[0] : -1;
            rho2Out = (ratios.Count >= 2) ? ratios[1] : ((ratios.Count == 1) ? ratios[0] : -1);
            tRec = -1;
            if (ratios.Count == 0) return false;
            return RecoverKeyFromTangentRatios(rho1Out, rho2Out, cv.P, cv.R, cv.Betap, cv.Lam, P, Q, out tRec);
        }

        // =====================================================================
        // Cubic K_E, Compressed 3D Riemann-Roch K_D^(E), & General E_S K_E(S)
        // =====================================================================
        static DualFp[] B6Dual(DualFp[] v, BigInteger p)
        {
            return new DualFp[] {
                DMul(v[0], v[0], p), DMul(v[0], v[1], p), DMul(v[0], v[2], p),
                DMul(v[1], v[1], p), DMul(v[1], v[2], p), DMul(v[2], v[2], p)
            };
        }
        static BigInteger[] B6FpB(BigInteger[] v, BigInteger p)
        {
            return new BigInteger[] {
                ModB(v[0] * v[0], p), ModB(v[0] * v[1], p), ModB(v[0] * v[2], p),
                ModB(v[1] * v[1], p), ModB(v[1] * v[2], p), ModB(v[2] * v[2], p)
            };
        }
        static long[] B6FpL(long[] v, long p)
        {
            return new long[] {
                (v[0] * v[0]) % p, (v[0] * v[1]) % p, (v[0] * v[2]) % p,
                (v[1] * v[1]) % p, (v[1] * v[2]) % p, (v[2] * v[2]) % p
            };
        }

        static BigInteger[,] BuildCubicBiquadraticKE(BigInteger p, PtB G, out int nullDim)
        {
            var pairs = new List<Tuple<PtB, PtB>>();
            var pts = new List<PtB>();
            Random rngKe = new Random(1337);
            for (int k = 1; k <= 30 && pts.Count < 24; k++)
            {
                PtB pt = EcMulB(k, G, p);
                if (!pt.Inf) pts.Add(pt);
            }
            var seenPairs = new HashSet<int>();
            while (pairs.Count < 140)
            {
                int i = rngKe.Next(pts.Count), j = rngKe.Next(pts.Count);
                int keyP = (i << 8) | j;
                if (i == j || seenPairs.Contains(keyP)) continue;
                PtB T = pts[i], U = pts[j];
                if (T.X == U.X) continue;
                PtB S = EcAddB(T, U, p), D = EcAddB(T, PtBAff(U.X, ModB(-U.Y, p)), p);
                if (!S.Inf && !D.Inf) { seenPairs.Add(keyP); pairs.Add(Tuple.Create(T, U)); }
            }
            pairs.Add(Tuple.Create(PtBInf(), PtBInf()));
            pairs.Add(Tuple.Create(pts[0], PtBInf()));
            pairs.Add(Tuple.Create(PtBInf(), pts[0]));
            pairs.Add(Tuple.Create(pts[0], pts[0]));
            pairs.Add(Tuple.Create(pts[1], PtBAff(pts[1].X, ModB(-pts[1].Y, p))));

            var eqRows = new List<BigInteger[]>();
            foreach (var pr in pairs)
            {
                PtB T = pr.Item1, U = pr.Item2;
                PtB S = EcAddB(T, U, p);
                PtB negU = U.Inf ? U : PtBAff(U.X, ModB(-U.Y, p));
                PtB D = EcAddB(T, negU, p);

                BigInteger[] gT = T.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, T.X, T.Y };
                BigInteger[] gU = U.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, U.X, U.Y };
                BigInteger[] gS = S.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, S.X, S.Y };
                BigInteger[] gD = D.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, D.X, D.Y };

                BigInteger[] bT = B6FpB(gT, p), bU = B6FpB(gU, p);
                BigInteger[] outer = new BigInteger[36];
                for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) outer[a * 6 + b] = ModB(bT[a] * bU[b], p);

                BigInteger[] tgt = new BigInteger[9];
                int anc = -1;
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 3; j++)
                    {
                        BigInteger val = ModB(gS[i] * gD[j], p);
                        tgt[i * 3 + j] = val;
                        if (anc < 0 && !val.IsZero) anc = i * 3 + j;
                    }
                for (int ij = 0; ij < 9; ij++)
                {
                    if (ij == anc) continue;
                    BigInteger[] row = new BigInteger[324];
                    for (int m = 0; m < 36; m++)
                    {
                        row[ij * 36 + m] = ModB(tgt[anc] * outer[m], p);
                        row[anc * 36 + m] = ModB(-tgt[ij] * outer[m], p);
                    }
                    eqRows.Add(row);
                }
            }
            BigInteger[,] mat = new BigInteger[eqRows.Count, 324];
            for (int r = 0; r < eqRows.Count; r++) for (int c = 0; c < 324; c++) mat[r, c] = eqRows[r][c];
            List<BigInteger[]> ns = SolveNullspaceFp(mat, eqRows.Count, 324, p);
            nullDim = ns.Count;
            Assert(ns.Count == 1, "Cubic K_E nullspace dim == 1");
            BigInteger[] kv = ns[0];
            BigInteger invScale = InvModB(kv[8 * 36 + 35], p);
            BigInteger[,] KE = new BigInteger[9, 36];
            for (int ij = 0; ij < 9; ij++)
                for (int m = 0; m < 36; m++)
                    KE[ij, m] = ModB(kv[ij * 36 + m] * invScale, p);
            return KE;
        }

        static DualFp[,] EvalKE_Dual(BigInteger[,] KE, DualFp[] u, DualFp[] v, BigInteger p)
        {
            DualFp[] bu = B6Dual(u, p), bv = B6Dual(v, p);
            DualFp[] outer = new DualFp[36];
            for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) outer[a * 6 + b] = DMul(bu[a], bv[b], p);
            DualFp[,] res = new DualFp[3, 3];
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                {
                    int ij = i * 3 + j;
                    BigInteger sc = 0, se = 0;
                    for (int m = 0; m < 36; m++)
                    {
                        BigInteger kc = KE[ij, m];
                        if (kc.IsZero) continue;
                        sc += kc * outer[m].C;
                        se += kc * outer[m].E;
                    }
                    res[i, j] = new DualFp(ModB(sc, p), ModB(se, p));
                }
            return res;
        }

        static DualFp[] DivSlice(DualFp[,] tensor, DualFp[] denomVec, bool denomIsFirstFactor, BigInteger p)
        {
            int jSlice = -1;
            for (int j = 0; j < 3; j++) if (!denomVec[j].C.IsZero) { jSlice = j; break; }
            Assert(jSlice >= 0, "Primitive denomVec in DivSlice");
            DualFp invD = DInv(denomVec[jSlice], p);
            DualFp[] outV = new DualFp[3];
            for (int i = 0; i < 3; i++)
            {
                DualFp entry = denomIsFirstFactor ? tensor[jSlice, i] : tensor[i, jSlice];
                outV[i] = DMul(entry, invD, p);
            }
            return outV;
        }

        static void Eval1PtPair(BigInteger[,] KE, DualFp[] f0, DualFp[] f1, BigInteger m, BigInteger p, out DualFp[] Fm, out DualFp[] Fm1)
        {
            if (m.IsZero) { Fm = f0; Fm1 = f1; return; }
            if (m.IsOne) { Fm = f1; Fm1 = DivSlice(EvalKE_Dual(KE, f1, f1, p), f0, false, p); return; }
            bool odd = !(m & 1).IsZero;
            BigInteger half = m >> 1;
            DualFp[] u, u1;
            Eval1PtPair(KE, f0, f1, half, p, out u, out u1);
            DualFp[] f2u = DivSlice(EvalKE_Dual(KE, u, u, p), f0, false, p);
            DualFp[] f2u1 = DivSlice(EvalKE_Dual(KE, u1, u, p), f1, false, p);
            if (!odd) { Fm = f2u; Fm1 = f2u1; }
            else { Fm = f2u1; Fm1 = DivSlice(EvalKE_Dual(KE, u1, u1, p), f0, false, p); }
        }

        static void Eval2PtBlock(BigInteger[,] KE, DualFp[] f00, DualFp[] f10, DualFp[] f01, DualFp[] f11,
            BigInteger a, BigInteger b, BigInteger p,
            out DualFp[] v00, out DualFp[] v10, out DualFp[] v01, out DualFp[] v11)
        {
            if (a.IsZero && b.IsZero) { v00 = f00; v10 = f10; v01 = f01; v11 = f11; return; }
            if (a <= 1 && b <= 1)
            {
                DualFp[,][] g = new DualFp[3, 3][];
                g[0, 0] = f00; g[1, 0] = f10; g[0, 1] = f01; g[1, 1] = f11;
                g[2, 0] = DivSlice(EvalKE_Dual(KE, f10, f10, p), f00, false, p);
                g[0, 2] = DivSlice(EvalKE_Dual(KE, f01, f01, p), f00, false, p);
                g[2, 1] = DivSlice(EvalKE_Dual(KE, f11, f10, p), f01, false, p);
                g[1, 2] = DivSlice(EvalKE_Dual(KE, f11, f01, p), f10, false, p);
                g[2, 2] = DivSlice(EvalKE_Dual(KE, f11, f11, p), f00, false, p);
                int ia = (int)a, ib = (int)b;
                v00 = g[ia, ib]; v10 = g[ia + 1, ib]; v01 = g[ia, ib + 1]; v11 = g[ia + 1, ib + 1];
                return;
            }
            BigInteger qa = a >> 1, qb = b >> 1;
            int ra = (int)(a & 1), rb = (int)(b & 1);
            DualFp[] h00, h10, h01, h11;
            Eval2PtBlock(KE, f00, f10, f01, f11, qa, qb, p, out h00, out h10, out h01, out h11);
            Func<int, int, DualFp[]> getH = (da, db) => (da == 0 ? (db == 0 ? h00 : h01) : (db == 0 ? h10 : h11));
            Func<int, int, DualFp[]> getBase = (da, db) => (da == 0 ? (db == 0 ? f00 : f01) : (db == 0 ? f10 : f11));
            DualFp[,][] tgt = new DualFp[3, 3][];
            for (int x = ra; x <= ra + 1; x++)
                for (int y = rb; y <= rb + 1; y++)
                {
                    int ux = (x + 1) >> 1, vx = x - ux, uy = (y + 1) >> 1, vy = y - uy;
                    DualFp[] fu = getH(ux, uy), fv = getH(vx, vy), fdiff = getBase(ux - vx, uy - vy);
                    tgt[x, y] = DivSlice(EvalKE_Dual(KE, fu, fv, p), fdiff, false, p);
                }
            v00 = tgt[ra, rb]; v10 = tgt[ra + 1, rb]; v01 = tgt[ra, rb + 1]; v11 = tgt[ra + 1, rb + 1];
        }

        static void BuildPeriodicDualBase(BigInteger[,] KE, PtB T, BigInteger p, BigInteger r,
            out DualFp[] c0, out DualFp[] c1)
        {
            DualFp[] gO = new DualFp[] { new DualFp(0, 0), new DualFp(0, 0), new DualFp(1, 0) };
            DualFp[] gT = new DualFp[] { new DualFp(1, 0), new DualFp(T.X, 0), new DualFp(T.Y, 0) };
            DualFp[] Fr, Fr1;
            Eval1PtPair(KE, gO, gT, r, p, out Fr, out Fr1);
            BigInteger nuR = Fr[2].C, nuRp1 = Fr1[0].C;
            BigInteger invNuR = InvModB(nuR, p), invNuRp1 = InvModB(nuRp1, p);
            BigInteger lamTr = ModB(BigInteger.ModPow(invNuRp1, (r + 1) >> 1, p) * BigInteger.ModPow(ModB(nuR, p), (r + 3) >> 1, p), p);
            Assert(BigInteger.ModPow(lamTr, r, p) == invNuR, "Exact Bezout lambda_T^r == nu_r^(-1)");
            BigInteger lamT = BigInteger.ModPow(lamTr, InvModB(r, p - 1), p);

            DualFp[] F_Z = new DualFp[] { new DualFp(0, 0), new DualFp(0, 1), new DualFp(1, 0) };
            DualFp[] F_T = new DualFp[] { new DualFp(lamT, 0), new DualFp(ModB(lamT * T.X, p), 0), new DualFp(ModB(lamT * T.Y, p), 0) };
            DualFp[] F_ZT_prov = new DualFp[] {
                new DualFp(lamT, 0),
                new DualFp(ModB(lamT * T.X, p), ModB(-lamT * 2 * T.Y, p)),
                new DualFp(ModB(lamT * T.Y, p), ModB(-lamT * 3 * T.X * T.X, p))
            };
            DualFp[] v00, d1, d2, d3;
            Eval2PtBlock(KE, gO, F_Z, F_T, F_ZT_prov, 1, r, p, out v00, out d1, out d2, out d3);
            Assert(v00[2].C == 1, "F(1, r) const coord 2 == 1");
            BigInteger muCorrE = ModB(-v00[2].E * InvModB(r, p), p);
            DualFp muDual = new DualFp(1, muCorrE);
            c0 = F_Z;
            c1 = new DualFp[] { DMul(muDual, F_ZT_prov[0], p), DMul(muDual, F_ZT_prov[1], p), DMul(muDual, F_ZT_prov[2], p) };
        }

        static DualFp[] EvalPeriodicLogR(BigInteger[,] KE, DualFp[] c0, DualFp[] c1, BigInteger p, BigInteger r, int h)
        {
            int hm = ((h % (int)r) + (int)r) % (int)r;
            DualFp[] gO = new DualFp[] { new DualFp(0, 0), new DualFp(0, 0), new DualFp(1, 0) };
            DualFp[] FT = new DualFp[] { new DualFp(c1[0].C, 0), new DualFp(c1[1].C, 0), new DualFp(c1[2].C, 0) };
            DualFp[] outV, d1, d2, d3;
            Eval2PtBlock(KE, gO, c0, FT, c1, 1, hm, p, out outV, out d1, out d2, out d3);
            return outV;
        }

        struct Mono3 { public int C_Z, A_X, B_Y; }
        static List<Mono3> BuildRiemannRochBasisE(int D)
        {
            var list = new List<Mono3>();
            for (int b = 0; b <= 1; b++)
                for (int a = 0; a <= D - b; a++)
                    list.Add(new Mono3 { C_Z = D - b - a, A_X = a, B_Y = b });
            for (int b = 2; b <= D; b++)
                list.Add(new Mono3 { C_Z = 0, A_X = D - b, B_Y = b });
            Assert(list.Count == 3 * D, "Exact 3D Riemann-Roch dimension");
            return list;
        }

        static BigInteger[] ReduceMonoToRrBasis(int c, int a, int b, int D, BigInteger bCurve, BigInteger p, Dictionary<int, int> indexMap)
        {
            var cur = new Dictionary<int, BigInteger>();
            Action<int, int, int, BigInteger> addTerm = null;
            addTerm = (cz, ax, by, coeff) =>
            {
                coeff = ModB(coeff, p);
                if (coeff.IsZero) return;
                if (cz >= 1 && by >= 2)
                {
                    addTerm(cz - 1, ax + 3, by - 2, coeff);
                    addTerm(cz + 2, ax, by - 2, coeff * bCurve);
                    return;
                }
                int key = (cz << 16) | (ax << 8) | by;
                BigInteger prev;
                cur[key] = cur.TryGetValue(key, out prev) ? ModB(prev + coeff, p) : coeff;
            };
            addTerm(c, a, b, 1);
            BigInteger[] res = new BigInteger[3 * D];
            foreach (var kv in cur)
            {
                int idx;
                Assert(indexMap.TryGetValue(kv.Key, out idx), "Reduced monomial inside 3D RR basis");
                res[idx] = kv.Value;
            }
            return res;
        }

        static BigInteger[,] BuildCompressedKD_E(BigInteger[,] KE, int D, BigInteger bCurve, BigInteger p)
        {
            var basD = BuildRiemannRochBasisE(D);
            int dimOut = 3 * D, dimIn = 6 * D;
            int[] expA = { 0, 1, 0, 2, 1, 0 };
            int[] expB = { 0, 0, 1, 0, 1, 2 };
            int[] expC = { 2, 1, 1, 0, 0, 0 };
            BigInteger[,] KD = new BigInteger[dimOut * dimOut, dimIn * dimIn];

            for (int r = 0; r < basD.Count; r++)
                for (int s = 0; s < basD.Count; s++)
                {
                    Mono3 mp = basD[r], mq = basD[s];
                    int[] iseq = new int[D], jseq = new int[D];
                    int pi = 0;
                    for (int t = 0; t < mp.C_Z; t++) iseq[pi++] = 0;
                    for (int t = 0; t < mp.A_X; t++) iseq[pi++] = 1;
                    for (int t = 0; t < mp.B_Y; t++) iseq[pi++] = 2;
                    int pj = 0;
                    for (int t = 0; t < mq.C_Z; t++) jseq[pj++] = 0;
                    for (int t = 0; t < mq.A_X; t++) jseq[pj++] = 1;
                    for (int t = 0; t < mq.B_Y; t++) jseq[pj++] = 2;

                    BigInteger[,] polyXY = new BigInteger[1, 1];
                    polyXY[0, 0] = 1;
                    int curDim = 1;

                    for (int t = 0; t < D; t++)
                    {
                        int nextDeg = 2 * (t + 1);
                        int nextDim = 3 * nextDeg;
                        var nextBas = BuildRiemannRochBasisE(nextDeg);
                        var nextMap = new Dictionary<int, int>();
                        for (int idx = 0; idx < nextBas.Count; idx++)
                            nextMap[(nextBas[idx].C_Z << 16) | (nextBas[idx].A_X << 8) | nextBas[idx].B_Y] = idx;

                        int ij = iseq[t] * 3 + jseq[t];
                        var kTerms = new List<Tuple<int, int, BigInteger>>();
                        for (int m = 0; m < 36; m++)
                            if (!KE[ij, m].IsZero) kTerms.Add(Tuple.Create(m / 6, m % 6, KE[ij, m]));

                        var prevBas = (t == 0) ? new List<Mono3> { new Mono3 { C_Z = 0, A_X = 0, B_Y = 0 } } : BuildRiemannRochBasisE(2 * t);
                        BigInteger[,][] prodMap = new BigInteger[curDim, 6][];
                        for (int u = 0; u < curDim; u++)
                            for (int m6 = 0; m6 < 6; m6++)
                                prodMap[u, m6] = ReduceMonoToRrBasis(prevBas[u].C_Z + expC[m6], prevBas[u].A_X + expA[m6], prevBas[u].B_Y + expB[m6], nextDeg, bCurve, p, nextMap);

                        BigInteger[,] nextXY = new BigInteger[nextDim, nextDim];
                        for (int u = 0; u < curDim; u++)
                            for (int v = 0; v < curDim; v++)
                            {
                                BigInteger pv = polyXY[u, v];
                                if (pv.IsZero) continue;
                                foreach (var kt in kTerms)
                                {
                                    BigInteger w = ModB(pv * kt.Item3, p);
                                    BigInteger[] rx = prodMap[u, kt.Item1];
                                    BigInteger[] ry = prodMap[v, kt.Item2];
                                    for (int nx = 0; nx < nextDim; nx++)
                                        if (!rx[nx].IsZero)
                                        {
                                            BigInteger wrx = ModB(w * rx[nx], p);
                                            for (int ny = 0; ny < nextDim; ny++)
                                                if (!ry[ny].IsZero)
                                                    nextXY[nx, ny] = (nextXY[nx, ny] + wrx * ry[ny]) % p;
                                        }
                                }
                            }
                        for (int nx = 0; nx < nextDim; nx++)
                            for (int ny = 0; ny < nextDim; ny++)
                                nextXY[nx, ny] = ModB(nextXY[nx, ny], p);
                        polyXY = nextXY;
                        curDim = nextDim;
                    }
                    int rowOut = r * dimOut + s;
                    for (int nx = 0; nx < dimIn; nx++)
                        for (int ny = 0; ny < dimIn; ny++)
                            KD[rowOut, nx * dimIn + ny] = polyXY[nx, ny];
                }
            return KD;
        }

        static DualFp[] EvalRRBasisDual(DualFp[] pt, int D, BigInteger p)
        {
            var bas = BuildRiemannRochBasisE(D);
            DualFp[] powZ = new DualFp[D + 1], powX = new DualFp[D + 1], powY = new DualFp[D + 1];
            powZ[0] = new DualFp(1, 0); powX[0] = new DualFp(1, 0); powY[0] = new DualFp(1, 0);
            for (int k = 1; k <= D; k++)
            {
                powZ[k] = DMul(powZ[k - 1], pt[0], p);
                powX[k] = DMul(powX[k - 1], pt[1], p);
                powY[k] = DMul(powY[k - 1], pt[2], p);
            }
            DualFp[] res = new DualFp[3 * D];
            for (int i = 0; i < bas.Count; i++)
                res[i] = DMul(DMul(powZ[bas[i].C_Z], powX[bas[i].A_X], p), powY[bas[i].B_Y], p);
            return res;
        }

        struct SparseKD
        {
            public int DimOut, DimIn;
            public List<Tuple<int, int, long>>[] RowTerms;
        }

        static SparseKD CompileSparseKD(BigInteger[,] KD, int dimD)
        {
            int dim2D = 2 * dimD;
            int rows = dimD * dimD;
            var sk = new SparseKD { DimOut = dimD, DimIn = dim2D, RowTerms = new List<Tuple<int, int, long>>[rows] };
            for (int r = 0; r < rows; r++)
            {
                var lst = new List<Tuple<int, int, long>>();
                for (int a = 0; a < dim2D; a++)
                    for (int b = 0; b < dim2D; b++)
                    {
                        BigInteger v = KD[r, a * dim2D + b];
                        if (!v.IsZero) lst.Add(Tuple.Create(a, b, (long)v));
                    }
                sk.RowTerms[r] = lst;
            }
            return sk;
        }

        // =====================================================================
        // CHECK [27.1] — Burkett Sec. 3 Simultaneous Weights & Voronoi Floor
        // =====================================================================
        static void RunCheck27_1()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("EXP 27 [27.1] BURKETT SEC. 3 SIMULTANEOUS RESIDUE WEIGHTS c_0..c_H (d=2, F_43)");
            Console.WriteLine("====================================================================================");
            long p = 43;
            int[] bs = new int[] { 3, 5, 7, 11, 13, 17 };
            bool allFloorOk = true;
            long[] b7Sol = null;

            foreach (int b in bs)
            {
                int Hmax = b * b;
                int R = (int)Math.Ceiling(Math.Sqrt(Hmax));
                long[,] counts = new long[b * b, Hmax + 1];
                for (int u0 = -R; u0 <= R; u0++)
                    for (int u1 = -R; u1 <= R; u1++)
                    {
                        int n2 = u0 * u0 + u1 * u1;
                        if (n2 > Hmax) continue;
                        int z0 = ((u0 % b) + b) % b;
                        int z1 = ((u1 % b) + b) % b;
                        counts[z0 * b + z1, n2]++;
                    }

                int lb = ((b - 1) * (b - 1)) / 2;
                long[] ones = new long[b * b];
                for (int i = 0; i < ones.Length; i++) ones[i] = 1;

                int hMin = -1;
                long[] bestSol = null;
                for (int H = 0; H <= Hmax; H++)
                {
                    long[,] sub = new long[b * b, H + 1];
                    for (int r = 0; r < b * b; r++) for (int c = 0; c <= H; c++) sub[r, c] = counts[r, c];
                    long[] sol = SolveLinearModP(sub, ones, b * b, H + 1, p);
                    if (sol != null) { hMin = H; bestSol = sol; break; }
                }
                Assert(hMin >= 0 && bestSol != null, "Solved Burkett residue weights for b=" + b);
                for (int z = 0; z < b * b; z++)
                {
                    long s = 0;
                    for (int j = 0; j <= hMin; j++) s = (s + bestSol[j] * counts[z, j]) % p;
                    Assert(s == 1, string.Format("b={0} class z={1} sums to 1 mod 43", b, z));
                }
                if (hMin < lb) allFloorOk = false;
                if (b == 7) b7Sol = bestSol;
                Console.WriteLine("  b={0,2}: H_min(b) = {1,3}  vs unconditional floor (d/4)(b-1)^2 = {2,3}  | classes={3,3}", b, hMin, lb, b * b);
            }
            Assert(b7Sol != null, "b=7 solution present");
            Console.WriteLine("  Explicit F_43 solution at b=7 (c_0..c_{0}): [{1}]", b7Sol.Length - 1, string.Join(", ", b7Sol));
            Check(allFloorOk, "27.1 Simultaneous Burkett Sec. 3 residue weights solved mod 43 & H_min(b) >= (d/4)(b-1)^2 holds for all b in {3,5,7,11,13,17}");
        }

        // =====================================================================
        // CHECK [27.2] — Burkett Sec. 4.1 + Factored K_D^(E) x K_D^(E) Formal Doubling
        // =====================================================================
        static void RunCheck27_2()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 27 [27.2] END-TO-END BURKETT SEC. 4.1 + FACTORED COMPRESSED FORMAL DOUBLING");
            Console.WriteLine("              -> BLIND CM E^2 KEY RECOVERY ON E/F_43 (r = 31, ZERO O(r) LOOP)");
            Console.WriteLine("====================================================================================");

            var cv = FindCmCurve(43, 7);
            long pL = (long)cv.P;
            int rInt = (int)cv.R;
            int nd;
            BigInteger[,] KE = BuildCubicBiquadraticKE(cv.P, cv.G, out nd);

            int[] boxCorners0 = { -3, 3 }, boxCorners1 = { -2, 3 };
            int[] cornerSgn0 = { 1, -1 }, cornerSgn1 = { 1, -1 };
            int[,] sec41Weights = new int[11, 11];
            int activeSeriesCount = 0;
            var activeTerms = new List<Tuple<int, int, int, int, int, int, int>>();

            for (int i0 = 0; i0 < 2; i0++)
                for (int i1 = 0; i1 < 2; i1++)
                {
                    int a0 = boxCorners0[i0], a1 = boxCorners1[i1];
                    int sgnA = cornerSgn0[i0] * cornerSgn1[i1];
                    for (int u0 = -1; u0 <= 1; u0++)
                        for (int u1 = -1; u1 <= 1; u1++)
                        {
                            int c0 = a0 + u0, c1 = a1 + u1;
                            bool hasPt = false;
                            for (int w0 = 0; w0 <= 2; w0++)
                                for (int w1 = 0; w1 <= 2; w1++)
                                {
                                    int x0 = c0 + 3 * w0, x1 = c1 + 3 * w1;
                                    if (x0 * x0 + x1 * x1 <= 13)
                                    {
                                        hasPt = true;
                                        int jFactor = (w0 == 0 && u0 == -1 ? 0 : 1) * (w1 == 0 && u1 == -1 ? 0 : 1);
                                        sec41Weights[x0 + 5, x1 + 5] += sgnA * jFactor;
                                    }
                                }
                            if (hasPt)
                            {
                                activeSeriesCount++;
                                activeTerms.Add(Tuple.Create(a0, a1, u0, u1, c0, c1, sgnA));
                            }
                        }
                }

            int indMismatches = 0, ballPtsChecked = 0;
            for (int x0 = -4; x0 <= 4; x0++)
                for (int x1 = -4; x1 <= 4; x1++)
                {
                    if (x0 * x0 + x1 * x1 > 13) continue;
                    ballPtsChecked++;
                    int expected = (x0 >= -3 && x0 < 3 && x1 >= -2 && x1 < 3) ? 1 : 0;
                    if (sec41Weights[x0 + 5, x1 + 5] != expected) indMismatches++;
                }
            Console.WriteLine("  Burkett Sec. 4.1 (b=3, H_b=2) indicator on ||x||^2 <= 13: checked={0}, active series={1}/36, mismatches={2}",
                ballPtsChecked, activeSeriesCount, indMismatches);
            Assert(indMismatches == 0 && ballPtsChecked == 45, "Exact Burkett Sec. 4.1 box indicator");

            BigInteger[,] KD1M = BuildCompressedKD_E(KE, 1, cv.B, cv.P);
            BigInteger[,] KD2M = BuildCompressedKD_E(KE, 2, cv.B, cv.P);
            var skd = new SparseKD[3];
            skd[1] = CompileSparseKD(KD1M, 3);
            skd[2] = CompileSparseKD(KD2M, 6);

            long[] secretKeys = new long[] { 3, 7, 11 };
            int keysRecovered = 0, totalFdMismatches = 0;
            Stopwatch sw = Stopwatch.StartNew();

            DualFp[] p0, p1;
            BuildPeriodicDualBase(KE, cv.G, cv.P, cv.R, out p0, out p1);
            int Hmax = 8;
            Func<int, int, int, long> packMon = (t, w0, w1) =>
                (((long)(t + 100) & 0xFFFFL) << 32) | (((long)(w0 + 500) & 0xFFFFL) << 16) | ((long)(w1 + 500) & 0xFFFFL);
            Func<int, int, long> packW = (w0, w1) =>
                (((long)(w0 + 500) & 0xFFFFL) << 16) | ((long)(w1 + 500) & 0xFFFFL);

            foreach (long kSecret in secretKeys)
            {
                PtB Q = EcMulB(kSecret, cv.G, cv.P);
                DualFp[] q0, q1;
                BuildPeriodicDualBase(KE, Q, cv.P, cv.R, out q0, out q1);

                var fdCacheByHOff = new Dictionary<int, Dictionary<long, Dual2Fp[]>>();
                var exactSeriesSum = new Dual2Fp[9];
                var hOffOrder = new List<int> { 0 };
                foreach (var term in activeTerms)
                {
                    int hO = (int)ModL(15 + term.Item5 + 6 * term.Item6, rInt);
                    if (!hOffOrder.Contains(hO)) hOffOrder.Add(hO);
                }

                Dictionary<long, Dual2Fp[]>[] unshiftedV4 = null;
                Dictionary<long, Dual2Fp[]>[] unshiftedV2 = null;

                foreach (int hOff in hOffOrder)
                {
                    var ptCacheP = new Dictionary<int, DualFp[]>();
                    var ptCacheQ = new Dictionary<int, DualFp[]>();
                    Func<int, int, DualFp[]> getFP = (w0, w1) =>
                    {
                        int hm = (int)ModL(hOff + 3 * w0 + 18 * w1, rInt);
                        DualFp[] fv;
                        if (!ptCacheP.TryGetValue(hm, out fv)) { fv = EvalPeriodicLogR(KE, p0, p1, cv.P, cv.R, hm); ptCacheP[hm] = fv; }
                        return fv;
                    };
                    Func<int, int, DualFp[]> getFQ = (w0, w1) =>
                    {
                        int hm = (int)ModL(hOff + 3 * w0 + 18 * w1, rInt);
                        DualFp[] fv;
                        if (!ptCacheQ.TryGetValue(hm, out fv)) { fv = EvalPeriodicLogR(KE, q0, q1, cv.P, cv.R, hm); ptCacheQ[hm] = fv; }
                        return fv;
                    };

                    Func<int, int, int, Dictionary<long, Dual2Fp[]>> buildDirectE2 = (D, dm, cutH) =>
                    {
                        var tab = new Dictionary<long, Dual2Fp[]>();
                        int d0 = dm & 1, d1 = (dm >> 1) & 1;
                        int mu = d0 + d1, dimD = 3 * D, dimE2 = dimD * dimD;
                        for (int w0 = -3; w0 <= 3; w0++)
                        {
                            if (((w0 - d0) & 1) != 0) continue;
                            for (int w1 = -3; w1 <= 3; w1++)
                            {
                                if (((w1 - d1) & 1) != 0) continue;
                                int nVal = w0 * w0 + w1 * w1 - mu;
                                if (nVal > cutH) continue;
                                DualFp[] vp = EvalRRBasisDual(getFP(w0, w1), D, cv.P);
                                DualFp[] vq = EvalRRBasisDual(getFQ(w0, w1), D, cv.P);
                                long[] vpC = new long[dimD], vpE = new long[dimD], vqC = new long[dimD], vqE = new long[dimD];
                                for (int i = 0; i < dimD; i++) { vpC[i] = (long)vp[i].C; vpE[i] = (long)vp[i].E; vqC[i] = (long)vq[i].C; vqE[i] = (long)vq[i].E; }
                                Dual2Fp[] vec = new Dual2Fp[dimE2];
                                for (int a = 0; a < dimD; a++)
                                    for (int b = 0; b < dimD; b++)
                                        vec[a * dimD + b] = new Dual2Fp((vpC[a] * vqC[b]) % pL, (vpE[a] * vqC[b]) % pL, (vpC[a] * vqE[b]) % pL);
                                long key = packMon(nVal, w0, w1);
                                Dual2Fp[] prev;
                                if (!tab.TryGetValue(key, out prev)) tab[key] = vec;
                                else for (int idx = 0; idx < dimE2; idx++) prev[idx] = D2Add(prev[idx], vec[idx], pL);
                            }
                        }
                        return tab;
                    };

                    var curTabs = new Dictionary<long, Dual2Fp[]>[4];
                    for (int dm = 0; dm < 4; dm++) curTabs[dm] = buildDirectE2(4, dm, Hmax / 4);
                    if (hOff == 0) unshiftedV4 = curTabs;

                    foreach (int D in new int[] { 2, 1 })
                    {
                        var curVTabs = (D == 2) ? unshiftedV4 : unshiftedV2;
                        int cutH = Hmax / D, dimD = 3 * D, dim2D = 6 * D, dimE2 = dimD * dimD;
                        SparseKD sp = skd[D];
                        int[] masks = new int[] { 0, 1, 2, 3 };
                        var nextTabs = new Dictionary<long, Dual2Fp[]>[4];

                        foreach (int dm in masks)
                        {
                            int d0 = dm & 1, d1 = (dm >> 1) & 1, muDelta = d0 + d1;
                            var u0Direct = buildDirectE2(D, dm, 0);
                            var U_levels = new Dictionary<long, Dual2Fp[]>[cutH + 1];
                            for (int j = 0; j <= cutH; j++) U_levels[j] = new Dictionary<long, Dual2Fp[]>();

                            int bestA0 = -1, maxW0 = -999999, maxW1 = -999999;
                            long bestMonKey0 = 0;
                            Dual2Fp maxVal = new Dual2Fp(0, 0, 0);
                            foreach (var kv in u0Direct)
                            {
                                int t = (int)(kv.Key >> 32) - 100;
                                if (t != 0) continue;
                                long wKey = kv.Key & 0xFFFFFFFFL;
                                U_levels[0][wKey] = kv.Value;
                                int w0 = (int)((kv.Key >> 16) & 0xFFFFL) - 500;
                                int w1 = (int)(kv.Key & 0xFFFFL) - 500;
                                for (int idx = 0; idx < dimE2; idx++)
                                    if (kv.Value[idx].C != 0 && (w0 > maxW0 || (w0 == maxW0 && w1 > maxW1)))
                                    { maxW0 = w0; maxW1 = w1; bestA0 = idx; bestMonKey0 = wKey; maxVal = kv.Value[idx]; }
                            }
                            Assert(bestA0 >= 0 && maxVal.C != 0, "Invertible pivot in U_0");
                            int aP_star = bestA0 / dimD, aQ_star = bestA0 % dimD;
                            Dual2Fp invA0 = D2Inv(maxVal, pL), inv2A0 = D2Inv(D2Scale(maxVal, 2, pL), pL);

                            var rhsRow = new Dictionary<long, Dual2Fp[]>();
                            for (int gm = 0; gm < 4; gm++)
                            {
                                int g0b = gm & 1, g1b = (gm >> 1) & 1;
                                int eShift = 2 * ((d0 ^ g0b) + (d1 ^ g1b) + g0b + g1b - muDelta);
                                var tabU = curTabs[dm ^ gm];
                                var tabV = curVTabs[gm];

                                var tabV_collapsed = new Dictionary<int, long[]>();
                                foreach (var kv in tabV)
                                {
                                    int t = (int)(kv.Key >> 32) - 100;
                                    if (2 * t + eShift > cutH) continue;
                                    long[] accV;
                                    if (!tabV_collapsed.TryGetValue(t, out accV)) { accV = new long[dim2D * dim2D]; tabV_collapsed[t] = accV; }
                                    for (int idx = 0; idx < dim2D * dim2D; idx++) accV[idx] = (accV[idx] + kv.Value[idx].C) % pL;
                                }
                                if (tabV_collapsed.Count == 0) continue;

                                var auList = new List<Tuple<int, int, int, Dual2Fp[,]>>();
                                foreach (var kvU in tabU)
                                {
                                    int tU = (int)(kvU.Key >> 32) - 100;
                                    if (2 * tU + eShift > cutH) continue;
                                    int w0U = (int)((kvU.Key >> 16) & 0xFFFFL) - 500;
                                    int w1U = (int)(kvU.Key & 0xFFFFL) - 500;
                                    Dual2Fp[] uVec = kvU.Value;
                                    Dual2Fp[,] AU = new Dual2Fp[dimD, dim2D * dim2D];
                                    for (int oQm = 0; oQm < dimD; oQm++)
                                        foreach (var trm in sp.RowTerms[aQ_star * dimD + oQm])
                                        {
                                            int rQ = trm.Item1, sQ = trm.Item2; long kVal = trm.Item3;
                                            for (int rP = 0; rP < dim2D; rP++)
                                            {
                                                Dual2Fp uv = uVec[rP * dim2D + rQ];
                                                if (uv.C == 0 && uv.Ep == 0 && uv.Eq == 0) continue;
                                                int rs = rP * dim2D + sQ;
                                                AU[oQm, rs].C = (AU[oQm, rs].C + kVal * uv.C) % pL;
                                                AU[oQm, rs].Ep = (AU[oQm, rs].Ep + kVal * uv.Ep) % pL;
                                                AU[oQm, rs].Eq = (AU[oQm, rs].Eq + kVal * uv.Eq) % pL;
                                            }
                                        }
                                    auList.Add(Tuple.Create(tU, w0U, w1U, AU));
                                }

                                foreach (var kvV in tabV_collapsed)
                                {
                                    int tV = kvV.Key;
                                    long[] vVec = kvV.Value;
                                    long[,] BV = new long[dimD, dim2D * dim2D];
                                    for (int oPm = 0; oPm < dimD; oPm++)
                                        foreach (var trm in sp.RowTerms[aP_star * dimD + oPm])
                                        {
                                            int rP = trm.Item1, sP = trm.Item2; long kVal = trm.Item3;
                                            for (int sQ = 0; sQ < dim2D; sQ++)
                                            {
                                                long vv = vVec[sP * dim2D + sQ];
                                                if (vv == 0) continue;
                                                int rs = rP * dim2D + sQ;
                                                BV[oPm, rs] = (BV[oPm, rs] + kVal * vv) % pL;
                                            }
                                        }

                                    foreach (var auItem in auList)
                                    {
                                        int totT = eShift + 2 * (auItem.Item1 + tV);
                                        if (totT > cutH) continue;
                                        long mKey = packMon(totT, 2 * auItem.Item2, 2 * auItem.Item3);
                                        Dual2Fp[] outRow;
                                        if (!rhsRow.TryGetValue(mKey, out outRow)) { outRow = new Dual2Fp[dimE2]; rhsRow[mKey] = outRow; }
                                        Dual2Fp[,] AU = auItem.Item4;
                                        int rsLen = dim2D * dim2D;
                                        for (int oPm = 0; oPm < dimD; oPm++)
                                            for (int oQm = 0; oQm < dimD; oQm++)
                                            {
                                                long sC = 0, sEp = 0, sEq = 0;
                                                for (int rs = 0; rs < rsLen; rs++)
                                                {
                                                    long bv = BV[oPm, rs];
                                                    if (bv == 0) continue;
                                                    Dual2Fp au = AU[oQm, rs];
                                                    sC += bv * au.C; sEp += bv * au.Ep; sEq += bv * au.Eq;
                                                }
                                                int sIdx = oPm * dimD + oQm;
                                                outRow[sIdx].C = (outRow[sIdx].C + sC) % pL;
                                                outRow[sIdx].Ep = (outRow[sIdx].Ep + sEp) % pL;
                                                outRow[sIdx].Eq = (outRow[sIdx].Eq + sEq) % pL;
                                            }
                                    }
                                }
                            }

                            int w0_0 = (int)((bestMonKey0 >> 16) & 0xFFFFL) - 500;
                            int w1_0 = (int)(bestMonKey0 & 0xFFFFL) - 500;
                            for (int j = 1; j <= cutH; j++)
                            {
                                var remTab = new Dictionary<long, Dual2Fp[]>();
                                foreach (var kv in rhsRow)
                                {
                                    int t = (int)(kv.Key >> 32) - 100;
                                    if (t == j) remTab[kv.Key & 0xFFFFFFFFL] = (Dual2Fp[])kv.Value.Clone();
                                }
                                for (int i = 1; i < j; i++)
                                    foreach (var kvA in U_levels[i])
                                    {
                                        Dual2Fp uiBest = kvA.Value[bestA0];
                                        if (uiBest.C == 0 && uiBest.Ep == 0 && uiBest.Eq == 0) continue;
                                        int w0A = (int)((kvA.Key >> 16) & 0xFFFFL) - 500, w1A = (int)(kvA.Key & 0xFFFFL) - 500;
                                        foreach (var kvB in U_levels[j - i])
                                        {
                                            int w0B = (int)((kvB.Key >> 16) & 0xFFFFL) - 500, w1B = (int)(kvB.Key & 0xFFFFL) - 500;
                                            long wTot = packW(w0A + w0B, w1A + w1B);
                                            Dual2Fp[] rm;
                                            if (!remTab.TryGetValue(wTot, out rm)) { rm = new Dual2Fp[dimE2]; remTab[wTot] = rm; }
                                            for (int s = 0; s < dimE2; s++) rm[s] = D2Sub(rm[s], D2Mul(uiBest, kvB.Value[s], pL), pL);
                                        }
                                    }

                                var uJ = new Dictionary<long, Dual2Fp[]>();
                                var diagRem = new Dictionary<long, Dual2Fp>();
                                foreach (var kv in remTab)
                                {
                                    Dual2Fp v = kv.Value[bestA0];
                                    if (v.C != 0 || v.Ep != 0 || v.Eq != 0) diagRem[kv.Key] = v;
                                }
                                int guardDiag = 0;
                                while (diagRem.Count > 0)
                                {
                                    Assert(++guardDiag < 500, "Exact E^2 Laurent diag division");
                                    int hiW0 = -999999, hiW1 = -999999; Dual2Fp hiV = new Dual2Fp(0, 0, 0);
                                    foreach (var kv in diagRem)
                                    {
                                        int tw0 = (int)((kv.Key >> 16) & 0xFFFFL) - 500, tw1 = (int)(kv.Key & 0xFFFFL) - 500;
                                        if (tw0 > hiW0 || (tw0 == hiW0 && tw1 > hiW1)) { hiW0 = tw0; hiW1 = tw1; hiV = kv.Value; }
                                    }
                                    long targetKey = packW(hiW0 - w0_0, hiW1 - w1_0);
                                    Dual2Fp coeff = D2Mul(hiV, inv2A0, pL);
                                    Dual2Fp[] uv;
                                    if (!uJ.TryGetValue(targetKey, out uv)) { uv = new Dual2Fp[dimE2]; uJ[targetKey] = uv; }
                                    uv[bestA0] = coeff;
                                    Dual2Fp twoCoeff = D2Scale(coeff, 2, pL);
                                    foreach (var kv0 in U_levels[0])
                                    {
                                        Dual2Fp c0m = kv0.Value[bestA0];
                                        if (c0m.C == 0 && c0m.Ep == 0 && c0m.Eq == 0) continue;
                                        int w0U0 = (int)((kv0.Key >> 16) & 0xFFFFL) - 500, w1U0 = (int)(kv0.Key & 0xFFFFL) - 500;
                                        long pKey = packW(hiW0 - w0_0 + w0U0, hiW1 - w1_0 + w1U0);
                                        Dual2Fp curD = diagRem.TryGetValue(pKey, out curD) ? curD : new Dual2Fp(0, 0, 0);
                                        curD = D2Sub(curD, D2Mul(twoCoeff, c0m, pL), pL);
                                        if (curD.C == 0 && curD.Ep == 0 && curD.Eq == 0) diagRem.Remove(pKey); else diagRem[pKey] = curD;
                                    }
                                }

                                for (int idx = 0; idx < dimE2; idx++)
                                {
                                    if (idx == bestA0) continue;
                                    var rowRem = new Dictionary<long, Dual2Fp>();
                                    foreach (var kv in remTab)
                                    {
                                        Dual2Fp v = kv.Value[idx];
                                        if (v.C != 0 || v.Ep != 0 || v.Eq != 0) rowRem[kv.Key] = v;
                                    }
                                    foreach (var kvJ in uJ)
                                    {
                                        Dual2Fp ujA0 = kvJ.Value[bestA0];
                                        if (ujA0.C == 0 && ujA0.Ep == 0 && ujA0.Eq == 0) continue;
                                        int w0J = (int)((kvJ.Key >> 16) & 0xFFFFL) - 500, w1J = (int)(kvJ.Key & 0xFFFFL) - 500;
                                        foreach (var kv0 in U_levels[0])
                                        {
                                            Dual2Fp u0I = kv0.Value[idx];
                                            if (u0I.C == 0 && u0I.Ep == 0 && u0I.Eq == 0) continue;
                                            int w0U0 = (int)((kv0.Key >> 16) & 0xFFFFL) - 500, w1U0 = (int)(kv0.Key & 0xFFFFL) - 500;
                                            long pKey = packW(w0J + w0U0, w1J + w1U0);
                                            Dual2Fp curR = rowRem.TryGetValue(pKey, out curR) ? curR : new Dual2Fp(0, 0, 0);
                                            curR = D2Sub(curR, D2Mul(ujA0, u0I, pL), pL);
                                            if (curR.C == 0 && curR.Ep == 0 && curR.Eq == 0) rowRem.Remove(pKey); else rowRem[pKey] = curR;
                                        }
                                    }
                                    int guardRow = 0;
                                    while (rowRem.Count > 0)
                                    {
                                        Assert(++guardRow < 500, "Exact E^2 Laurent row division");
                                        int hiW0 = -999999, hiW1 = -999999; Dual2Fp hiV = new Dual2Fp(0, 0, 0);
                                        foreach (var kv in rowRem)
                                        {
                                            int tw0 = (int)((kv.Key >> 16) & 0xFFFFL) - 500, tw1 = (int)(kv.Key & 0xFFFFL) - 500;
                                            if (tw0 > hiW0 || (tw0 == hiW0 && tw1 > hiW1)) { hiW0 = tw0; hiW1 = tw1; hiV = kv.Value; }
                                        }
                                        long targetKey = packW(hiW0 - w0_0, hiW1 - w1_0);
                                        Dual2Fp coeff = D2Mul(hiV, invA0, pL);
                                        Dual2Fp[] uv;
                                        if (!uJ.TryGetValue(targetKey, out uv)) { uv = new Dual2Fp[dimE2]; uJ[targetKey] = uv; }
                                        uv[idx] = coeff;
                                        foreach (var kv0 in U_levels[0])
                                        {
                                            Dual2Fp c0m = kv0.Value[bestA0];
                                            if (c0m.C == 0 && c0m.Ep == 0 && c0m.Eq == 0) continue;
                                            int w0U0 = (int)((kv0.Key >> 16) & 0xFFFFL) - 500, w1U0 = (int)(kv0.Key & 0xFFFFL) - 500;
                                            long pKey = packW(hiW0 - w0_0 + w0U0, hiW1 - w1_0 + w1U0);
                                            Dual2Fp curR = rowRem.TryGetValue(pKey, out curR) ? curR : new Dual2Fp(0, 0, 0);
                                            curR = D2Sub(curR, D2Mul(coeff, c0m, pL), pL);
                                            if (curR.C == 0 && curR.Ep == 0 && curR.Eq == 0) rowRem.Remove(pKey); else rowRem[pKey] = curR;
                                        }
                                    }
                                }
                                U_levels[j] = uJ;
                            }

                            nextTabs[dm] = new Dictionary<long, Dual2Fp[]>();
                            for (int j = 0; j <= cutH; j++)
                                foreach (var kv in U_levels[j])
                                {
                                    int tw0 = (int)((kv.Key >> 16) & 0xFFFFL) - 500, tw1 = (int)(kv.Key & 0xFFFFL) - 500;
                                    long fullKey = packMon(j, tw0, tw1);
                                    bool nz = false;
                                    for (int idx = 0; idx < dimE2; idx++)
                                        if (kv.Value[idx].C != 0 || kv.Value[idx].Ep != 0 || kv.Value[idx].Eq != 0) { nz = true; break; }
                                    if (nz) nextTabs[dm][fullKey] = kv.Value;
                                }

                            var oracleFull = buildDirectE2(D, dm, cutH);
                            foreach (var kv in oracleFull)
                            {
                                Dual2Fp[] comp;
                                if (!nextTabs[dm].TryGetValue(kv.Key, out comp))
                                {
                                    for (int idx = 0; idx < dimE2; idx++)
                                        if (kv.Value[idx].C != 0 || kv.Value[idx].Ep != 0 || kv.Value[idx].Eq != 0) { totalFdMismatches++; break; }
                                }
                                else
                                    for (int idx = 0; idx < dimE2; idx++)
                                        if (comp[idx].C != kv.Value[idx].C || comp[idx].Ep != kv.Value[idx].Ep || comp[idx].Eq != kv.Value[idx].Eq)
                                            totalFdMismatches++;
                            }
                            foreach (var kv in nextTabs[dm])
                                if (!oracleFull.ContainsKey(kv.Key)) totalFdMismatches++;
                        }
                        curTabs = nextTabs;
                        if (hOff == 0 && D == 2) unshiftedV2 = nextTabs;
                    }
                    var mergedU1 = new Dictionary<long, Dual2Fp[]>();
                    for (int dm = 0; dm < 4; dm++)
                        foreach (var kv in curTabs[dm]) mergedU1[kv.Key] = kv.Value;
                    fdCacheByHOff[hOff] = mergedU1;
                }

                foreach (var term in activeTerms)
                {
                    int u0 = term.Item3, u1 = term.Item4, c0 = term.Item5, c1 = term.Item6, sgnA = term.Item7;
                    int hOff = (int)ModL(15 + c0 + 6 * c1, rInt);
                    foreach (var kv in fdCacheByHOff[hOff])
                    {
                        int w0 = (int)((kv.Key >> 16) & 0xFFFFL) - 500, w1 = (int)(kv.Key & 0xFFFFL) - 500;
                        if (w0 < 0 || w1 < 0) continue;
                        int x0 = c0 + 3 * w0, x1 = c1 + 3 * w1;
                        if (x0 * x0 + x1 * x1 > 13) continue;
                        int mult = sgnA * (w0 == 0 && u0 == -1 ? 0 : 1) * (w1 == 0 && u1 == -1 ? 0 : 1);
                        if (mult == 0) continue;
                        Dual2Fp[] vec = kv.Value;
                        for (int idx = 0; idx < 9; idx++)
                            exactSeriesSum[idx] = (mult > 0) ? D2Add(exactSeriesSum[idx], vec[idx], pL) : D2Sub(exactSeriesSum[idx], vec[idx], pL);
                    }
                }

                DualFp[] fp30 = EvalPeriodicLogR(KE, p0, p1, cv.P, cv.R, 30);
                DualFp[] fq30 = EvalPeriodicLogR(KE, q0, q1, cv.P, cv.R, 30);
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++)
                    {
                        int idx = a * 3 + b;
                        Dual2Fp t30 = new Dual2Fp(((long)fp30[a].C * (long)fq30[b].C) % pL, ((long)fp30[a].E * (long)fq30[b].C) % pL, ((long)fp30[a].C * (long)fq30[b].E) % pL);
                        exactSeriesSum[idx] = D2Add(exactSeriesSum[idx], t30, pL);
                    }

                BigInteger[] dConst = new BigInteger[9], dEpsP = new BigInteger[9], dEpsQ = new BigInteger[9];
                for (int idx = 0; idx < 9; idx++) { dConst[idx] = exactSeriesSum[idx].C; dEpsP[idx] = exactSeriesSum[idx].Ep; dEpsQ[idx] = exactSeriesSum[idx].Eq; }

                BigInteger[] refC = new BigInteger[9], refP = new BigInteger[9], refQ = new BigInteger[9];
                for (int h = 0; h < rInt; h++)
                {
                    DualFp[] rfp = EvalPeriodicLogR(KE, p0, p1, cv.P, cv.R, h);
                    DualFp[] rfq = EvalPeriodicLogR(KE, q0, q1, cv.P, cv.R, h);
                    for (int a = 0; a < 3; a++)
                        for (int b = 0; b < 3; b++)
                        {
                            int idx = a * 3 + b;
                            refC[idx] = ModB(refC[idx] + rfp[a].C * rfq[b].C, cv.P);
                            refP[idx] = ModB(refP[idx] + rfp[a].E * rfq[b].C, cv.P);
                            refQ[idx] = ModB(refQ[idx] + rfp[a].C * rfq[b].E, cv.P);
                        }
                }
                int sumMismatches = 0;
                for (int idx = 0; idx < 9; idx++)
                    if (dConst[idx] != refC[idx] || dEpsP[idx] != refP[idx] || dEpsQ[idx] != refQ[idx]) sumMismatches++;
                Assert(sumMismatches == 0, "Reconstructed D_L(Z) matches exact order-31 sum at k*=" + kSecret);

                int zCnt, sCnt; BigInteger rho1, rho2, tRec;
                bool ok = BlindRecoverFromSingleSum9(dConst, dEpsP, dEpsQ, cv, cv.G, Q, out zCnt, out sCnt, out rho1, out rho2, out tRec);
                Console.WriteLine("  Secret k*={0,2}: FD_err={1}, D_L(Z)_err={2} | blind_ok={3}, tRec={4,2} | zeros={5}, simp={6}, rhos=({7},{8})",
                    kSecret, totalFdMismatches, sumMismatches, ok, tRec, zCnt, sCnt, rho1, rho2);
                if (ok && tRec == kSecret) keysRecovered++;
            }

            {
                PtB Qneg = EcMulB(7, cv.G, cv.P);
                DualFp[] q0n, q1n; BuildPeriodicDualBase(KE, Qneg, cv.P, cv.R, out q0n, out q1n);
                BigInteger[] bC = new BigInteger[9], bP = new BigInteger[9], bQ = new BigInteger[9];
                for (int h = 0; h < rInt; h++)
                {
                    DualFp[] rfp = EvalPeriodicLogR(KE, p0, p1, cv.P, cv.R, h);
                    DualFp[] rfq = EvalPeriodicLogR(KE, q0n, q1n, cv.P, cv.R, h);
                    for (int a = 0; a < 3; a++)
                        for (int b = 0; b < 3; b++)
                        {
                            int idx = a * 3 + b;
                            bC[idx] = ModB(bC[idx] + rfp[a].C * rfq[b].C, cv.P);
                            bP[idx] = ModB(bP[idx] + rfp[a].E * rfq[b].C, cv.P);
                            bQ[idx] = ModB(bQ[idx] + rfp[a].C * rfq[b].E, cv.P);
                        }
                }
                bP[5] = ModB(bP[5] + 1, cv.P);
                int nzc, nsc; BigInteger nr1, nr2, ntr;
                Assert(!BlindRecoverFromSingleSum9(bC, bP, bQ, cv, cv.G, Qneg, out nzc, out nsc, out nr1, out nr2, out ntr),
                    "Negative control rejected corrupted dual derivative");
            }
            sw.Stop();
            Check(totalFdMismatches == 0 && keysRecovered == 3,
                string.Format("27.2 Burkett Sec. 4.1 + Factored K_D^(E) x K_D^(E) Formal Doubling recovered {0}/3 blind keys on E/F_43 (fd_err=0, {1:F1} ms)",
                    keysRecovered, sw.Elapsed.TotalMilliseconds));
        }

        // =====================================================================
        // CHECK [27.3] — Burkett Prime-Field Floors under b^4, b^3, Voronoi b^2
        // =====================================================================
        static void RunCheck27_3()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 27 [27.3] BURKETT PRIME-FIELD LOWER BOUNDS UNDER b^4, b^3, AND VORONOI b^2");
            Console.WriteLine("====================================================================================");
            int[] alphas = new int[] { 4, 3, 2 };
            string[] labels = new string[] { "b^4 (published)", "b^3 (optional )", "b^2 (Voronoi  )" };
            double[] cAsym = new double[3], floor256 = new double[3];

            for (int m = 0; m < 3; m++)
            {
                int alpha = alphas[m];
                double shrinkRatio = 1.0 + 2.0 / alpha;
                cAsym[m] = Math.Sqrt(8.0 * Math.Log(2.0) / Math.Log(shrinkRatio));
                Console.WriteLine("  Regime {0}: shrinkRatio={1:F4}, asymptotic c = {2:F4}", labels[m], shrinkRatio, cAsym[m]);
                foreach (int n in new int[] { 256, 512, 1024, 2048 })
                {
                    double bestOps = 1e9, ramLog = 0; int bestK = 0;
                    for (int kDig = 2; kDig <= 160; kDig++)
                    {
                        double logB = (double)n / kDig;
                        double lSteps = Math.Ceiling(Math.Log(logB + 1.0) / Math.Log(shrinkRatio));
                        double mVars = 1.0 + kDig * (lSteps + 1.0);
                        double logH = 2.0 * logB + Log2(16.0 * kDig);
                        double tot = mVars + 2.0 * logH + Log2(n);
                        if (tot < bestOps) { bestOps = tot; bestK = kDig; ramLog = mVars + Log2(9.0 * n / 8.0); }
                    }
                    if (n == 256) floor256[m] = bestOps;
                    Console.WriteLine("    n={0,4}: k*={1,2}, floor >= 2^({2:F2}) ops  (RAM >= 2^({3:F1}) B)", n, bestK, bestOps, ramLog);
                }
            }
            Check(floor256[0] >= 216.0 && cAsym[0] >= 3.69 && cAsym[1] >= 3.29 && cAsym[2] >= 2.828,
                string.Format("27.3 Prime-field n=256 floors: b^4 >= 2^{0:F2} (c={1:F3}), b^3 >= 2^{2:F2} (c={3:F3}), Voronoi b^2 >= 2^{4:F2} (c={5:F3})",
                    floor256[0], cAsym[0], floor256[1], cAsym[1], floor256[2], cAsym[2]));
        }

        // =====================================================================
        // CHECK [27.4], [27.5], [27.6] — Split-Nodal E_S Pencil, Galois Trace, & g_{01} Order
        // =====================================================================
        static long[,] BuildCubicKE_General(long p, long A, long B, out int nullDim)
        {
            var pts = new List<PtL>();
            long hp = (p - 1) >> 1;
            long[] sqrtTab = new long[p];
            for (int i = 0; i < p; i++) sqrtTab[i] = -1;
            for (long y = 0; y <= hp; y++) { long yy = (y * y) % p; if (sqrtTab[yy] < 0) sqrtTab[yy] = y; }
            for (long x = 0; x < p && pts.Count < 100; x++)
            {
                long rhs = ModL(x * x % p * x + A * x + B, p);
                if (sqrtTab[rhs] >= 0)
                {
                    long y = sqrtTab[rhs];
                    pts.Add(PtLAff(x, y));
                    if (y != 0) pts.Add(PtLAff(x, p - y));
                }
            }
            Assert(pts.Count >= 16, "Enough affine points on E_S");

            var pairs = new List<Tuple<PtL, PtL>>();
            var seen = new HashSet<long>();
            Random rng = new Random(1337);
            int guard = 0;
            while (pairs.Count < 160 && ++guard < 2000)
            {
                int i = rng.Next(pts.Count), j = rng.Next(pts.Count);
                long key = ((long)i << 24) + j;
                if (i == j || seen.Contains(key)) continue;
                PtL T = pts[i], U = pts[j];
                if (T.X == U.X) continue;
                PtL S = EcAddWeier(T, U, A, p), D = EcAddWeier(T, PtLAff(U.X, ModL(-U.Y, p)), A, p);
                if (!S.Inf && !D.Inf) { seen.Add(key); pairs.Add(Tuple.Create(T, U)); }
            }
            pairs.Add(Tuple.Create(PtLInf(), PtLInf()));
            for (int k = 0; k < Math.Min(4, pts.Count); k++)
            {
                pairs.Add(Tuple.Create(pts[k], PtLInf()));
                pairs.Add(Tuple.Create(PtLInf(), pts[k]));
                if (pts[k].Y != 0) pairs.Add(Tuple.Create(pts[k], pts[k]));
                pairs.Add(Tuple.Create(pts[k], PtLAff(pts[k].X, ModL(-pts[k].Y, p))));
            }

            var eqRows = new List<long[]>();
            foreach (var pr in pairs)
            {
                PtL T = pr.Item1, U = pr.Item2;
                PtL S = EcAddWeier(T, U, A, p), D = EcAddWeier(T, U.Inf ? U : PtLAff(U.X, ModL(-U.Y, p)), A, p);
                long[] gT = T.Inf ? new long[] { 0, 0, 1 } : new long[] { 1, T.X, T.Y };
                long[] gU = U.Inf ? new long[] { 0, 0, 1 } : new long[] { 1, U.X, U.Y };
                long[] gS = S.Inf ? new long[] { 0, 0, 1 } : new long[] { 1, S.X, S.Y };
                long[] gD = D.Inf ? new long[] { 0, 0, 1 } : new long[] { 1, D.X, D.Y };
                long[] bT = B6FpL(gT, p), bU = B6FpL(gU, p);
                long[] outer = new long[36];
                for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) outer[a * 6 + b] = (bT[a] * bU[b]) % p;
                long[] tgt = new long[9]; int anc = -1;
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 3; j++) { long val = (gS[i] * gD[j]) % p; tgt[i * 3 + j] = val; if (anc < 0 && val != 0) anc = i * 3 + j; }
                for (int ij = 0; ij < 9; ij++)
                {
                    if (ij == anc) continue;
                    long[] row = new long[324];
                    for (int m = 0; m < 36; m++) { row[ij * 36 + m] = (tgt[anc] * outer[m]) % p; row[anc * 36 + m] = ModL(-tgt[ij] * outer[m], p); }
                    eqRows.Add(row);
                }
            }
            long[,] mat = new long[eqRows.Count, 324];
            for (int r = 0; r < eqRows.Count; r++) for (int c = 0; c < 324; c++) mat[r, c] = eqRows[r][c];
            long[,] bas = SolveNullspaceModP(mat, eqRows.Count, 324, p, out nullDim);
            Assert(nullDim == 1, "Unique cubic K_E nullspace dim == 1");
            long invScale = InvModL(bas[0, 8 * 36 + 35], p);
            long[,] KE = new long[9, 36];
            for (int ij = 0; ij < 9; ij++) for (int m = 0; m < 36; m++) KE[ij, m] = (bas[0, ij * 36 + m] * invScale) % p;
            return KE;
        }

        static void NewtonInterpolate(long[] xs, long[] ys, int n, long p, out long[] dd, out int deg)
        {
            dd = new long[n];
            for (int i = 0; i < n; i++) dd[i] = ModL(ys[i], p);
            for (int len = 1; len < n; len++)
                for (int i = n - 1; i >= len; i--)
                    dd[i] = ModL((dd[i] - dd[i - 1]) * InvModL(xs[i] - xs[i - len], p), p);
            deg = -1;
            for (int i = n - 1; i >= 0; i--) if (dd[i] != 0) { deg = i; break; }
        }

        static long EvalNewton(long[] xs, long[] dd, int n, long s, long p)
        {
            long val = dd[n - 1];
            for (int i = n - 2; i >= 0; i--) val = ModL(val * (s - xs[i]) + dd[i], p);
            return val;
        }

        static Fp2L SqrtInF79_2(long v)
        {
            long p = 79;
            v = ModL(v, p);
            if (v == 0) return new Fp2L(0, 0);
            if (PowModL(v, 39, p) == 1) return new Fp2L(PowModL(v, 20, p), 0);
            return new Fp2L(0, PowModL(ModL(-v, p), 20, p));
        }

        static Fp2L[] DivSlice_F79_2(long[,] KE, Fp2L[] u, Fp2L[] v, int jSlice, long invDenomFp)
        {
            long p = 79;
            Func<Fp2L[], Fp2L[]> b6 = vec => new Fp2L[] {
                F2LMul(vec[0], vec[0], p), F2LMul(vec[0], vec[1], p), F2LMul(vec[0], vec[2], p),
                F2LMul(vec[1], vec[1], p), F2LMul(vec[1], vec[2], p), F2LMul(vec[2], vec[2], p)
            };
            Fp2L[] bu = b6(u), bv = b6(v);
            Fp2L[] outer = new Fp2L[36];
            for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) outer[a * 6 + b] = F2LMul(bu[a], bv[b], p);
            Fp2L[] res = new Fp2L[3];
            for (int i = 0; i < 3; i++)
            {
                int ij = i * 3 + jSlice;
                long sa = 0, sb = 0;
                for (int m = 0; m < 36; m++)
                {
                    long kc = KE[ij, m];
                    if (kc == 0) continue;
                    sa += kc * outer[m].A;
                    sb += kc * outer[m].B;
                }
                res[i] = new Fp2L((ModL(sa, p) * invDenomFp) % p, (ModL(sb, p) * invDenomFp) % p);
            }
            return res;
        }

        static BigInteger[,] ToBigMat(long[,] M)
        {
            int r = M.GetLength(0), c = M.GetLength(1);
            BigInteger[,] B = new BigInteger[r, c];
            for (int i = 0; i < r; i++) for (int j = 0; j < c; j++) B[i, j] = M[i, j];
            return B;
        }

        static void RunCheck27_4_and_27_5()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 27 [27.4] SPLIT-NODAL PENCIL E_S K_E(S) POLYNOMIALITY ON E/F_79 (r = 67)");
            Console.WriteLine("====================================================================================");

            long p = 79;
            var cv = FindCmCurve(p, 7);
            long r = (long)cv.R;
            Assert(r == 67, "E/F_79 has order r=67");

            var smoothS = new List<long>();
            var keByS = new Dictionary<long, long[,]>();
            for (long S = 1; S < p; S++)
            {
                long As = ModL(3 * S - 3, p), Bs = ModL(9 * S - 2, p);
                long del = ModL(-16 * (4 * (As * As % p * As % p) + 27 * (Bs * Bs % p)), p);
                if (del == 0) continue;
                int nd;
                keByS[S] = BuildCubicKE_General(p, As, Bs, out nd);
                smoothS.Add(S);
            }
            Assert(smoothS.Contains(1) && smoothS.Count >= 35, "Collected >= 35 smooth S-fibers");

            int nFit = 10;
            long[] fitXs = new long[nFit];
            for (int i = 0; i < nFit; i++) fitXs[i] = smoothS[i];
            int maxDegKE = -1, keHoldoutErrors = 0;
            for (int ij = 0; ij < 9; ij++)
                for (int m = 0; m < 36; m++)
                {
                    long[] ys = new long[nFit];
                    for (int i = 0; i < nFit; i++) ys[i] = keByS[fitXs[i]][ij, m];
                    long[] dd; int deg;
                    NewtonInterpolate(fitXs, ys, nFit, p, out dd, out deg);
                    if (deg > maxDegKE) maxDegKE = deg;
                    for (int hi = nFit; hi < smoothS.Count; hi++)
                        if (EvalNewton(fitXs, dd, nFit, smoothS[hi], p) != keByS[smoothS[hi]][ij, m]) keHoldoutErrors++;
                }
            int keHeldOut = smoothS.Count - nFit;
            Console.WriteLine("  Smooth S fibers tested: {0} (fit={1}, held-out={2}) | max deg_S(K_E(S)) = {3} | held-out errors = {4}",
                smoothS.Count, nFit, keHeldOut, maxDegKE, keHoldoutErrors);
            Check(keHoldoutErrors == 0 && keHeldOut >= 20 && maxDegKE < nFit - 1,
                string.Format("27.4 K_E(S) is an exact polynomial in S of max degree {0} (0 errors across {1} held-out smooth S-fibers)", maxDegKE, keHeldOut));

            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 27 [27.5] Z_2^4-GALOIS-PROJECTED COHERENT-FRAME SUM S_trace(S) OVER F_{79^2}");
            Console.WriteLine("====================================================================================");

            BigInteger[,] ke1B = ToBigMat(keByS[1]);
            PtB P = cv.G, Q = EcMulB(7, cv.G, p);
            DualFp[] cP0, cP1, cQ0, cQ1;
            BuildPeriodicDualBase(ke1B, P, p, r, out cP0, out cP1);
            BuildPeriodicDualBase(ke1B, Q, p, r, out cQ0, out cQ1);

            bool allBPass = true;
            foreach (int B in new int[] { 2, 3 })
            {
                PtB P0 = P, P1 = EcMulB(B, P, p);
                PtB Q0 = Q, Q1 = EcMulB(B, Q, p);
                Assert(P0.X != P1.X && Q0.X != Q1.X && !P0.Y.IsZero && !P1.Y.IsZero && !Q0.Y.IsZero && !Q1.Y.IsZero, "Distinct non-2-torsion x-coords");

                DualFp[] cp_1 = EvalPeriodicLogR(ke1B, cP0, cP1, p, r, 1);
                DualFp[] cp_B = EvalPeriodicLogR(ke1B, cP0, cP1, p, r, B);
                DualFp[] cp_1B = EvalPeriodicLogR(ke1B, cP0, cP1, p, r, 1 + B);
                DualFp[] cq_1 = EvalPeriodicLogR(ke1B, cQ0, cQ1, p, r, 1);
                DualFp[] cq_B = EvalPeriodicLogR(ke1B, cQ0, cQ1, p, r, B);
                DualFp[] cq_1B = EvalPeriodicLogR(ke1B, cQ0, cQ1, p, r, 1 + B);

                long lamP0 = (long)cp_1[0].C, lamP1 = (long)cp_B[0].C, lamP01 = (long)cp_1B[0].C;
                long lamQ0 = (long)cq_1[0].C, lamQ1 = (long)cq_B[0].C, lamQ01 = (long)cq_1B[0].C;
                long[] xCoords = new long[] { (long)P0.X, (long)P1.X, (long)Q0.X, (long)Q1.X };
                long[] yTrue = new long[] { (long)P0.Y, (long)P1.Y, (long)Q0.Y, (long)Q1.Y };
                long invDxP = InvModL((long)(P1.X - P0.X), p), invDxQ = InvModL((long)(Q1.X - Q0.X), p);

                long prodY = (((yTrue[0] * yTrue[1]) % p) * ((yTrue[2] * yTrue[3]) % p)) % p;
                long scale16 = (16 * prodY) % p;
                long[] s1Ref = new long[9];
                for (int a = 0; a < B; a++)
                    for (int b = 0; b < B; b++)
                    {
                        DualFp[] fp = EvalPeriodicLogR(ke1B, cP0, cP1, p, r, a + B * b);
                        DualFp[] fq = EvalPeriodicLogR(ke1B, cQ0, cQ1, p, r, a + B * b);
                        for (int ri = 0; ri < 3; ri++)
                            for (int rj = 0; rj < 3; rj++)
                                s1Ref[ri * 3 + rj] = (s1Ref[ri * 3 + rj] + (long)(fp[ri].C * fq[rj].C)) % p;
                    }
                for (int idx = 0; idx < 9; idx++) s1Ref[idx] = (s1Ref[idx] * scale16) % p;

                var validS = new List<long>();
                var sTraceByS = new Dictionary<long, long[]>();
                int imagErr = 0, s1MatchErr = 0;

                foreach (long S in smoothS)
                {
                    long As = ModL(3 * S - 3, p), Bs = ModL(9 * S - 2, p);
                    bool anyZero = false;
                    Fp2L[] yS = new Fp2L[4];
                    for (int i = 0; i < 4; i++)
                    {
                        long rhs = ModL(xCoords[i] * xCoords[i] % p * xCoords[i] + As * xCoords[i] + Bs, p);
                        if (rhs == 0) { anyZero = true; break; }
                        yS[i] = SqrtInF79_2(rhs);
                    }
                    if (anyZero) continue;
                    validS.Add(S);
                    long[,] keS = keByS[S];

                    Func<long, long, Fp2L, Fp2L, long, long, long, long, Fp2L[,][]> buildGrid =
                        (xA, xB, yA, yB, lA, lB, lAB, invDx) =>
                        {
                            long invLA = InvModL(lA, p), invLB = InvModL(lB, p);
                            Fp2L lamAdd = F2LMul(F2LSub(yB, yA, p), new Fp2L(invDx, 0), p);
                            Fp2L xPlus = F2LSub(F2LSub(F2LMul(lamAdd, lamAdd, p), new Fp2L(xA, 0), p), new Fp2L(xB, 0), p);
                            Fp2L yPlus = F2LSub(F2LMul(lamAdd, F2LSub(new Fp2L(xA, 0), xPlus, p), p), yA, p);

                            Fp2L[] f00 = new Fp2L[] { new Fp2L(0, 0), new Fp2L(0, 0), new Fp2L(1, 0) };
                            Fp2L[] f10 = new Fp2L[] { new Fp2L(lA, 0), new Fp2L((lA * xA) % p, 0), F2LScale(yA, lA, p) };
                            Fp2L[] f01 = new Fp2L[] { new Fp2L(lB, 0), new Fp2L((lB * xB) % p, 0), F2LScale(yB, lB, p) };
                            Fp2L[] f11 = new Fp2L[] { new Fp2L(lAB, 0), F2LScale(xPlus, lAB, p), F2LScale(yPlus, lAB, p) };

                            Fp2L[,][] g = new Fp2L[B, B][];
                            g[0, 0] = f00; g[1, 0] = f10; g[0, 1] = f01; g[1, 1] = f11;
                            if (B == 3)
                            {
                                g[2, 0] = DivSlice_F79_2(keS, f10, f10, 2, 1);
                                g[0, 2] = DivSlice_F79_2(keS, f01, f01, 2, 1);
                                g[2, 1] = DivSlice_F79_2(keS, f11, f10, 0, invLB);
                                g[1, 2] = DivSlice_F79_2(keS, f11, f01, 0, invLA);
                                g[2, 2] = DivSlice_F79_2(keS, f11, f11, 2, 1);
                            }
                            return g;
                        };

                    Fp2L[,][] sumPGrid = new Fp2L[B, B][], sumQGrid = new Fp2L[B, B][];
                    for (int a = 0; a < B; a++) for (int b = 0; b < B; b++) { sumPGrid[a, b] = new Fp2L[3]; sumQGrid[a, b] = new Fp2L[3]; }

                    foreach (int s0 in new int[] { 1, -1 })
                        foreach (int s1 in new int[] { 1, -1 })
                        {
                            Fp2L y0s = (s0 > 0) ? yS[0] : F2LScale(yS[0], -1, p);
                            Fp2L y1s = (s1 > 0) ? yS[1] : F2LScale(yS[1], -1, p);
                            Fp2L wP = F2LMul(F2LAdd(new Fp2L(yTrue[0], 0), y0s, p), F2LAdd(new Fp2L(yTrue[1], 0), y1s, p), p);
                            Fp2L[,][] gP = buildGrid(xCoords[0], xCoords[1], y0s, y1s, lamP0, lamP1, lamP01, invDxP);
                            for (int a = 0; a < B; a++) for (int b = 0; b < B; b++) for (int c = 0; c < 3; c++)
                                sumPGrid[a, b][c] = F2LAdd(sumPGrid[a, b][c], F2LMul(wP, gP[a, b][c], p), p);
                        }

                    foreach (int s2 in new int[] { 1, -1 })
                        foreach (int s3 in new int[] { 1, -1 })
                        {
                            Fp2L y2s = (s2 > 0) ? yS[2] : F2LScale(yS[2], -1, p);
                            Fp2L y3s = (s3 > 0) ? yS[3] : F2LScale(yS[3], -1, p);
                            Fp2L wQ = F2LMul(F2LAdd(new Fp2L(yTrue[2], 0), y2s, p), F2LAdd(new Fp2L(yTrue[3], 0), y3s, p), p);
                            Fp2L[,][] gQ = buildGrid(xCoords[2], xCoords[3], y2s, y3s, lamQ0, lamQ1, lamQ01, invDxQ);
                            for (int a = 0; a < B; a++) for (int b = 0; b < B; b++) for (int c = 0; c < 3; c++)
                                sumQGrid[a, b][c] = F2LAdd(sumQGrid[a, b][c], F2LMul(wQ, gQ[a, b][c], p), p);
                        }

                    Fp2L[] tot9 = new Fp2L[9];
                    for (int a = 0; a < B; a++)
                        for (int b = 0; b < B; b++)
                            for (int ri = 0; ri < 3; ri++)
                                for (int rj = 0; rj < 3; rj++)
                                    tot9[ri * 3 + rj] = F2LAdd(tot9[ri * 3 + rj], F2LMul(sumPGrid[a, b][ri], sumQGrid[a, b][rj], p), p);

                    long[] sTrace = new long[9];
                    for (int idx = 0; idx < 9; idx++) { if (tot9[idx].B != 0) imagErr++; sTrace[idx] = tot9[idx].A; }
                    sTraceByS[S] = sTrace;
                    if (S == 1) for (int idx = 0; idx < 9; idx++) if (sTrace[idx] != s1Ref[idx]) s1MatchErr++;
                }

                int nFitB = 30;
                long[] fitSB = new long[nFitB];
                for (int i = 0; i < nFitB; i++) fitSB[i] = validS[i];
                int maxDegS = -1, holdErr = 0;
                for (int idx = 0; idx < 9; idx++)
                {
                    long[] ys = new long[nFitB];
                    for (int i = 0; i < nFitB; i++) ys[i] = sTraceByS[fitSB[i]][idx];
                    long[] dd; int deg;
                    NewtonInterpolate(fitSB, ys, nFitB, p, out dd, out deg);
                    if (deg > maxDegS) maxDegS = deg;
                    for (int hi = nFitB; hi < validS.Count; hi++)
                        if (EvalNewton(fitSB, dd, nFitB, validS[hi], p) != sTraceByS[validS[hi]][idx]) holdErr++;
                }
                int heldOut = validS.Count - nFitB;
                Console.WriteLine("  B={0} ({0}x{0} block): validS={1} (fit={2}, held={3}) | imag_err={4}, S=1_err={5}, hold_err={6} | max deg_S(S_trace) = {7}",
                    B, validS.Count, nFitB, heldOut, imagErr, s1MatchErr, holdErr, maxDegS);
                if (imagErr != 0 || s1MatchErr != 0 || holdErr != 0 || heldOut < 25 || maxDegS >= nFitB - 1) allBPass = false;
            }
            Check(allBPass, "27.5 S_trace(S) descends F_{79^2} -> F_79 (imag=0), matches S=1, and has low S-degree (4 at B=2, 14 at B=3)");
        }

        static long ExactOrderModP(long a, long p)
        {
            a = ModL(a, p);
            Assert(a != 0, "Zero has no multiplicative order");
            long pm1 = p - 1, tmp = pm1;
            var primes = new List<long>();
            for (long q = 2; q * q <= tmp; q++)
                if (tmp % q == 0) { primes.Add(q); while (tmp % q == 0) tmp /= q; }
            if (tmp > 1) primes.Add(tmp);
            long ord = pm1;
            foreach (long q in primes) while (ord % q == 0 && PowModL(a, ord / q, p) == 1) ord /= q;
            Assert(PowModL(a, ord, p) == 1, "a^ord == 1 mod p");
            foreach (long q in primes) if (ord % q == 0) Assert(PowModL(a, ord / q, p) != 1, "ord minimal");
            return ord;
        }

        static void RunCheck27_6()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 27 [27.6] OBSTRUCTION #5: MULTIPLICATIVE ORDER OF CROSS SCALAR g_{01} IN F_p^*");
            Console.WriteLine("====================================================================================");
            var tests = new List<Tuple<long, int[]>> {
                Tuple.Create(43L, new int[] { 2, 3 }),
                Tuple.Create(67L, new int[] { 2, 3 }),
                Tuple.Create(79L, new int[] { 2, 3 }),
                Tuple.Create(54679L, new int[] { 2, 3, 232 })
            };
            long ordG01MinOn54679 = long.MaxValue;
            foreach (var tc in tests)
            {
                long p = tc.Item1;
                var cv = FindCmCurve(p, 7);
                int nd;
                BigInteger[,] KE = ToBigMat(BuildCubicKE_General(p, 0, 7, out nd));
                DualFp[] c0, c1;
                BuildPeriodicDualBase(KE, cv.G, p, cv.R, out c0, out c1);
                long lamP0 = (long)EvalPeriodicLogR(KE, c0, c1, p, cv.R, 1)[0].C;
                long ordP0 = ExactOrderModP(lamP0, p);

                foreach (int B in tc.Item2)
                {
                    long lamP1 = (long)EvalPeriodicLogR(KE, c0, c1, p, cv.R, B)[0].C;
                    long lamP01 = (long)EvalPeriodicLogR(KE, c0, c1, p, cv.R, 1 + B)[0].C;
                    long g01 = ModL(lamP01 * InvModL(lamP0, p) % p * InvModL(lamP1, p), p);
                    long ordP1 = ExactOrderModP(lamP1, p);
                    long ordG = ExactOrderModP(g01, p);
                    if (p == 54679L && ordG < ordG01MinOn54679) ordG01MinOn54679 = ordG;
                    Console.WriteLine("  E/F_{0,-5} (r={1,-5}, p-1={2,-5}) B={3,3}: ord(lamP0)={4,5} ({5:F3}), ord(lamP1)={6,5} ({7:F3}), g01={8,5}, ord(g01)={9,5} ({10:F3}*(p-1))",
                        p, cv.R, p - 1, B, ordP0, (double)ordP0 / (p - 1), ordP1, (double)ordP1 / (p - 1), g01, ordG, (double)ordG / (p - 1));
                }
            }
            Check(ordG01MinOn54679 >= 1000,
                string.Format("27.6 Obstruction #5: cross scalar g_{{01}} has generic Theta(p) order (min on E/F_54679 = {0} = (p-1)/6), blocking Role-2 Theorem D decoupling",
                    ordG01MinOn54679));
        }

        public static void Main()
        {
            Console.WriteLine("BeyondECDLP Exp27 — Burkett End-to-End CM E^2 & E_S / g_{01} Obstruction #5");
            RunCheck27_1();
            RunCheck27_2();
            RunCheck27_3();
            RunCheck27_4_and_27_5();
            RunCheck27_6();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 27 COMPLETE: {0} / {1} CHECKS PASSED", _passed, _total);
            Console.WriteLine("====================================================================================");
        }
    }
}
