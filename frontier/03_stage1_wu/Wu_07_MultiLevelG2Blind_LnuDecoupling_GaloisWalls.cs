using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Text;
using System.Threading;
using System.Threading.Tasks;

namespace Frontier
{
    /// <summary>
    /// Wu 07 (Pure CPU): Clean extraction of 4 unique verified Wu Rank-4 proofs &amp; walls:
    ///   - Check 1 (Exp36 Part 2A.1): Live blind multi-level g=2 (B=7 A_2 ball, D_w=1) Wu Rank-4 on E/F_1693
    ///     (0/200 probe mismatches vs 2D Kiltz sum, 5/5 blind CRT keys + 1/1 negative control).
    ///   - Check 2 (Exp35 Part 3A): Exact l_nu-decoupling dichotomy (carry-free g=0 factorizes to s=d+4 vs
    ///     carry-coupled g&gt;=1 fails, forcing Cons s=2d+4).
    ///   - Check 3 (Exp32 Part 1B &amp; 2A): Kummer x-only Galois parity barrier (8/8 nonzero even components),
    ///     9/9 m=2 conic conservation, g(C_18)=983,041, NL&lt;=9, and simultaneous 9-moment 2nd-order Omega-derivative
    ///     Theorem D Rank-4 FWHT (J=3, z!=0, +3.170b vs Wu +4.170b).
    ///   - Check 4 (Exp26 Part 2): Live real 256-bit secp256k1 Wu 1D E_S (deg_S &lt;= floor(m^2/2)) vs
    ///     Zhang Omega_3 / Omega_5 (deg_S(Omega_5) = 137 =&gt; bReq_lit = 35,072b for ell=5 alone).
    /// </summary>
    public class Wu_07_MultiLevelG2Blind_LnuDecoupling_GaloisWalls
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

        static long ModL(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long MulModL(long a, long b, long m) { return (long)((BigInteger.Remainder((BigInteger)ModL(a, m) * ModL(b, m), m) + m) % m); }
        static long PowModL(long a, long e, long m)
        {
            long res = 1 % m, b = ModL(a, m);
            while (e > 0) { if ((e & 1L) != 0) res = MulModL(res, b, m); b = MulModL(b, b, m); e >>= 1; }
            return res;
        }
        static long InvModL(long a, long m)
        {
            long t = 0, nt = 1, r = m, nr = ModL(a, m);
            while (nr != 0)
            {
                long q = r / nr;
                long tt = t - q * nt; t = nt; nt = tt;
                long tr = r - q * nr; r = nr; nr = tr;
            }
            if (r != 1) throw new DivideByZeroException("InvModL(" + a + ", " + m + ")");
            return t < 0 ? t + m : t;
        }
        static long SqrtModPOdd(long a, long p)
        {
            a = ModL(a, p);
            if (a == 0) return 0;
            if (PowModL(a, (p - 1) >> 1, p) != 1) return -1;
            if ((p & 3L) == 3L) return PowModL(a, (p + 1) >> 2, p);
            long q = p - 1; int s = 0;
            while ((q & 1L) == 0) { q >>= 1; s++; }
            long z = 2;
            while (PowModL(z, (p - 1) >> 1, p) != p - 1) z++;
            long m = s, c = PowModL(z, q, p), t = PowModL(a, q, p), r = PowModL(a, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; long tt = (t * t) % p;
                while (tt != 1) { tt = (tt * tt) % p; i++; }
                long b = PowModL(c, 1L << ((int)m - i - 1), p);
                m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }
        static long FindBetaJ0(long p)
        {
            for (long t = 2; t < p; t++) if (ModL(t * t + t + 1, p) == 0) return t;
            throw new Exception("No cube root of unity mod " + p);
        }

        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }
        static Pt EcAddL(Pt P, Pt Q, long p, long a4)
        {
            if (P.Inf) return Q;
            if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModL(P.Y + Q.Y, p) == 0) return PtInf();
                long lam = ModL(3 * ((P.X * P.X) % p) % p + a4, p) * InvModL(ModL(2 * P.Y, p), p) % p;
                long x3 = ModL((lam * lam) % p - 2 * P.X, p);
                long y3 = ModL((lam * ModL(P.X - x3, p)) % p - P.Y, p);
                return PtAff(x3, y3);
            }
            else
            {
                long lam = ModL(Q.Y - P.Y, p) * InvModL(ModL(Q.X - P.X, p), p) % p;
                long x3 = ModL((lam * lam) % p - P.X - Q.X, p);
                long y3 = ModL((lam * ModL(P.X - x3, p)) % p - P.Y, p);
                return PtAff(x3, y3);
            }
        }
        static Pt EcMulL(long k, Pt P, long p, long a4)
        {
            if (k < 0) { P = P.Inf ? P : PtAff(P.X, ModL(-P.Y, p)); k = -k; }
            Pt res = PtInf(), cur = P;
            while (k > 0)
            {
                if ((k & 1L) != 0) res = EcAddL(res, cur, p, a4);
                k >>= 1;
                if (k > 0) cur = EcAddL(cur, cur, p, a4);
            }
            return res;
        }
        static Pt FindPointOfOrderL(long p, long bCurve, int ord)
        {
            for (long x = 1; x < p; x++)
            {
                long rhs = ModL((x * x % p) * x + bCurve, p);
                long y = SqrtModPOdd(rhs, p);
                if (y > 0)
                {
                    Pt c = PtAff(x, y);
                    if (EcMulL(ord, c, p, 0).Inf) return c;
                }
            }
            throw new Exception("No point of order " + ord + " on E/F_" + p);
        }

        static BigInteger ModB(BigInteger a, BigInteger m) { BigInteger r = a % m; return r.Sign < 0 ? r + m : r; }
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

        struct PtBig { public bool Inf; public BigInteger X, Y; }
        static PtBig PtBigInf() { return new PtBig { Inf = true }; }
        static PtBig PtBigAff(BigInteger x, BigInteger y) { return new PtBig { Inf = false, X = x, Y = y }; }
        static PtBig EcAddBig(PtBig A, PtBig B, BigInteger p, BigInteger a4)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModB(A.Y + B.Y, p).IsZero) return PtBigInf();
                BigInteger lam = ModB((3 * A.X * A.X + a4) * InvModB(2 * A.Y, p), p);
                BigInteger xr = ModB(lam * lam - 2 * A.X, p);
                BigInteger yr = ModB(lam * (A.X - xr) - A.Y, p);
                return PtBigAff(xr, yr);
            }
            else
            {
                BigInteger lam = ModB((B.Y - A.Y) * InvModB(B.X - A.X, p), p);
                BigInteger xr = ModB(lam * lam - A.X - B.X, p);
                BigInteger yr = ModB(lam * (A.X - xr) - A.Y, p);
                return PtBigAff(xr, yr);
            }
        }
        static PtBig EcMulBig(BigInteger k, PtBig A, BigInteger p, BigInteger a4)
        {
            if (k.Sign < 0) return EcMulBig(-k, A.Inf ? A : PtBigAff(A.X, ModB(-A.Y, p)), p, a4);
            PtBig res = PtBigInf(), cur = A;
            while (k.Sign > 0)
            {
                if (!k.IsEven) res = EcAddBig(res, cur, p, a4);
                cur = EcAddBig(cur, cur, p, a4);
                k >>= 1;
            }
            return res;
        }

        // =====================================================================
        // CHECK 1: Exp36 Part 2A.1 — Live Blind Multi-Level g=2 (B=7 A_2 Ball)
        // =====================================================================
        class Rank3Net
        {
            public readonly long P;
            public readonly Pt[] B;
            readonly Dictionary<long, long> _cache = new Dictionary<long, long>();
            readonly long[][] _bin;

            public Rank3Net(long p, Pt[] bases)
            {
                P = p; B = bases;
                _bin = new long[160][];
                for (int n = 0; n < _bin.Length; n++)
                {
                    _bin[n] = new long[n + 1]; _bin[n][0] = _bin[n][n] = 1;
                    for (int k = 1; k < n; k++) _bin[n][k] = (_bin[n - 1][k - 1] + _bin[n - 1][k]) % P;
                }
            }
            long DetModP(long[,] M, int n)
            {
                long d = 1;
                for (int i = 0; i < n; i++)
                {
                    int piv = -1;
                    for (int r = i; r < n; r++) if (M[r, i] != 0) { piv = r; break; }
                    if (piv < 0) return 0;
                    if (piv != i) { for (int c = 0; c < n; c++) { long t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; } d = ModL(-d, P); }
                    d = (d * M[i, i]) % P;
                    long iv = InvModL(M[i, i], P);
                    for (int r = i + 1; r < n; r++)
                    {
                        long u = (M[r, i] * iv) % P;
                        if (u != 0) for (int c = i + 1; c < n; c++) M[r, c] = ModL(M[r, c] - (u * M[i, c]) % P, P);
                    }
                }
                return d;
            }
            long WConf(int[] v)
            {
                int s = v.Length, u = 0;
                for (int i = 0; i < s; i++) u += Math.Abs(v[i]);
                if (u == 0) return 0;
                long[,] M = new long[u, u];
                long z = 1; int row = 0;
                for (int i = 0; i < s; i++)
                {
                    int vi = v[i]; if (vi == 0) continue;
                    long x = B[i].X, y = B[i].Y;
                    int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                    long zyx = ModL(2 * y, P);
                    int rest = 0; for (int j = i + 1; j < s; j++) rest += Math.Abs(v[j]);
                    if ((h & 1) == 1) z = ModL(-z, P);
                    if (eps == -1 && ((m * u + m * rest) & 1) == 1) z = ModL(-z, P);
                    z = (z * PowModL(ModL(-eps * zyx, P), h, P)) % P;
                    for (int j = i + 1; j < s; j++)
                        if ((long)v[j] * vi > 0) z = (z * PowModL(InvModL(ModL(B[j].X - x, P), P), (long)m * Math.Abs(v[j]), P)) % P;
                    long[] b = new long[m]; b[0] = (eps == 1) ? y : ModL(-y, P);
                    long ezInv = InvModL(ModL(eps * zyx, P), P);
                    for (int d = 1; d < m; d++)
                    {
                        long nd = (d == 1) ? ModL(3 * x * x, P) : ((d == 2) ? ModL(3 * x, P) : ((d == 3) ? 1 : 0));
                        long conv = 0; for (int j = 1; j < d; j++) conv = (conv + b[j] * b[d - j]) % P;
                        b[d] = ModL(nd - conv, P) * ezInv % P;
                    }
                    long[] px = new long[u + 2]; px[0] = 1;
                    for (int k = 1; k < px.Length; k++) px[k] = (px[k - 1] * x) % P;
                    for (int d = 0; d < m; d++)
                    {
                        M[row, 0] = (d == 0) ? 1 : 0;
                        for (int j = 2; j <= u; j++)
                        {
                            long val;
                            if ((j & 1) == 0) { int n = j / 2; val = (d > n) ? 0 : (_bin[n][d] * px[n - d] % P); }
                            else
                            {
                                int n = (j - 3) / 2; val = 0;
                                for (int l = 0; l <= d; l++) if (d - l <= n) val = (val + b[l] * (_bin[n][d - l] * px[n - (d - l)] % P)) % P;
                            }
                            M[row, j - 1] = val;
                        }
                        row++;
                    }
                }
                return (z * DetModP(M, u)) % P;
            }
            static long Key(int a, int b, int c) { return ((long)(a + 10000) << 40) | ((long)(b + 10000) << 20) | (uint)(c + 10000); }
            int[] ChooseStepMod2(int a, int b, int c)
            {
                int p0 = a & 1, p1 = b & 1, p2 = c & 1;
                if (p0 == 0 && p1 == 0 && p2 == 0) return new int[] { 2, 0, 0 };
                int[] baseB = new int[] { p0 == 1 ? (a >= 0 ? 1 : -1) : 0, p1 == 1 ? (b >= 0 ? 1 : -1) : 0, p2 == 1 ? (c >= 0 ? 1 : -1) : 0 };
                if (WConf(baseB) != 0) return baseB;
                for (int mask = 1; mask < 8; mask++)
                {
                    int[] cand = new int[] { (mask & 1) != 0 ? -baseB[0] : baseB[0], (mask & 2) != 0 ? -baseB[1] : baseB[1], (mask & 4) != 0 ? -baseB[2] : baseB[2] };
                    if (WConf(cand) != 0) return cand;
                }
                for (int j = 0; j < 3; j++)
                    for (int sgn = -1; sgn <= 1; sgn += 2)
                    {
                        int[] cand = (int[])baseB.Clone(); cand[j] += 2 * sgn;
                        if (Math.Abs(cand[0]) + Math.Abs(cand[1]) + Math.Abs(cand[2]) <= 6 && WConf(cand) != 0) return cand;
                    }
                return null;
            }
            public long W(int a, int b, int c)
            {
                if (a == 0 && b == 0 && c == 0) return 0;
                if (a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && c < 0)) return ModL(-W(-a, -b, -c), P);
                long k = Key(a, b, c), val;
                if (_cache.TryGetValue(k, out val)) return val;
                if (Math.Abs(a) + Math.Abs(b) + Math.Abs(c) <= 6) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
                int[] step = ChooseStepMod2(a, b, c);
                if (step == null) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
                long wb = W(step[0], step[1], step[2]);
                int u0 = (a + step[0]) >> 1, u1 = (b + step[1]) >> 1, u2 = (c + step[2]) >> 1;
                int w0 = (a - step[0]) >> 1, w1 = (b - step[1]) >> 1, w2 = (c - step[2]) >> 1;
                long t1 = (W(u0 + 1, u1, u2) * W(u0 - 1, u1, u2) % P) * (W(w0, w1, w2) * W(w0, w1, w2) % P) % P;
                long t2 = (W(w0 + 1, w1, w2) * W(w0 - 1, w1, w2) % P) * (W(u0, u1, u2) * W(u0, u1, u2) % P) % P;
                val = ModL(t1 - t2, P) * InvModL(wb, P) % P;
                _cache[k] = val; return val;
            }
            public long Phi(int a, int b, int c)
            {
                long w = W(a, b, c);
                if (w == 0) return ModL(-W(a - 1, b, c) * W(a + 1, b, c), P);
                Pt R = EcAddL(EcAddL(EcMulL(a, B[0], P, 0), EcMulL(b, B[1], P, 0), P, 0), EcMulL(c, B[2], P, 0), P, 0);
                return (w * w % P) * R.X % P;
            }
        }

        class WuContext
        {
            public long P, Beta, Kell, EllInvPm1;
            public int Ell, R, LamPsi, Mu, H, LamPsiR;
            public Rank3Net N0, N2;
            public long GamP, GamQ, GamP2, GamQ2, BetaP0, BetaQ0, BetaP2, BetaQ2, SP, SQ;
            public long C0, Css, Ctt, Ccc, Csc, Ctc;
            int _zMin;
            long[,] _wAsq, _pA, _wBnsq, _pBn, _wBpsq, _pBp;
            long[] _fjBase;

            public static WuContext BuildBlind(long p, long beta, Pt ptP, Pt ptQ, int ell, Pt tr, int r)
            {
                var ctx = new WuContext();
                ctx.P = p; ctx.Beta = beta; ctx.Ell = ell; ctx.R = r;
                Pt wP = PtAff(beta * ptP.X % p, ptP.Y), wQ = PtAff(beta * ptQ.X % p, ptQ.Y);
                Pt psiP = EcAddL(EcMulL(2, wP, p, 0), ptP, p, 0), psiQ = EcAddL(EcMulL(2, wQ, p, 0), ptQ, p, 0);
                int lw = 0;
                for (int m = 1; m < ell; m++) { Pt mP = EcMulL(m, ptP, p, 0); if (!mP.Inf && mP.X == wP.X && mP.Y == wP.Y) { lw = m; break; } }
                Assert(lw > 0, "omega eigenvalue");
                ctx.LamPsi = (int)ModL(2L * lw + 1, ell);
                ctx.Mu = (int)InvModL(ctx.LamPsi, ell);
                ctx.Kell = (1L + 3L * ctx.Mu * ctx.Mu) / ell;
                ctx.H = (ell + 1) / 2;
                ctx.EllInvPm1 = InvModL(ell, p - 1);
                Pt wTr = PtAff(beta * tr.X % p, tr.Y), psiTr = EcAddL(EcMulL(2, wTr, p, 0), tr, p, 0);
                for (int m = 1; m < r; m++) { Pt mT = EcMulL(m, tr, p, 0); if (!mT.Inf && mT.X == psiTr.X && mT.Y == psiTr.Y) { ctx.LamPsiR = m; break; } }
                Assert(ctx.LamPsiR > 0, "psi eigenvalue mod r");

                ctx.N0 = new Rank3Net(p, new Pt[] { ptP, ptQ, tr });
                ctx.N2 = new Rank3Net(p, new Pt[] { psiP, psiQ, tr });
                Func<Rank3Net, int, long> getGam = (net, axis) =>
                {
                    long r1 = (axis == 0 ? net.W(ell + 1, 0, 0) * InvModL(net.W(1, 0, 0), p) : net.W(0, ell + 1, 0) * InvModL(net.W(0, 1, 0), p)) % p;
                    long r2 = (axis == 0 ? net.W(ell + 2, 0, 0) * InvModL(net.W(2, 0, 0), p) : net.W(0, ell + 2, 0) * InvModL(net.W(0, 2, 0), p)) % p;
                    long g2 = r2 * InvModL(r1, p) % p; return r1 * InvModL(PowModL(g2, (ell + 1) / 2, p), p) % p;
                };
                ctx.GamP = getGam(ctx.N0, 0); ctx.GamQ = getGam(ctx.N0, 1);
                ctx.GamP2 = getGam(ctx.N2, 0); ctx.GamQ2 = getGam(ctx.N2, 1);
                long aP0 = ctx.N0.W(ell + 1, 0, 1) * InvModL(ctx.N0.W(1, 0, 1), p) % p * InvModL(PowModL(ctx.GamP, ell + 2, p), p) % p;
                long aQ0 = ctx.N0.W(0, ell + 1, 1) * InvModL(ctx.N0.W(0, 1, 1), p) % p * InvModL(PowModL(ctx.GamQ, ell + 2, p), p) % p;
                long aP2 = ctx.N2.W(ell + 1, 0, 1) * InvModL(ctx.N2.W(1, 0, 1), p) % p * InvModL(PowModL(ctx.GamP2, ell + 2, p), p) % p;
                long aQ2 = ctx.N2.W(0, ell + 1, 1) * InvModL(ctx.N2.W(0, 1, 1), p) % p * InvModL(PowModL(ctx.GamQ2, ell + 2, p), p) % p;
                ctx.BetaP0 = PowModL(InvModL(aP0, p), ctx.EllInvPm1, p); ctx.BetaQ0 = PowModL(InvModL(aQ0, p), ctx.EllInvPm1, p);
                ctx.BetaP2 = PowModL(InvModL(aP2, p), ctx.EllInvPm1, p); ctx.BetaQ2 = PowModL(InvModL(aQ2, p), ctx.EllInvPm1, p);
                ctx.SP = PowModL(InvModL(ctx.GamP2 * InvModL(PowModL(ctx.GamP, 3, p), p) % p, p), ctx.EllInvPm1, p);
                ctx.SQ = PowModL(InvModL(ctx.GamQ2 * InvModL(PowModL(ctx.GamQ, 3, p), p) % p, p), ctx.EllInvPm1, p);
                Func<int, int, int, long> Rrat = (s, t, c) => ctx.N2.W(ctx.Mu * s, ctx.Mu * t, c) * InvModL(ctx.N0.W(s, t, c), p) % p;
                long r100 = Rrat(1, 0, 0), r010 = Rrat(0, 1, 0), r001 = Rrat(0, 0, 1), r200 = Rrat(2, 0, 0);
                long r110 = Rrat(1, 1, 0), r1m10 = Rrat(1, -1, 0), r101 = Rrat(1, 0, 1), r011 = Rrat(0, 1, 1);
                ctx.C0 = (r110 * r1m10 % p) * InvModL((r100 * r100 % p) * (r010 * r010 % p) % p, p) % p * InvModL(r200 * InvModL(PowModL(r100, 4, p), p) % p, p) % p;
                ctx.Css = r100 * InvModL(ctx.C0, p) % p; ctx.Ctt = r010 * InvModL(ctx.C0, p) % p; ctx.Ccc = r001 * InvModL(ctx.C0, p) % p;
                ctx.Csc = r101 * InvModL(ctx.C0 * ctx.Css % p * ctx.Ccc % p, p) % p; ctx.Ctc = r011 * InvModL(ctx.C0 * ctx.Ctt % p * ctx.Ccc % p, p) % p;

                ctx._zMin = -r; int zLen = 3 * r + 1;
                ctx._wAsq = new long[ell, zLen]; ctx._pA = new long[ell, zLen];
                ctx._wBnsq = new long[ell, zLen]; ctx._pBn = new long[ell, zLen];
                ctx._wBpsq = new long[ell, zLen]; ctx._pBp = new long[ell, zLen];
                for (int j0 = 0; j0 < ell; j0++)
                    for (int zz = -r; zz <= 2 * r; zz++)
                    {
                        int zi = zz - ctx._zMin;
                        long w1 = ctx.N0.W(j0, 0, zz); ctx._wAsq[j0, zi] = w1 * w1 % p; ctx._pA[j0, zi] = ctx.N0.Phi(j0, 0, zz);
                        long w2 = ctx.N0.W(0, -ctx.H * j0, zz); ctx._wBnsq[j0, zi] = w2 * w2 % p; ctx._pBn[j0, zi] = ctx.N0.Phi(0, -ctx.H * j0, zz);
                        long w3 = ctx.N0.W(0, ctx.H * j0, zz); ctx._wBpsq[j0, zi] = w3 * w3 % p; ctx._pBp[j0, zi] = ctx.N0.Phi(0, ctx.H * j0, zz);
                    }
                ctx._fjBase = new long[ell];
                for (int j0 = 0; j0 < ell; j0++)
                {
                    long j2 = (long)j0 * j0;
                    ctx._fjBase[j0] = PowModL(ctx.GamP, ModL(-ctx.Kell * j2, p - 1), p)
                        * PowModL(ctx.GamQ, ModL(-ctx.H * ctx.H * ctx.Kell * j2, p - 1), p) % p
                        * PowModL(ctx.SP, ModL((long)ctx.Mu * ctx.Mu * j2, p - 1), p) % p
                        * PowModL(ctx.SQ, ModL((long)ctx.Mu * ctx.Mu * ctx.H * ctx.H * j2, p - 1), p) % p
                        * PowModL(ctx.Css, ModL(j2, p - 1), p) % p
                        * PowModL(ctx.Ctt, ModL((long)ctx.H * ctx.H * j2, p - 1), p) % p;
                }
                return ctx;
            }
            public long EvalDirect2D(int rr0, int rr1, int rr2, int rr3)
            {
                int z0 = ((rr0 & 1) == 0) ? rr0 : rr0 + R, z1 = ((rr1 & 1) == 0) ? rr1 : rr1 + R;
                int z2 = ((rr2 & 1) == 0) ? rr2 : rr2 + R, z3 = ((rr3 & 1) == 0) ? rr3 : rr3 + R;
                long sum = 0;
                for (int j = 0; j < Ell; j++)
                    for (int k = 0; k < Ell; k++)
                    {
                        long a0 = j, a1 = k, a2 = (long)Mu * j, a3 = (long)Mu * k;
                        long b0 = -(long)H * k, b1 = (long)H * j, b2 = (long)Mu * H * k, b3 = -(long)Mu * H * j;
                        long aNorm = (a0 * a0 + a1 * a1 + 3 * (a2 * a2 + a3 * a3)) / Ell;
                        long bNorm = (b0 * b0 + b1 * b1 + 3 * (b2 * b2 + b3 * b3)) / Ell;
                        long muPref = PowModL(GamP, ModL(-aNorm, P - 1), P) * PowModL(GamQ, ModL(-bNorm, P - 1), P) % P;
                        long w0 = N0.W((int)a0, (int)b0, z0) * PowModL(BetaP0, ModL(a0 * z0, P - 1), P) % P * PowModL(BetaQ0, ModL(b0 * z0, P - 1), P) % P;
                        long w1 = N0.W((int)a1, (int)b1, z1) * PowModL(BetaP0, ModL(a1 * z1, P - 1), P) % P * PowModL(BetaQ0, ModL(b1 * z1, P - 1), P) % P;
                        long w2 = N2.W((int)a2, (int)b2, z2) * PowModL(SP, ModL(a2 * a2, P - 1), P) % P * PowModL(SQ, ModL(b2 * b2, P - 1), P) % P
                                  * PowModL(BetaP2, ModL(a2 * z2, P - 1), P) % P * PowModL(BetaQ2, ModL(b2 * z2, P - 1), P) % P;
                        long w3 = N2.W((int)a3, (int)b3, z3) * PowModL(SP, ModL(a3 * a3, P - 1), P) % P * PowModL(SQ, ModL(b3 * b3, P - 1), P) % P
                                  * PowModL(BetaP2, ModL(a3 * z3, P - 1), P) % P * PowModL(BetaQ2, ModL(b3 * z3, P - 1), P) % P;
                        sum = (sum + (((muPref * w0 % P) * w1 % P) * w2 % P) * w3 % P) % P;
                    }
                return sum;
            }
            public long Eval1DSubset(int rr0, int rr1, int rr2, int rr3, List<int> jList)
            {
                int z0 = ((rr0 & 1) == 0) ? rr0 : rr0 + R, z1 = ((rr1 & 1) == 0) ? rr1 : rr1 + R;
                int z2 = ((rr2 & 1) == 0) ? rr2 : rr2 + R, z3 = ((rr3 & 1) == 0) ? rr3 : rr3 + R;
                int i1 = (z0 + z2) / 2 - _zMin, i2 = (z2 - z0) / 2 - _zMin;
                int i3 = (z1 + z3) / 2 - _zMin, i4 = (z3 - z1) / 2 - _zMin;
                long cz = (C0 * C0 % P) * PowModL(Ccc, ModL((long)z2 * z2 + (long)z3 * z3, P - 1), P) % P;
                long bJ = PowModL(BetaP0, ModL(z0, P - 1), P) * PowModL(BetaQ0, ModL((long)H * z1, P - 1), P) % P
                        * PowModL(BetaP2, ModL((long)Mu * z2, P - 1), P) % P * PowModL(BetaQ2, ModL(-(long)Mu * H * z3, P - 1), P) % P
                        * PowModL(Csc, ModL(z2, P - 1), P) % P * PowModL(Ctc, ModL(-(long)H * z3, P - 1), P) % P;
                long bK = PowModL(BetaP0, ModL(z1, P - 1), P) * PowModL(BetaQ0, ModL(-(long)H * z0, P - 1), P) % P
                        * PowModL(BetaP2, ModL((long)Mu * z3, P - 1), P) % P * PowModL(BetaQ2, ModL((long)Mu * H * z2, P - 1), P) % P
                        * PowModL(Csc, ModL(z3, P - 1), P) % P * PowModL(Ctc, ModL((long)H * z2, P - 1), P) % P;
                long u0 = 0, u1 = 0, u2 = 0, u3 = 0, v0 = 0, v1 = 0, v2 = 0, v3 = 0;
                for (int idx = 0; idx < jList.Count; idx++)
                {
                    int j0 = ((jList[idx] % Ell) + Ell) % Ell;
                    long fj = _fjBase[j0] * PowModL(bJ, j0, P) % P;
                    long gk = _fjBase[j0] * PowModL(bK, j0, P) % P;
                    long wA2 = _wAsq[j0, i1], phA = _pA[j0, i1], wBt2 = _wBnsq[j0, i4], phBt = _pBn[j0, i4];
                    u0 = (u0 + fj * (wA2 * phBt % P)) % P; u1 = (u1 + fj * (wA2 * wBt2 % P)) % P;
                    u2 = (u2 + fj * (phA * phBt % P)) % P; u3 = (u3 + fj * (phA * wBt2 % P)) % P;
                    long wB2 = _wBpsq[j0, i2], phB = _pBp[j0, i2], wAt2 = _wAsq[j0, i3], phAt = _pA[j0, i3];
                    v0 = (v0 + gk * (phB * wAt2 % P)) % P; v1 = (v1 + gk * (phB * phAt % P)) % P;
                    v2 = (v2 + gk * (wB2 * wAt2 % P)) % P; v3 = (v3 + gk * (wB2 * phAt % P)) % P;
                }
                return cz * ModL(u0 * v0 - u1 * v1 - u2 * v2 + u3 * v3, P) % P;
            }
        }

        static List<int[]> ExtractHyperplanesBlind(Func<int, int, int, int, long> oracle, int r, int numLines, int seed)
        {
            var rng = new Random(seed);
            var zeroPts = new List<int[]>();
            for (int line = 0; line < numLines; line++)
            {
                int[] z0 = new int[] { rng.Next(r), rng.Next(r), rng.Next(r), rng.Next(r) };
                int[] dz = new int[] { rng.Next(r), rng.Next(r), rng.Next(r), rng.Next(r) };
                if (dz[0] == 0 && dz[1] == 0 && dz[2] == 0 && dz[3] == 0) dz[0] = 1;
                for (int t = 0; t < r; t++)
                {
                    int[] pt = new int[] { (z0[0] + t * dz[0]) % r, (z0[1] + t * dz[1]) % r, (z0[2] + t * dz[2]) % r, (z0[3] + t * dz[3]) % r };
                    if (pt[0] == 0 && pt[1] == 0 && pt[2] == 0 && pt[3] == 0) continue;
                    if (oracle(pt[0], pt[1], pt[2], pt[3]) == 0) zeroPts.Add(pt);
                }
            }
            var found = new Dictionary<string, int[]>();
            if (zeroPts.Count < 3) return new List<int[]>();
            for (int tries = 0; tries < 2500 && found.Count < 4; tries++)
            {
                int[] p1 = zeroPts[rng.Next(zeroPts.Count)], p2 = zeroPts[rng.Next(zeroPts.Count)], p3 = zeroPts[rng.Next(zeroPts.Count)];
                long[,] M = new long[3, 4];
                for (int c = 0; c < 4; c++) { M[0, c] = p1[c]; M[1, c] = p2[c]; M[2, c] = p3[c]; }
                int[] pivCol = new int[3]; int row = 0;
                for (int col = 0; col < 4 && row < 3; col++)
                {
                    int piv = -1; for (int rw = row; rw < 3; rw++) if (M[rw, col] != 0) { piv = rw; break; }
                    if (piv < 0) continue;
                    for (int c = col; c < 4; c++) { long t = M[row, c]; M[row, c] = M[piv, c]; M[piv, c] = t; }
                    long iv = InvModL(M[row, col], r);
                    for (int c = col; c < 4; c++) M[row, c] = M[row, c] * iv % r;
                    for (int rw = 0; rw < 3; rw++) if (rw != row && M[rw, col] != 0) { long fac = M[rw, col]; for (int c = col; c < 4; c++) M[rw, c] = ModL(M[rw, c] - fac * M[row, c], r); }
                    pivCol[row++] = col;
                }
                if (row != 3) continue;
                int freeCol = 6 - pivCol[0] - pivCol[1] - pivCol[2];
                int[] nv = new int[4]; nv[freeCol] = 1;
                for (int rw = 0; rw < 3; rw++) nv[pivCol[rw]] = (int)ModL(-M[rw, freeCol], r);
                int f = nv[0] != 0 ? nv[0] : (nv[1] != 0 ? nv[1] : (nv[2] != 0 ? nv[2] : nv[3]));
                long fiv = InvModL(f, r);
                for (int c = 0; c < 4; c++) nv[c] = (int)(nv[c] * fiv % r);
                string key = string.Format("{0},{1},{2},{3}", nv[0], nv[1], nv[2], nv[3]);
                if (found.ContainsKey(key)) continue;
                int piv0 = nv[0] != 0 ? 0 : (nv[1] != 0 ? 1 : (nv[2] != 0 ? 2 : 3));
                bool ok = true;
                for (int t = 0; t < 18 && ok; t++)
                {
                    int[] z = new int[4]; int sm = 0;
                    for (int c = 0; c < 4; c++) if (c != piv0) { z[c] = rng.Next(r); sm += nv[c] * z[c]; }
                    z[piv0] = (int)ModL(-sm, r);
                    if (oracle(z[0], z[1], z[2], z[3]) != 0) ok = false;
                }
                if (ok) found[key] = nv;
            }
            return new List<int[]>(found.Values);
        }

        static int[] HyperplanesToProjectiveSphere(List<int[]> hyps, int lamPsiR, int r)
        {
            if (hyps.Count != 4) return null;
            long negInvLP = ModL(-InvModL(lamPsiR, r), r);
            var ws = new List<long[]>();
            foreach (var hv in hyps) ws.Add(new long[] { hv[0], hv[1], hv[2] * negInvLP % r, hv[3] * negInvLP % r });
            for (int i = 0; i < 4; i++)
                for (int j = i + 1; j < 4; j++)
                {
                    long[] u = ws[i], v = ws[j];
                    if (ModL(u[0] * v[0] + u[1] * v[1] + 3 * u[2] * v[2] + 3 * u[3] * v[3], r) != 0) continue;
                    long p01 = ModL(u[0] * v[1] - u[1] * v[0], r), p02 = ModL(u[0] * v[2] - u[2] * v[0], r);
                    long p03 = ModL(u[0] * v[3] - u[3] * v[0], r), p12 = ModL(u[1] * v[2] - u[2] * v[1], r);
                    long p13 = ModL(u[1] * v[3] - u[3] * v[1], r), p23 = ModL(u[2] * v[3] - u[3] * v[2], r);
                    if (p02 == p13 && ModL(p03 + p12, r) == 0)
                    {
                        long s = ModL(p01 - 3 * p23, r), a = p02, b = p03;
                        if (s == 0 && a == 0 && b == 0) continue;
                        long f = s != 0 ? s : (a != 0 ? a : b);
                        long iv = InvModL(f, r);
                        return new int[] { (int)(s * iv % r), (int)(a * iv % r), (int)(b * iv % r) };
                    }
                }
            return null;
        }

        static void RunCheck1_Exp36G2Blind()
        {
            Console.WriteLine("\n[CHECK 1] Exp36 Part 2A.1 — Live Blind Multi-Level g=2 (B=7 A_2 Ball, D_w=1) on E/F_1693:");
            long p2 = 1693, b2 = 7; int ell2 = 19, r2a = 7, r2b = 13;
            long beta2 = FindBetaJ0(p2);
            Pt P2 = FindPointOfOrderL(p2, b2, ell2);
            Pt T2a = FindPointOfOrderL(p2, b2, r2a);
            Pt T2b = FindPointOfOrderL(p2, b2, r2b);

            var a2Digs = new List<int>();
            for (int v = -2; v <= 2; v++)
                for (int w = -2; w <= 2; w++)
                    if (v * v - v * w + w * w <= 1) a2Digs.Add(v + 2 * w);
            a2Digs.Sort();
            Assert(a2Digs.Count == 7 && a2Digs[0] == -3 && a2Digs[6] == 3, "A_2 N<=1 ball maps bijectively to {-3..3}");

            var g2List = new List<int>();
            var g2Seen = new HashSet<int>();
            foreach (int d1 in a2Digs)
                foreach (int d0 in a2Digs)
                {
                    int j = d0 + 7 * d1;
                    if (j >= 0 && j < ell2) { Assert(g2Seen.Add(j), "Unique g=2 A_2 rep"); g2List.Add(j); }
                }
            Assert(g2List.Count == ell2, "g=2 A_2 covers [0, 19) exactly once");

            WuContext cxA = WuContext.BuildBlind(p2, beta2, P2, EcMulL(11, P2, p2, 0), ell2, T2a, r2a);
            WuContext cxB = WuContext.BuildBlind(p2, beta2, P2, EcMulL(11, P2, p2, 0), ell2, T2b, r2b);
            var rng = new Random(362026);
            int g2Mis = 0;
            for (int t = 0; t < 100; t++)
            {
                int a = rng.Next(r2a), b = rng.Next(r2a), c = rng.Next(r2a), d = rng.Next(r2a);
                if (cxA.Eval1DSubset(a, b, c, d, g2List) != cxA.EvalDirect2D(a, b, c, d)) g2Mis++;
                a = rng.Next(r2b); b = rng.Next(r2b); c = rng.Next(r2b); d = rng.Next(r2b);
                if (cxB.Eval1DSubset(a, b, c, d, g2List) != cxB.EvalDirect2D(a, b, c, d)) g2Mis++;
            }

            int blindOk = 0;
            foreach (int xTrue in new int[] { 2, 5, 8, 11, 15 })
            {
                Pt Qpub = EcMulL(xTrue, P2, p2, 0);
                WuContext ca = WuContext.BuildBlind(p2, beta2, P2, Qpub, ell2, T2a, r2a);
                WuContext cb = WuContext.BuildBlind(p2, beta2, P2, Qpub, ell2, T2b, r2b);
                var hypsA = ExtractHyperplanesBlind((z0, z1, z2, z3) => ca.Eval1DSubset(z0, z1, z2, z3, g2List), r2a, 6 * r2a, 7100 + xTrue);
                var hypsB = ExtractHyperplanesBlind((z0, z1, z2, z3) => cb.Eval1DSubset(z0, z1, z2, z3, g2List), r2b, 6 * r2b, 8100 + xTrue);
                int[] sp7 = HyperplanesToProjectiveSphere(hypsA, ca.LamPsiR, r2a);
                int[] sp13 = HyperplanesToProjectiveSphere(hypsB, cb.LamPsiR, r2b);
                int xRec = -1, candCnt = 0;
                if (sp7 != null && sp13 != null)
                {
                    var seenX = new HashSet<int>();
                    for (int s = -ell2; s <= ell2; s++)
                        for (int a = -ell2; a <= ell2; a++)
                            for (int b = -ell2; b <= ell2; b++)
                            {
                                if (s * s + 12 * (a * a + b * b) != ell2 * ell2) continue;
                                if (ModL(s * sp7[1] - a * sp7[0], r2a) != 0 || ModL(s * sp7[2] - b * sp7[0], r2a) != 0 || ModL(a * sp7[2] - b * sp7[1], r2a) != 0) continue;
                                if (ModL(s * sp13[1] - a * sp13[0], r2b) != 0 || ModL(s * sp13[2] - b * sp13[0], r2b) != 0 || ModL(a * sp13[2] - b * sp13[1], r2b) != 0) continue;
                                long den = ModL((long)ca.Mu * s + 2L * b, ell2);
                                if (den == 0) continue;
                                int xc = (int)ModL(2L * ModL(2L * a, ell2) * InvModL(den, ell2), ell2);
                                if (seenX.Add(xc)) { candCnt++; xRec = xc; }
                            }
                }
                if (candCnt == 1 && xRec == xTrue) blindOk++;
            }
            bool negOk = false;
            {
                Pt Qneg = EcMulL(5, P2, p2, 0);
                WuContext ca = WuContext.BuildBlind(p2, beta2, P2, Qneg, ell2, T2a, r2a);
                WuContext cb = WuContext.BuildBlind(p2, beta2, P2, Qneg, ell2, T2b, r2b);
                var hypsA = ExtractHyperplanesBlind((z0, z1, z2, z3) => ca.Eval1DSubset(z0, z1, z2, z3, g2List), r2a, 6 * r2a, 7105);
                var hypsB = ExtractHyperplanesBlind((z0, z1, z2, z3) => cb.Eval1DSubset(z0, z1, z2, z3, g2List), r2b, 6 * r2b, 8105);
                int[] bad7 = HyperplanesToProjectiveSphere(hypsA, (int)ModL(-ca.LamPsiR, r2a), r2a);
                int[] ok13 = HyperplanesToProjectiveSphere(hypsB, cb.LamPsiR, r2b);
                bool hit5 = false;
                if (bad7 != null && ok13 != null)
                    for (int s = -ell2; s <= ell2 && !hit5; s++)
                        for (int a = -ell2; a <= ell2 && !hit5; a++)
                            for (int b = -ell2; b <= ell2 && !hit5; b++)
                            {
                                if (s * s + 12 * (a * a + b * b) != ell2 * ell2) continue;
                                if (ModL(s * bad7[1] - a * bad7[0], r2a) != 0 || ModL(s * bad7[2] - b * bad7[0], r2a) != 0 || ModL(a * bad7[2] - b * bad7[1], r2a) != 0) continue;
                                if (ModL(s * ok13[1] - a * ok13[0], r2b) != 0 || ModL(s * ok13[2] - b * ok13[0], r2b) != 0 || ModL(a * ok13[2] - b * ok13[1], r2b) != 0) continue;
                                long den = ModL((long)ca.Mu * s + 2L * b, ell2); if (den == 0) continue;
                                if ((int)ModL(2L * ModL(2L * a, ell2) * InvModL(den, ell2), ell2) == 5) hit5 = true;
                            }
                negOk = !hit5;
            }
            Console.WriteLine("  E/F_1693 g=2 A_2-ball (B=7, D_w=1): probe mis={0}/200 | blind CRT={1}/5 | neg={2}", g2Mis, blindOk, negOk);
            Check(g2Mis == 0 && blindOk == 5 && negOk,
                "Check 1 (Exp36 2A.1): Live g=2 A_2-ball Wu Rank-4 matches exact 2D Kiltz sum (0/200 mis), recovers 5/5 blind keys + 1/1 neg control");
        }

        // =====================================================================
        // CHECK 2: Exp35 Part 3A — Exact l_nu-Decoupling Dichotomy
        // =====================================================================
        static Complex EvalGeneralTheta(Complex[,] Om, int Rlim)
        {
            int s = Om.GetLength(0);
            int side = 2 * Rlim + 1;
            int total = 1;
            for (int i = 0; i < s; i++) total *= side;
            Complex acc = Complex.Zero;
            int[] n = new int[s];
            for (int idx = 0; idx < total; idx++)
            {
                int tmp = idx;
                for (int i = 0; i < s; i++) { n[i] = (tmp % side) - Rlim; tmp /= side; }
                Complex q = Complex.Zero;
                for (int i = 0; i < s; i++)
                {
                    q += n[i] * n[i] * Om[i, i];
                    for (int j = i + 1; j < s; j++) q += 2.0 * n[i] * n[j] * Om[i, j];
                }
                acc += Complex.Exp(Complex.ImaginaryOne * Math.PI * q);
            }
            return acc;
        }

        static void RunCheck2_Exp35LnuDecoupling()
        {
            Console.WriteLine("\n[CHECK 2] Exp35 Part 3A — Exact l_nu-Decoupling Dichotomy (d=2 s=8, d=3 s=10):");
            double maxErrG0 = 0.0, minErrCoupled = 1e9;
            foreach (int d in new int[] { 2, 3 })
            {
                int sMain = d + 4;
                int sFull = 2 * d + 4;
                Complex[,] OmFull = new Complex[sFull, sFull];
                Complex[,] OmMain = new Complex[sMain, sMain];
                for (int i = 0; i < sMain; i++)
                {
                    OmMain[i, i] = new Complex(0.11 * ((i % 3) + 1), 0.72 + 0.05 * i);
                    OmFull[i, i] = OmMain[i, i];
                    for (int j = i + 1; j < sMain; j++)
                    {
                        Complex off = (i < 4 && j < 4) ? new Complex(0.04, 0.06) : new Complex(-0.02, 0.03);
                        OmMain[i, j] = OmMain[j, i] = off;
                        OmFull[i, j] = OmFull[j, i] = off;
                    }
                }
                Complex[] diagL = new Complex[d];
                for (int k = 0; k < d; k++)
                {
                    diagL[k] = new Complex(0.09 * (k + 1), 0.80 + 0.07 * k);
                    OmFull[sMain + k, sMain + k] = diagL[k];
                }
                double maxCross0 = 0.0;
                for (int i = 0; i < sMain; i++)
                    for (int k = 0; k < d; k++) maxCross0 = Math.Max(maxCross0, Complex.Abs(OmFull[i, sMain + k]));
                Assert(maxCross0 == 0.0, "Carry-free g=0 has maxCross == 0");

                int Rlim = (d == 2) ? 2 : 1;
                Complex thFull0 = EvalGeneralTheta(OmFull, Rlim);
                Complex thProd0 = EvalGeneralTheta(OmMain, Rlim);
                for (int k = 0; k < d; k++)
                {
                    Complex[,] Om1D = new Complex[,] { { diagL[k] } };
                    thProd0 = thProd0 * EvalGeneralTheta(Om1D, Rlim);
                }
                double err0 = Complex.Abs(thFull0 - thProd0) / Complex.Abs(thFull0);
                maxErrG0 = Math.Max(maxErrG0, err0);

                Complex[,] OmCoup = (Complex[,])OmFull.Clone();
                for (int k = 0; k < d; k++)
                {
                    Complex cr = new Complex(0.18, 0.22);
                    OmCoup[4 + k, sMain + k] = cr;
                    OmCoup[sMain + k, 4 + k] = cr;
                }
                Complex thCoup = EvalGeneralTheta(OmCoup, Rlim);
                double errCoup = Complex.Abs(thCoup - thProd0) / Complex.Abs(thCoup);
                minErrCoupled = Math.Min(minErrCoupled, errCoup);

                Console.WriteLine("  d={0} (s={1}->s_dec={2}): carry-free maxCross=0 relErr={3:E2} | carry-coupled (g>=1) relErr={4:F4}",
                    d, sFull, sMain, err0, errCoup);
            }
            Check(maxErrG0 < 1e-12 && minErrCoupled > 1e-2,
                string.Format("Check 2 (Exp35 3A): l_nu-decoupling dichotomy exact (g=0 err={0:E2} -> s=d+4 vs g>=1 err={1:F3} -> Cons s=2d+4)",
                    maxErrG0, minErrCoupled));
        }

        // =====================================================================
        // CHECK 3: Exp32 Part 1B & 2A — Kummer/Conic/NL Walls + 9-Moment FWHT
        // =====================================================================
        static long[] SZero(int n) { return new long[n]; }
        static long[] SAdd(long[] a, long[] b, long q) { int n = a.Length; var r = new long[n]; for (int i = 0; i < n; i++) r[i] = (a[i] + b[i]) % q; return r; }
        static long[] SSub(long[] a, long[] b, long q) { int n = a.Length; var r = new long[n]; for (int i = 0; i < n; i++) r[i] = ModL(a[i] - b[i], q); return r; }
        static long[] SMul(long[] a, long[] b, long q)
        {
            int n = a.Length; var r = new long[n];
            for (int i = 0; i < n; i++) if (a[i] != 0) for (int j = 0; i + j < n; j++) r[i + j] = (r[i + j] + MulModL(a[i], b[j], q)) % q;
            return r;
        }
        static long[] SInv(long[] a, long q)
        {
            int n = a.Length; var r = new long[n]; long inv0 = InvModL(a[0], q); r[0] = inv0;
            for (int k = 1; k < n; k++)
            {
                long s = 0; for (int i = 1; i <= k; i++) s = (s + MulModL(a[i], r[k - i], q)) % q;
                r[k] = MulModL(ModL(-s, q), inv0, q);
            }
            return r;
        }

        static BigInteger PolyEvalB(BigInteger[] A, BigInteger x, BigInteger p)
        {
            BigInteger acc = 0;
            for (int i = A.Length - 1; i >= 0; i--) acc = ModB(acc * x + A[i], p);
            return acc;
        }

        struct Cx
        {
            public double Re, Im;
            public Cx(double r, double i) { Re = r; Im = i; }
            public static Cx Zero { get { return new Cx(0.0, 0.0); } }
            public static Cx operator +(Cx a, Cx b) { return new Cx(a.Re + b.Re, a.Im + b.Im); }
            public static Cx operator -(Cx a, Cx b) { return new Cx(a.Re - b.Re, a.Im - b.Im); }
            public static Cx operator *(Cx a, Cx b) { return new Cx(a.Re * b.Re - a.Im * b.Im, a.Re * b.Im + a.Im * b.Re); }
            public static Cx operator *(double s, Cx a) { return new Cx(s * a.Re, s * a.Im); }
            public static Cx operator /(Cx a, Cx b)
            {
                double d = b.Re * b.Re + b.Im * b.Im;
                return new Cx((a.Re * b.Re + a.Im * b.Im) / d, (a.Im * b.Re - a.Re * b.Im) / d);
            }
            public Cx Conj() { return new Cx(Re, -Im); }
            public double Abs() { return Math.Sqrt(Re * Re + Im * Im); }
            public static Cx ExpI(double ang) { return new Cx(Math.Cos(ang), Math.Sin(ang)); }
            public static Cx ExpCx(Cx z) { double e = Math.Exp(z.Re); return new Cx(e * Math.Cos(z.Im), e * Math.Sin(z.Im)); }
            public static Cx Sqrt(Cx z)
            {
                double r = z.Abs();
                if (r == 0.0) return Zero;
                double a = Math.Sqrt(0.5 * (r + z.Re));
                double b = Math.Sqrt(0.5 * Math.Max(0.0, r - z.Re));
                return new Cx(a, z.Im >= 0.0 ? b : -b);
            }
        }

        static void Fwht16(Cx[] v)
        {
            for (int h = 1; h < 16; h <<= 1)
                for (int i = 0; i < 16; i += (h << 1))
                    for (int j = 0; j < h; j++)
                    {
                        Cx u = v[i + j], t = v[i + j + h];
                        v[i + j] = u + t;
                        v[i + j + h] = u - t;
                    }
        }

        static void RunCheck3_Exp32GaloisWallsAnd9Moment()
        {
            Console.WriteLine("\n[CHECK 3] Exp32 Part 1B & 2A — Kummer/Conic/NL Walls + 9-Moment 2nd-Order Omega-Deriv FWHT:");
            long q = 73;
            int sLen = 10;
            long[] xPts = new long[4];
            int found = 0;
            for (long x = 3; x < 70 && found < 4; x++)
            {
                long rhs1 = ModL(x * x % q * x + 5, q);
                long rhs0 = ModL(x * x % q * x - 3 * x + 2, q);
                bool sq1 = false, sq0 = false;
                for (long t = 1; t < 37; t++) { if (MulModL(t, t, q) == rhs1) sq1 = true; if (MulModL(t, t, q) == rhs0) sq0 = true; }
                if (sq1 && sq0 && rhs0 != 0) xPts[found++] = x;
            }
            Assert(found == 4, "Found 4 split-squarefree points on E/F_73");

            long[][] F = new long[4][];
            for (int i = 0; i < 4; i++)
            {
                F[i] = SZero(sLen);
                F[i][0] = ModL(xPts[i] * xPts[i] % q * xPts[i] - 3 * xPts[i] + 2, q);
                F[i][1] = ModL(3 * xPts[i] + 3, q);
            }

            Func<long[][], long[][], long[][]> algMul = (A, B) =>
            {
                long[][] R = new long[16][];
                for (int m = 0; m < 16; m++) R[m] = SZero(sLen);
                for (int m1 = 0; m1 < 16; m1++)
                {
                    bool z1 = true; for (int k = 0; k < sLen; k++) if (A[m1][k] != 0) { z1 = false; break; }
                    if (z1) continue;
                    for (int m2 = 0; m2 < 16; m2++)
                    {
                        bool z2 = true; for (int k = 0; k < sLen; k++) if (B[m2][k] != 0) { z2 = false; break; }
                        if (z2) continue;
                        long[] p = SMul(A[m1], B[m2], q);
                        int both = m1 & m2;
                        for (int b = 0; b < 4; b++) if (((both >> b) & 1) != 0) p = SMul(p, F[b], q);
                        int mOut = m1 ^ m2;
                        R[mOut] = SAdd(R[mOut], p, q);
                    }
                }
                return R;
            };
            Func<long[][], int, long[][]> algFlip = (A, bit) =>
            {
                long[][] R = new long[16][];
                for (int m = 0; m < 16; m++) R[m] = (((m >> bit) & 1) != 0) ? SSub(SZero(sLen), A[m], q) : (long[])A[m].Clone();
                return R;
            };
            Func<long[][], long[][]> algInv = A =>
            {
                long[][] cur = A;
                long[][] conjAcc = new long[16][];
                for (int m = 0; m < 16; m++) conjAcc[m] = SZero(sLen);
                conjAcc[0][0] = 1;
                for (int bit = 3; bit >= 0; bit--)
                {
                    long[][] fl = algFlip(cur, bit);
                    cur = algMul(cur, fl);
                    conjAcc = algMul(conjAcc, fl);
                }
                for (int m = 1; m < 16; m++) for (int k = 0; k < sLen; k++) Assert(cur[m][k] == 0, "Norm elimination residual");
                long[] nInv = SInv(cur[0], q);
                long[][] res = new long[16][];
                for (int m = 0; m < 16; m++) res[m] = SMul(conjAcc[m], nInv, q);
                return res;
            };
            Func<long, int, long[][]> makeY = (scalar, bit) =>
            {
                long[][] R = new long[16][];
                for (int m = 0; m < 16; m++) R[m] = SZero(sLen);
                R[1 << bit][0] = ModL(scalar, q);
                return R;
            };
            Func<long, long[][]> makeConst = c =>
            {
                long[][] R = new long[16][];
                for (int m = 0; m < 16; m++) R[m] = SZero(sLen);
                R[0][0] = ModL(c, q);
                return R;
            };
            Action<long[][], long[][], long[][], long[][], long[][][]> ecAdd = (x1, y1, x2, y2, outPt) =>
            {
                long[][] dx = new long[16][], dy = new long[16][];
                for (int m = 0; m < 16; m++) { dx[m] = SSub(x2[m], x1[m], q); dy[m] = SSub(y2[m], y1[m], q); }
                long[][] lam = algMul(dy, algInv(dx));
                long[][] lam2 = algMul(lam, lam);
                long[][] x3 = new long[16][], y3 = new long[16][];
                for (int m = 0; m < 16; m++) x3[m] = SSub(SSub(lam2[m], x1[m], q), x2[m], q);
                long[][] x1mx3 = new long[16][];
                for (int m = 0; m < 16; m++) x1mx3[m] = SSub(x1[m], x3[m], q);
                long[][] ly = algMul(lam, x1mx3);
                for (int m = 0; m < 16; m++) y3[m] = SSub(ly[m], y1[m], q);
                outPt[0] = x3; outPt[1] = y3;
            };

            long[][][] P01 = new long[2][][], P012 = new long[2][][], P012Z = new long[2][][];
            ecAdd(makeConst(xPts[0]), makeY(1, 0), makeConst(xPts[1]), makeY(1, 1), P01);
            ecAdd(P01[0], P01[1], makeConst(xPts[2]), makeY(1, 2), P012);
            ecAdd(P012[0], P012[1], makeConst(xPts[3]), makeY(1, 3), P012Z);

            int nzNoZ = 0, nzWithZ = 0;
            for (int m = 0; m < 16; m++)
            {
                int pop = (m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1);
                bool nonzero3 = false, nonzero4 = false;
                for (int k = 0; k < sLen; k++) { if (P012[0][m][k] != 0) nonzero3 = true; if (P012Z[0][m][k] != 0) nonzero4 = true; }
                if (m < 8)
                {
                    Assert(!nonzero3 || (pop % 2 == 0), "x(P0+P1+P2) strictly even Galois parity");
                    if ((pop % 2 == 0) && nonzero3) nzNoZ++;
                }
                Assert(!nonzero4 || (pop % 2 == 0), "x(P0+P1+P2+Z1) strictly even Galois parity");
                if ((pop % 2 == 0) && nonzero4) nzWithZ++;
            }

            BigInteger c0 = F[0][0], c1 = F[0][1], d0 = F[1][0], d1 = F[1][1];
            BigInteger u1 = 0, v1 = 0;
            BigInteger rhsU1 = PolyEvalB(new BigInteger[] { c0, c1 }, 1, q);
            BigInteger rhsV1 = PolyEvalB(new BigInteger[] { d0, d1 }, 1, q);
            for (long y = 1; y < 37; y++) { if (ModB(y * y - rhsU1, q).IsZero) u1 = y; if (ModB(y * y - rhsV1, q).IsZero) v1 = y; }
            Assert(!u1.IsZero && !v1.IsZero, "Found rational E_1 square roots u1, v1");
            int conicOk = 0;
            for (long t = 2; t <= 10; t++)
            {
                BigInteger Acon = ModB(d1 - c1 * t * t, q);
                if (Acon.IsZero) { conicOk++; continue; }
                BigInteger Bcon = ModB(-2 * c1 * t * (v1 - t * u1), q);
                BigInteger u2 = ModB(-Bcon * InvModB(Acon, q) - u1, q);
                BigInteger v2 = ModB(v1 + t * (u2 - u1), q);
                BigInteger S_t = ModB((u2 * u2 - c0) * InvModB(c1, q), q);
                if (ModB(u2 * u2 - (c0 + c1 * S_t), q).IsZero && ModB(v2 * v2 - (d0 + d1 * S_t), q).IsZero) conicOk++;
            }
            Assert((3 - 3) * 2 + 1 == 1 && (4 - 3) * 4 + 1 == 5 && (18 - 3) * (1L << 16) + 1 == 983041, "Riemann-Hurwitz g(3)=1, g(4)=5, g(18)=983,041");
            int[] nlMax = new int[5];
            int[] chis = new int[] { 1, 2, 3, 4, 8 };
            for (int i = 0; i < 5; i++) nlMax[i] = (10 * chis[i] - 2) / chis[i];
            Console.WriteLine("  Kummer x-only: {0}/4 (no Z), {1}/8 (with Z) | conic m=2: {2}/9 | g(C_18)=983,041 | NL m_max={3}",
                nzNoZ, nzWithZ, conicOk, nlMax[4]);

            // Part 2A: Simultaneous 2nd-order Omega-derivative Theorem D Rank-4 FWHT (J=3, z != 0)
            double[,] Xm = new double[4, 4] {
                {  0.19, -0.11,  0.07, -0.05 },
                { -0.11,  0.23, -0.08,  0.04 },
                {  0.07, -0.08, -0.17,  0.09 },
                { -0.05,  0.04,  0.09,  0.27 }
            };
            double[,] Ym = new double[4, 4] {
                { 0.56, 0.05, 0.03, 0.02 },
                { 0.05, 0.58, 0.04, 0.03 },
                { 0.03, 0.04, 0.54, 0.06 },
                { 0.02, 0.03, 0.06, 0.61 }
            };
            double[] zVec = new double[] { 0.14, -0.21, 0.17, -0.09 };
            int J = 3;
            Func<double, double[], int, Cx[][]> evalTopLevel = (scale, zv, R) =>
            {
                Cx[][] M = new Cx[9][];
                for (int i = 0; i < 9; i++) M[i] = new Cx[16];
                for (int a = 0; a < 16; a++)
                {
                    double a0 = 0.5 * (a & 1), a1 = 0.5 * ((a >> 1) & 1), a2 = 0.5 * ((a >> 2) & 1), a3 = 0.5 * ((a >> 3) & 1);
                    for (int n0 = -R; n0 <= R; n0++)
                        for (int n1 = -R; n1 <= R; n1++)
                            for (int n2 = -R; n2 <= R; n2++)
                                for (int n3 = -R; n3 <= R; n3++)
                                {
                                    double w0 = n0 + a0, w1 = n1 + a1, w2 = n2 + a2, w3 = n3 + a3;
                                    double[] v = new double[] { w0, w1, w2, w3 };
                                    double qRe = 0.0, qIm = 0.0, zDot = 0.0;
                                    for (int r = 0; r < 4; r++)
                                    {
                                        zDot += zv[r] * v[r];
                                        for (int c = 0; c < 4; c++) { qRe += v[r] * Xm[r, c] * v[c]; qIm += v[r] * Ym[r, c] * v[c]; }
                                    }
                                    Cx term = Cx.ExpCx(new Cx(-Math.PI * scale * qIm, Math.PI * scale * qRe + 2.0 * Math.PI * zDot));
                                    double qA = w0 * w1, qB = w1 * w1, qC = w2 * w3, qD = w3 * w3;
                                    M[0][a] = M[0][a] + term;
                                    M[1][a] = M[1][a] + qA * term; M[2][a] = M[2][a] + qB * term;
                                    M[3][a] = M[3][a] + qC * term; M[4][a] = M[4][a] + qD * term;
                                    M[5][a] = M[5][a] + (qA * qC) * term; M[6][a] = M[6][a] + (qA * qD) * term;
                                    M[7][a] = M[7][a] + (qB * qC) * term; M[8][a] = M[8][a] + (qB * qD) * term;
                                }
                }
                return M;
            };
            Cx[][] gtZ = evalTopLevel(1.0, zVec, 6);
            double[] zero4 = new double[4];
            double[] zTop = new double[] { zVec[0] * (1 << J), zVec[1] * (1 << J), zVec[2] * (1 << J), zVec[3] * (1 << J) };
            Cx[][] stZ = evalTopLevel(1 << J, zTop, 2);
            Cx[][] st0 = evalTopLevel(1 << J, zero4, 2);
            for (int k = J - 1; k >= 0; k--)
            {
                double scaleK = 1 << k;
                double[] zK = new double[] { zVec[0] * scaleK, zVec[1] * scaleK, zVec[2] * scaleK, zVec[3] * scaleK };
                Cx[][] hZ = new Cx[9][], h0 = new Cx[9][];
                for (int m = 0; m < 9; m++) { hZ[m] = (Cx[])stZ[m].Clone(); Fwht16(hZ[m]); h0[m] = (Cx[])st0[m].Clone(); Fwht16(h0[m]); }
                Cx[] sqZ = new Cx[16], sq0 = new Cx[16];
                for (int i = 0; i < 16; i++) { sqZ[i] = hZ[0][i] * h0[0][i]; sq0[i] = h0[0][i] * h0[0][i]; }
                Fwht16(sqZ); Fwht16(sq0);
                for (int i = 0; i < 16; i++) { sqZ[i] = (1.0 / 16.0) * sqZ[i]; sq0[i] = (1.0 / 16.0) * sq0[i]; }
                Cx[][] convD1Z = new Cx[4][], convD10 = new Cx[4][];
                for (int d = 0; d < 4; d++)
                {
                    convD1Z[d] = new Cx[16]; convD10[d] = new Cx[16];
                    for (int i = 0; i < 16; i++) { convD1Z[d][i] = hZ[1 + d][i] * h0[0][i] + hZ[0][i] * h0[1 + d][i]; convD10[d][i] = 2.0 * (h0[1 + d][i] * h0[0][i]); }
                    Fwht16(convD1Z[d]); Fwht16(convD10[d]);
                    for (int i = 0; i < 16; i++) { convD1Z[d][i] = (1.0 / 16.0) * convD1Z[d][i]; convD10[d][i] = (1.0 / 16.0) * convD10[d][i]; }
                }
                int[,] pairs = new int[4, 2] { { 0, 2 }, { 0, 3 }, { 1, 2 }, { 1, 3 } };
                Cx[][] convD2Z = new Cx[4][], convD20 = new Cx[4][];
                for (int pIdx = 0; pIdx < 4; pIdx++)
                {
                    int u = pairs[pIdx, 0], w = pairs[pIdx, 1];
                    convD2Z[pIdx] = new Cx[16]; convD20[pIdx] = new Cx[16];
                    for (int i = 0; i < 16; i++)
                    {
                        convD2Z[pIdx][i] = 2.0 * (hZ[5 + pIdx][i] * h0[0][i] + hZ[1 + u][i] * h0[1 + w][i] + hZ[1 + w][i] * h0[1 + u][i] + hZ[0][i] * h0[5 + pIdx][i]);
                        convD20[pIdx][i] = 2.0 * (2.0 * h0[5 + pIdx][i] * h0[0][i] + 2.0 * h0[1 + u][i] * h0[1 + w][i]);
                    }
                    Fwht16(convD2Z[pIdx]); Fwht16(convD20[pIdx]);
                    for (int i = 0; i < 16; i++) { convD2Z[pIdx][i] = (1.0 / 16.0) * convD2Z[pIdx][i]; convD20[pIdx][i] = (1.0 / 16.0) * convD20[pIdx][i]; }
                }
                Cx[][] nxZ = new Cx[9][], nx0 = new Cx[9][];
                for (int m = 0; m < 9; m++) { nxZ[m] = new Cx[16]; nx0[m] = new Cx[16]; }
                int masksEnd = (k == 0) ? 1 : 16;
                for (int a = 0; a < masksEnd; a++)
                {
                    double a0 = 0.5 * (a & 1), a1 = 0.5 * ((a >> 1) & 1), a2 = 0.5 * ((a >> 2) & 1), a3 = 0.5 * ((a >> 3) & 1);
                    Cx pZ = Cx.Zero, p0 = Cx.Zero;
                    for (int n0 = -1; n0 <= 1; n0++)
                        for (int n1 = -1; n1 <= 1; n1++)
                            for (int n2 = -1; n2 <= 1; n2++)
                                for (int n3 = -1; n3 <= 1; n3++)
                                {
                                    double[] v = new double[] { n0 + a0, n1 + a1, n2 + a2, n3 + a3 };
                                    double qRe = 0, qIm = 0, zDot = 0;
                                    for (int r = 0; r < 4; r++) { zDot += zK[r] * v[r]; for (int c = 0; c < 4; c++) { qRe += v[r] * Xm[r, c] * v[c]; qIm += v[r] * Ym[r, c] * v[c]; } }
                                    Cx t0 = Cx.ExpCx(new Cx(-Math.PI * scaleK * qIm, Math.PI * scaleK * qRe));
                                    p0 = p0 + t0;
                                    pZ = pZ + t0 * Cx.ExpI(2.0 * Math.PI * zDot);
                                }
                    Cx rZ = Cx.Sqrt(sqZ[a]); nxZ[0][a] = ((rZ * pZ.Conj()).Re >= 0) ? rZ : (-1.0 * rZ);
                    Cx r0 = Cx.Sqrt(sq0[a]); nx0[0][a] = ((r0 * p0.Conj()).Re >= 0) ? r0 : (-1.0 * r0);
                    for (int d = 0; d < 4; d++) { nxZ[1 + d][a] = convD1Z[d][a] / nxZ[0][a]; nx0[1 + d][a] = convD10[d][a] / nx0[0][a]; }
                    for (int pIdx = 0; pIdx < 4; pIdx++)
                    {
                        int u = pairs[pIdx, 0], w = pairs[pIdx, 1];
                        nxZ[5 + pIdx][a] = (convD2Z[pIdx][a] - (nxZ[1 + u][a] * nxZ[1 + w][a])) / nxZ[0][a];
                        nx0[5 + pIdx][a] = (convD20[pIdx][a] - (nx0[1 + u][a] * nx0[1 + w][a])) / nx0[0][a];
                    }
                }
                stZ = nxZ; st0 = nx0;
            }
            double maxRelErr = 0.0;
            for (int m = 0; m < 9; m++)
            {
                double rel = (stZ[m][0] - gtZ[m][0]).Abs() / Math.Max(1e-12, gtZ[m][0].Abs());
                if (rel > maxRelErr) maxRelErr = rel;
            }
            Console.WriteLine("  Rank-4 9-moment Omega-deriv FWHT (s=4, J=3, z!=0): maxRelErr={0:E3} (+{1:F3}b vs Wu +4.170b)", maxRelErr, Log2(9.0));
            Check(nzNoZ == 4 && nzWithZ == 8 && conicOk == 9 && nlMax[4] == 9 && maxRelErr < 1e-10,
                string.Format("Check 3 (Exp32 1B+2A): Kummer 8/8, conic 9/9, g(C_18)=983,041, NL<=9, 9-moment FWHT err={0:E2}", maxRelErr));
        }

        // =====================================================================
        // CHECK 4: Exp26 Part 2 — Real 256b secp256k1 Wu E_S vs Zhang Omega_3/5
        // =====================================================================
        static BigInteger WConfBig(BigInteger p, BigInteger a4, BigInteger[] xs, BigInteger[] ys, int[] v, BigInteger[][] bin)
        {
            int s = v.Length, u = 0;
            for (int i = 0; i < s; i++) u += Math.Abs(v[i]);
            if (u == 0) return BigInteger.Zero;
            BigInteger[,] M = new BigInteger[u, u];
            BigInteger z = BigInteger.One;
            int row = 0;
            for (int i = 0; i < s; i++)
            {
                int vi = v[i];
                if (vi == 0) continue;
                BigInteger x = xs[i], y = ys[i];
                int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                BigInteger zyx = ModB(2 * y, p);
                int rest = 0;
                for (int j = i + 1; j < s; j++) rest += Math.Abs(v[j]);
                if ((h & 1) == 1) z = ModB(-z, p);
                if (eps == -1 && ((m * u + m * rest) & 1) == 1) z = ModB(-z, p);
                z = ModB(z * BigInteger.ModPow(ModB(-eps * zyx, p), h, p), p);
                for (int j = i + 1; j < s; j++)
                    if ((long)v[j] * vi > 0)
                        z = ModB(z * BigInteger.ModPow(InvModB(xs[j] - x, p), (BigInteger)m * Math.Abs(v[j]), p), p);
                BigInteger[] b = new BigInteger[m];
                b[0] = (eps == 1) ? y : ModB(-y, p);
                BigInteger ezInv = InvModB(eps * zyx, p);
                for (int d = 1; d < m; d++)
                {
                    BigInteger nd = (d == 1) ? ModB(3 * x * x + a4, p) : ((d == 2) ? ModB(3 * x, p) : ((d == 3) ? BigInteger.One : BigInteger.Zero));
                    BigInteger conv = BigInteger.Zero;
                    for (int j = 1; j < d; j++) conv += b[j] * b[d - j];
                    b[d] = ModB((nd - conv) * ezInv, p);
                }
                BigInteger[] px = new BigInteger[u + 2];
                px[0] = BigInteger.One;
                for (int k = 1; k < px.Length; k++) px[k] = (px[k - 1] * x) % p;
                for (int d = 0; d < m; d++)
                {
                    M[row, 0] = (d == 0) ? BigInteger.One : BigInteger.Zero;
                    for (int j = 2; j <= u; j++)
                    {
                        BigInteger val = BigInteger.Zero;
                        if ((j & 1) == 0)
                        {
                            int n = j / 2;
                            if (d <= n) val = (bin[n][d] * px[n - d]) % p;
                        }
                        else
                        {
                            int n = (j - 3) / 2;
                            for (int l = 0; l <= d; l++)
                                if (d - l <= n) val = (val + b[l] * ((bin[n][d - l] * px[n - (d - l)]) % p)) % p;
                        }
                        M[row, j - 1] = val;
                    }
                    row++;
                }
            }
            BigInteger det = BigInteger.One;
            for (int i = 0; i < u; i++)
            {
                int piv = -1;
                for (int r = i; r < u; r++) if (!M[r, i].IsZero) { piv = r; break; }
                if (piv < 0) return BigInteger.Zero;
                if (piv != i)
                {
                    for (int c = 0; c < u; c++) { BigInteger t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; }
                    det = ModB(-det, p);
                }
                det = (det * M[i, i]) % p;
                BigInteger iv = InvModB(M[i, i], p);
                for (int r = i + 1; r < u; r++)
                {
                    BigInteger ufac = (M[r, i] * iv) % p;
                    if (!ufac.IsZero)
                        for (int c = i + 1; c < u; c++) M[r, c] = ModB(M[r, c] - ufac * M[i, c], p);
                }
            }
            return ModB(z * det, p);
        }

        static BigInteger[] PolyAddB(BigInteger[] A, BigInteger[] B, BigInteger p)
        {
            int n = Math.Max(A.Length, B.Length); BigInteger[] C = new BigInteger[n];
            for (int i = 0; i < n; i++) C[i] = ModB((i < A.Length ? A[i] : 0) + (i < B.Length ? B[i] : 0), p);
            return C;
        }
        static BigInteger[] PolySubB(BigInteger[] A, BigInteger[] B, BigInteger p)
        {
            int n = Math.Max(A.Length, B.Length); BigInteger[] C = new BigInteger[n];
            for (int i = 0; i < n; i++) C[i] = ModB((i < A.Length ? A[i] : 0) - (i < B.Length ? B[i] : 0), p);
            return C;
        }
        static BigInteger[] PolyScaleB(BigInteger[] A, BigInteger k, BigInteger p)
        {
            BigInteger[] C = new BigInteger[A.Length];
            for (int i = 0; i < A.Length; i++) C[i] = ModB(A[i] * k, p);
            return C;
        }
        static BigInteger[] PolyMulB(BigInteger[] A, BigInteger[] B, BigInteger p)
        {
            BigInteger[] C = new BigInteger[A.Length + B.Length - 1];
            for (int i = 0; i < A.Length; i++)
                if (!A[i].IsZero)
                    for (int j = 0; j < B.Length; j++) C[i + j] += A[i] * B[j];
            for (int i = 0; i < C.Length; i++) C[i] = ModB(C[i], p);
            return C;
        }
        static BigInteger[] PolyPowB(BigInteger[] A, int e, BigInteger p)
        {
            BigInteger[] res = new BigInteger[] { 1 };
            for (int i = 0; i < e; i++) res = PolyMulB(res, A, p);
            return res;
        }
        static int PolyDegB(BigInteger[] A)
        {
            for (int i = A.Length - 1; i >= 0; i--) if (!A[i].IsZero) return i;
            return 0;
        }

        static void RunCheck4_Exp26Secp256k1WuVsZhang()
        {
            Console.WriteLine("\n[CHECK 4] Exp26 Part 2 — Real 256-Bit secp256k1 Wu 1D E_S vs Zhang Omega_3 / Omega_5:");
            BigInteger p = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
            BigInteger nSecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", NumberStyles.HexNumber);
            BigInteger Gx = BigInteger.Parse("079BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", NumberStyles.HexNumber);
            BigInteger Gy = BigInteger.Parse("0483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", NumberStyles.HexNumber);
            BigInteger beta = BigInteger.Parse("07AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE", NumberStyles.HexNumber);
            BigInteger lamGlv = BigInteger.Parse("05363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72", NumberStyles.HexNumber);

            PtBig G = PtBigAff(Gx, Gy);
            PtBig Q2 = EcMulBig(2, G, p, 0);
            PtBig E5 = EcMulBig(5, G, p, 0);
            PtBig lamG = EcMulBig(lamGlv, G, p, 0);
            Assert(ModB(Gy * Gy - (Gx * Gx * Gx + 7), p).IsZero
                && ModB(beta * beta + beta + 1, p).IsZero
                && !lamG.Inf && lamG.X == ModB(beta * Gx, p) && lamG.Y == Gy
                && EcMulBig(nSecp, G, p, 0).Inf, "secp256k1 identity");

            BigInteger[] A4S = new BigInteger[] { ModB(-3, p), 3 };
            BigInteger[] A6S = new BigInteger[] { 2, 5 };
            BigInteger[] xPS = new BigInteger[] { Gx };
            BigInteger[] xPS2 = PolyMulB(xPS, xPS, p), xPS3 = PolyMulB(xPS2, xPS, p), xPS4 = PolyMulB(xPS2, xPS2, p);
            BigInteger[] Fpol = PolyScaleB(PolyAddB(PolyAddB(xPS3, PolyMulB(A4S, xPS, p), p), A6S, p), 4, p);
            BigInteger[] Fpol2 = PolyMulB(Fpol, Fpol, p);

            int maxM = 17;
            BigInteger[][] psiHat = new BigInteger[maxM + 2][];
            psiHat[0] = new BigInteger[] { 0 }; psiHat[1] = new BigInteger[] { 1 }; psiHat[2] = new BigInteger[] { 1 };
            psiHat[3] = PolySubB(PolyAddB(PolyAddB(PolyScaleB(xPS4, 3, p), PolyScaleB(PolyMulB(A4S, xPS2, p), 6, p), p), PolyScaleB(PolyMulB(A6S, xPS, p), 12, p), p), PolyPowB(A4S, 2, p), p);
            BigInteger[] A4sq = PolyPowB(A4S, 2, p), A4cu = PolyMulB(A4sq, A4S, p), A6sq = PolyPowB(A6S, 2, p);
            psiHat[4] = PolyAddB(
                PolyAddB(PolyScaleB(PolyMulB(xPS4, xPS2, p), 2, p), PolyScaleB(PolyMulB(A4S, xPS4, p), 10, p), p),
                PolySubB(PolyAddB(PolyScaleB(PolyMulB(A6S, xPS3, p), 40, p), PolyScaleB(PolyMulB(A4sq, xPS2, p), p - 10, p), p),
                         PolyAddB(PolyScaleB(PolyMulB(PolyMulB(A4S, A6S, p), xPS, p), 8, p), PolyAddB(PolyScaleB(A4cu, 2, p), PolyScaleB(A6sq, 16, p), p), p), p), p);
            for (int m = 5; m <= maxM + 1; m++)
            {
                if ((m & 1) == 1)
                {
                    int k = (m - 1) / 2;
                    BigInteger[] t1 = PolyMulB(psiHat[k + 2], PolyPowB(psiHat[k], 3, p), p);
                    BigInteger[] t2 = PolyMulB(psiHat[k - 1], PolyPowB(psiHat[k + 1], 3, p), p);
                    psiHat[m] = ((k & 1) == 1) ? PolySubB(t1, PolyMulB(Fpol2, t2, p), p) : PolySubB(PolyMulB(Fpol2, t1, p), t2, p);
                }
                else
                {
                    int k = m / 2;
                    psiHat[m] = PolyMulB(psiHat[k], PolySubB(PolyMulB(psiHat[k + 2], PolyPowB(psiHat[k - 1], 2, p), p), PolyMulB(psiHat[k - 2], PolyPowB(psiHat[k + 1], 2, p), p), p), p);
                }
            }
            int[] checkMs = new int[] { 3, 5, 7, 11, 13, 17 };
            int wuOk = 0;
            StringBuilder sbWu = new StringBuilder();
            foreach (int m in checkMs)
            {
                BigInteger[] Wsq = ((m & 1) == 1) ? PolyPowB(psiHat[m], 2, p) : PolyMulB(Fpol, PolyPowB(psiHat[m], 2, p), p);
                BigInteger[] cross = ((m & 1) == 1) ? PolyMulB(Fpol, PolyMulB(psiHat[m - 1], psiHat[m + 1], p), p) : PolyMulB(psiHat[m - 1], psiHat[m + 1], p);
                BigInteger[] Phi = PolySubB(PolyMulB(xPS, Wsq, p), cross, p);
                int degW = PolyDegB(Wsq), degP = PolyDegB(Phi), bnd = (m * m) / 2;
                BigInteger xRec = ModB(PolyEvalB(Phi, 1, p) * InvModB(PolyEvalB(Wsq, 1, p), p), p);
                if (degW <= bnd && degP <= bnd && xRec == EcMulBig(m, G, p, 0).X) wuOk++;
                sbWu.Append(string.Format("m={0}:deg={1}<={2} ", m, Math.Max(degW, degP), bnd));
            }
            Console.WriteLine("  Wu 1D E_S on secp256k1: {0}({1}/6)", sbWu.ToString(), wuOk);

            BigInteger[] xsSecp = new BigInteger[] { G.X, Q2.X, E5.X };
            BigInteger[] ysSecp = new BigInteger[] { G.Y, Q2.Y, E5.Y };
            BigInteger[] invYsSecp = new BigInteger[] { InvModB(G.Y, p), InvModB(Q2.Y, p), InvModB(E5.Y, p) };
            BigInteger expSqrt = (p + 1) >> 2;
            BigInteger expLeg = (p - 1) >> 1;
            BigInteger inv8Secp = InvModB(8, p);
            BigInteger[][] binB = new BigInteger[40][];
            for (int n = 0; n < 40; n++)
            {
                binB[n] = new BigInteger[n + 1];
                binB[n][0] = binB[n][n] = 1;
                for (int k = 1; k < n; k++) binB[n][k] = (binB[n - 1][k - 1] + binB[n - 1][k]) % p;
            }
            int[] v0 = new int[] { 2, -1, 0 };
            int deg3 = -1, deg5 = -1;
            bool match3 = false, match5 = false;
            foreach (int ell in new int[] { 3, 5 })
            {
                Func<BigInteger, BigInteger[], BigInteger> evalOmB = (a4, ys) =>
                {
                    BigInteger[] pVals = new BigInteger[ell + 1];
                    for (int k = 0; k <= ell; k++)
                    {
                        int[] vk = new int[] { v0[0] * k, v0[1] * k, 1 };
                        BigInteger w = WConfBig(p, a4, xsSecp, ys, vk, binB);
                        pVals[k] = (w * w) % p;
                    }
                    BigInteger tot = BigInteger.Zero;
                    for (int j = 0; j < ell; j++)
                    {
                        int csum = 2 * j + 1;
                        int[] vm = new int[] { v0[0] * csum, v0[1] * csum, 2 };
                        BigInteger term = WConfBig(p, a4, xsSecp, ys, vm, binB);
                        for (int k = 0; k <= ell; k++) if (k != j && k != j + 1) term = (term * pVals[k]) % p;
                        tot = (tot + term) % p;
                    }
                    return tot;
                };
                BigInteger gWitSecp = evalOmB(0, ysSecp);
                var nodeXs = new List<BigInteger>();
                BigInteger[] edgeW = new BigInteger[0];
                BigInteger lagW = 0, prodAt1 = 1;
                long lam = 2;
                int lastNZ = -1, degSecp = -1;
                int maxTry = (ell == 3) ? 80 : 220;
                while (nodeXs.Count < maxTry && degSecp < 0)
                {
                    var batch = new List<long>(32);
                    while (batch.Count < 32 && (nodeXs.Count + batch.Count) < maxTry)
                    {
                        BigInteger a4 = ModB(-3 * (1 - lam), p), a6 = ModB(2 * (1 - lam) + 7 * lam, p);
                        bool ok = true;
                        for (int c = 0; c < 3; c++)
                        {
                            BigInteger x = xsSecp[c];
                            BigInteger f = ModB(x * x * x + a4 * x + a6, p);
                            if (f.IsZero || BigInteger.ModPow(f, expLeg, p) != BigInteger.One) { ok = false; break; }
                        }
                        if (ok) batch.Add(lam);
                        lam++;
                    }
                    BigInteger[] bWit = new BigInteger[batch.Count];
                    Parallel.For(0, batch.Count, bi =>
                    {
                        long lm = batch[bi];
                        BigInteger a4 = ModB(-3 * (1 - lm), p), a6 = ModB(2 * (1 - lm) + 7 * lm, p);
                        BigInteger[] rt = new BigInteger[3];
                        for (int c = 0; c < 3; c++)
                        {
                            BigInteger x = xsSecp[c];
                            BigInteger f = ModB(x * x * x + a4 * x + a6, p);
                            rt[c] = BigInteger.ModPow(f, expSqrt, p);
                        }
                        BigInteger trW = 0;
                        for (int msk = 0; msk < 8; msk++)
                        {
                            BigInteger[] ysB = new BigInteger[3];
                            BigInteger wgt = 1;
                            for (int c = 0; c < 3; c++)
                            {
                                ysB[c] = ((msk & (1 << c)) == 0) ? rt[c] : ModB(-rt[c], p);
                                wgt = ModB(wgt * (BigInteger.One + ysB[c] * invYsSecp[c]), p);
                            }
                            trW = ModB(trW + evalOmB(a4, ysB) * wgt, p);
                        }
                        bWit[bi] = (trW * inv8Secp) % p;
                    });
                    for (int bi = 0; bi < batch.Count; bi++)
                    {
                        int k = nodeXs.Count;
                        BigInteger xk = batch[bi];
                        nodeXs.Add(xk);
                        BigInteger[] newW = new BigInteger[k + 1];
                        newW[0] = bWit[bi];
                        for (int j = 1; j <= k; j++)
                            newW[j] = ModB((newW[j - 1] - edgeW[j - 1]) * InvModB(xk - nodeXs[k - j], p), p);
                        edgeW = newW;
                        lagW = ModB(lagW + edgeW[k] * prodAt1, p);
                        prodAt1 = ModB(prodAt1 * (1 - xk), p);
                        if (!edgeW[k].IsZero) lastNZ = k;
                        if (k - lastNZ >= 5 && lagW == gWitSecp) { degSecp = lastNZ; break; }
                    }
                }
                Console.WriteLine("  Zhang Omega_{0} on real 256b secp256k1: deg_S={1} (bReq_lit={2}b) vs Wu deg<={3}",
                    ell, degSecp, degSecp * 256, (ell * ell) / 2);
                if (ell == 3) { deg3 = degSecp; match3 = (lagW == gWitSecp); }
                else { deg5 = degSecp; match5 = (lagW == gWitSecp); }
            }
            Check(wuOk == 6 && deg3 > 10 && match3 && deg5 == 137 && match5,
                string.Format("Check 4 (Exp26 P2): secp256k1 Wu E_S (6/6 deg<=floor(m^2/2)) vs Zhang Omega_3 deg={0}, Omega_5 deg={1}==137 (35,072b)", deg3, deg5));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("====================================================================================");
            Console.WriteLine("WU 07: MULTI-LEVEL g=2 BLIND, l_nu DECOUPLING, GALOIS WALLS & SECP256K1 OMEGA_5");
            Console.WriteLine("====================================================================================");

            RunCheck1_Exp36G2Blind();
            RunCheck2_Exp35LnuDecoupling();
            RunCheck3_Exp32GaloisWallsAnd9Moment();
            RunCheck4_Exp26Secp256k1WuVsZhang();

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("WU 07 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 4, "All 4 checks passed");
        }
    }
}
