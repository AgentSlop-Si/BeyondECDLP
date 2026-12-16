using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Text;

namespace GlvNetFwhtResearch
{
    public struct Point
    {
        public bool IsInf;
        public long X;
        public long Y;

        public static Point Inf()
        {
            Point pt = new Point();
            pt.IsInf = true;
            pt.X = 0;
            pt.Y = 0;
            return pt;
        }

        public static Point Affine(long x, long y)
        {
            Point pt = new Point();
            pt.IsInf = false;
            pt.X = x;
            pt.Y = y;
            return pt;
        }

        public override string ToString()
        {
            return IsInf ? "O" : string.Format("({0},{1})", X, Y);
        }
    }

    public struct VecKey : IEquatable<VecKey>
    {
        public readonly int[] V;
        private readonly int _hash;

        public VecKey(int[] v)
        {
            V = (int[])v.Clone();
            int h = 17;
            for (int i = 0; i < V.Length; i++)
            {
                h = h * 31 + V[i];
            }
            _hash = h;
        }

        public bool Equals(VecKey other)
        {
            if (V.Length != other.V.Length) return false;
            for (int i = 0; i < V.Length; i++)
            {
                if (V[i] != other.V[i]) return false;
            }
            return true;
        }

        public override bool Equals(object obj)
        {
            if (!(obj is VecKey)) return false;
            return Equals((VecKey)obj);
        }

        public override int GetHashCode()
        {
            return _hash;
        }
    }

    public class WeierstrassCurve
    {
        public readonly long P;
        public readonly long A1, A2, A3, A4, A6;
        public readonly long B2, B4, B6, B8;

        public WeierstrassCurve(long p, long a1, long a2, long a3, long a4, long a6)
        {
            P = p;
            A1 = Mod(a1);
            A2 = Mod(a2);
            A3 = Mod(a3);
            A4 = Mod(a4);
            A6 = Mod(a6);
            B2 = Mod(A1 * A1 + 4 * A2);
            B4 = Mod(2 * A4 + A1 * A3);
            B6 = Mod(A3 * A3 + 4 * A6);
            B8 = Mod(A1 * A1 * A6 + 4 * A2 * A6 - A1 * A3 * A4 + A2 * A3 * A3 - A4 * A4);
        }

        public long Mod(long x)
        {
            long r = x % P;
            return r < 0 ? r + P : r;
        }

        public static long PowMod(long a, long e, long p)
        {
            long res = 1 % p;
            long b = a % p;
            if (b < 0) b += p;
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % p;
                b = (b * b) % p;
                e >>= 1;
            }
            return res;
        }

        public long Inv(long a)
        {
            long x = Mod(a);
            if (x == 0) throw new DivideByZeroException("Zero inverse mod p");
            return PowMod(x, P - 2, P);
        }

        public long Zval(long x, long y)
        {
            return Mod(2 * y + A1 * x + A3);
        }

        public long Nval(long x)
        {
            return Mod(((x * x % P + A2 * x % P + A4) % P) * x % P + A6);
        }

        public bool IsOnCurve(Point pt)
        {
            if (pt.IsInf) return true;
            long lhs = Mod(pt.Y * pt.Y + (A1 * pt.X + A3) * pt.Y);
            long rhs = Nval(pt.X);
            return lhs == rhs;
        }

        public Point Neg(Point pt)
        {
            if (pt.IsInf) return pt;
            return Point.Affine(pt.X, Mod(-pt.Y - A1 * pt.X - A3));
        }

        public Point Add(Point p1, Point p2)
        {
            if (p1.IsInf) return p2;
            if (p2.IsInf) return p1;
            if (p1.X == p2.X)
            {
                Point neg2 = Neg(p2);
                if (p1.Y == neg2.Y) return Point.Inf();
                long num = Mod(3 * p1.X * p1.X + 2 * A2 * p1.X + A4 - A1 * p1.Y);
                long den = Zval(p1.X, p1.Y);
                long lam = (num * Inv(den)) % P;
                long xr = Mod(lam * lam + A1 * lam - A2 - p1.X - p2.X);
                long yr = Mod(lam * (xr - p1.X) + p1.Y);
                return Neg(Point.Affine(xr, yr));
            }
            else
            {
                long lam = Mod(p2.Y - p1.Y) * Inv(Mod(p2.X - p1.X)) % P;
                long xr = Mod(lam * lam + A1 * lam - A2 - p1.X - p2.X);
                long yr = Mod(lam * (xr - p1.X) + p1.Y);
                return Neg(Point.Affine(xr, yr));
            }
        }

        public Point Mul(long k, Point pt)
        {
            if (k < 0) return Mul(-k, Neg(pt));
            Point res = Point.Inf();
            Point cur = pt;
            while (k > 0)
            {
                if ((k & 1) == 1) res = Add(res, cur);
                cur = Add(cur, cur);
                k >>= 1;
            }
            return res;
        }

        public List<Point> AllAffineNon2TorsionPoints()
        {
            List<Point> pts = new List<Point>();
            for (long x = 0; x < P; x++)
            {
                for (long y = 0; y < P; y++)
                {
                    Point pt = Point.Affine(x, y);
                    if (IsOnCurve(pt) && Zval(x, y) != 0)
                    {
                        pts.Add(pt);
                    }
                }
            }
            return pts;
        }

        public long OrderOfGroup()
        {
            long count = 1; // O
            for (long x = 0; x < P; x++)
            {
                for (long y = 0; y < P; y++)
                {
                    if (IsOnCurve(Point.Affine(x, y))) count++;
                }
            }
            return count;
        }

        public long PointOrder(Point pt)
        {
            Point cur = pt;
            long k = 1;
            while (!cur.IsInf)
            {
                cur = Add(cur, pt);
                k++;
            }
            return k;
        }
    }

    public class EllipticNet
    {
        public readonly WeierstrassCurve E;
        public readonly Point[] Bases;
        public readonly int S;
        private readonly Dictionary<VecKey, long> _wCache = new Dictionary<VecKey, long>();
        private readonly Dictionary<VecKey, long> _wConfCache = new Dictionary<VecKey, long>();
        private readonly long[][] _binom;

        public EllipticNet(WeierstrassCurve e, Point[] bases)
        {
            E = e;
            Bases = bases;
            S = bases.Length;
            HashSet<long> xs = new HashSet<long>();
            for (int i = 0; i < S; i++)
            {
                if (bases[i].IsInf || E.Zval(bases[i].X, bases[i].Y) == 0)
                    throw new ArgumentException("Invalid base point");
                if (!xs.Add(bases[i].X))
                    throw new ArgumentException("Base points must have distinct x-coordinates");
            }
            // Precompute binomial table mod P up to size 64
            _binom = new long[64][];
            for (int n = 0; n < 64; n++)
            {
                _binom[n] = new long[n + 1];
                _binom[n][0] = 1;
                _binom[n][n] = 1;
                for (int k = 1; k < n; k++)
                {
                    _binom[n][k] = E.Mod(_binom[n - 1][k - 1] + _binom[n - 1][k]);
                }
            }
        }

        private long DetModP(long[,] mat, int n)
        {
            long d = 1;
            for (int i = 0; i < n; i++)
            {
                int piv = -1;
                for (int j = i; j < n; j++)
                {
                    if (mat[j, i] != 0)
                    {
                        piv = j;
                        break;
                    }
                }
                if (piv < 0) return 0;
                if (piv != i)
                {
                    for (int c = 0; c < n; c++)
                    {
                        long tmp = mat[i, c];
                        mat[i, c] = mat[piv, c];
                        mat[piv, c] = tmp;
                    }
                    d = E.Mod(-d);
                }
                d = (d * mat[i, i]) % E.P;
                long inv = E.Inv(mat[i, i]);
                for (int j = i + 1; j < n; j++)
                {
                    long u = (mat[j, i] * inv) % E.P;
                    if (u != 0)
                    {
                        for (int c = i + 1; c < n; c++)
                        {
                            mat[j, c] = E.Mod(mat[j, c] - u * mat[i, c]);
                        }
                    }
                }
            }
            return d;
        }

        public Point EvalPoint(int[] v)
        {
            Point acc = Point.Inf();
            for (int i = 0; i < S; i++)
            {
                if (v[i] != 0)
                {
                    acc = E.Add(acc, E.Mul(v[i], Bases[i]));
                }
            }
            return acc;
        }

        public long WConfluent(int[] v)
        {
            VecKey key = new VecKey(v);
            long cached;
            if (_wConfCache.TryGetValue(key, out cached)) return cached;

            int u = 0;
            for (int i = 0; i < S; i++) u += Math.Abs(v[i]);
            if (u == 0)
            {
                _wConfCache[key] = 0;
                return 0;
            }
            if (u >= _binom.Length)
                throw new InvalidOperationException("u exceeds precomputed binomial limit in WConfluent");

            long[,] M = new long[u, u];
            long z = 1;
            int rowIdx = 0;
            for (int i = 0; i < S; i++)
            {
                int vi = v[i];
                if (vi == 0) continue;
                long x = Bases[i].X;
                long y = Bases[i].Y;
                int m = Math.Abs(vi);
                int eps = vi > 0 ? 1 : -1;
                int h = m * (m - 1) / 2;

                long zyx = E.Zval(x, y);
                int restAbsSum = 0;
                for (int j = i + 1; j < S; j++) restAbsSum += Math.Abs(v[j]);
                int epsExp = (m * u + m * restAbsSum) & 1;
                if ((h & 1) == 1) z = E.Mod(-z);
                if (eps == -1 && epsExp == 1) z = E.Mod(-z);
                long negEpsZ = E.Mod(-eps * zyx);
                z = (z * WeierstrassCurve.PowMod(negEpsZ, h, E.P)) % E.P;

                for (int j = i + 1; j < S; j++)
                {
                    if ((long)v[j] * vi > 0)
                    {
                        long diffInv = E.Inv(E.Mod(Bases[j].X - x));
                        z = (z * WeierstrassCurve.PowMod(diffInv, (long)m * Math.Abs(v[j]), E.P)) % E.P;
                    }
                }

                long[] b = new long[m];
                b[0] = (eps == 1) ? y : E.Neg(Bases[i]).Y;
                long epsZInv = E.Inv(E.Mod(eps * zyx));
                for (int d = 1; d < m; d++)
                {
                    long nd = 0;
                    if (d == 1) nd = E.Mod(3 * x * x % E.P + 2 * E.A2 * x % E.P + E.A4);
                    else if (d == 2) nd = E.Mod(3 * x + E.A2);
                    else if (d == 3) nd = 1;
                    long conv = 0;
                    for (int j = 1; j < d; j++)
                    {
                        conv = (conv + b[j] * b[d - j]) % E.P;
                    }
                    b[d] = E.Mod(nd - E.A1 * b[d - 1] - conv) * epsZInv % E.P;
                }

                long[] xPow = new long[u + 2];
                xPow[0] = 1;
                for (int k = 1; k < xPow.Length; k++) xPow[k] = (xPow[k - 1] * x) % E.P;

                for (int d = 0; d < m; d++)
                {
                    M[rowIdx, 0] = (d == 0) ? 1 : 0;
                    for (int j = 2; j <= u; j++)
                    {
                        long val;
                        if ((j & 1) == 0)
                        {
                            int n = j / 2;
                            val = (d > n) ? 0 : (_binom[n][d] * xPow[n - d]) % E.P;
                        }
                        else
                        {
                            int n = (j - 3) / 2;
                            val = 0;
                            for (int l = 0; l <= d; l++)
                            {
                                if (d - l <= n)
                                {
                                    long mo = (_binom[n][d - l] * xPow[n - (d - l)]) % E.P;
                                    val = (val + b[l] * mo) % E.P;
                                }
                            }
                        }
                        M[rowIdx, j - 1] = val;
                    }
                    rowIdx++;
                }
            }
            long ans = (DetModP(M, u) * z) % E.P;
            _wConfCache[key] = ans;
            return ans;
        }

        private static int[] AddVec(int[] a, int[] b)
        {
            int[] c = new int[a.Length];
            for (int i = 0; i < a.Length; i++) c[i] = a[i] + b[i];
            return c;
        }

        private static int[] SubVec(int[] a, int[] b)
        {
            int[] c = new int[a.Length];
            for (int i = 0; i < a.Length; i++) c[i] = a[i] - b[i];
            return c;
        }

        private static int[] Div2(int[] a)
        {
            int[] c = new int[a.Length];
            for (int i = 0; i < a.Length; i++) c[i] = a[i] / 2;
            return c;
        }

        public static int[] ScaleVec(int k, int[] a)
        {
            int[] c = new int[a.Length];
            for (int i = 0; i < a.Length; i++) c[i] = k * a[i];
            return c;
        }

        private static int L1Norm(int[] a)
        {
            int s = 0;
            for (int i = 0; i < a.Length; i++) s += Math.Abs(a[i]);
            return s;
        }

        public long W(int[] v)
        {
            VecKey key = new VecKey(v);
            long cached;
            if (_wCache.TryGetValue(key, out cached)) return cached;

            int uNorm = L1Norm(v);
            if (uNorm == 0)
            {
                _wCache[key] = 0;
                return 0;
            }
            // Canonicalize sign for cache efficiency if first nonzero entry is negative? No, track directly + anti-symmetry.
            if (uNorm <= 6)
            {
                long direct = WConfluent(v);
                _wCache[key] = direct;
                return direct;
            }

            // Pick a small vector b == v (mod 2) with W(b) != 0 and small L1 norm.
            int[] b = ChooseStepMod2(v);
            if (b == null)
            {
                // Fallback to confluent det (up to uNorm <= 60)
                long direct = WConfluent(v);
                _wCache[key] = direct;
                return direct;
            }

            long Wb = W(b);
            int[] u = Div2(AddVec(v, b));
            int[] w = Div2(SubVec(v, b));
            int[] e = new int[S];
            e[0] = 1;

            long WuP = W(AddVec(u, e));
            long WuM = W(SubVec(u, e));
            long Ww = W(w);
            long WwP = W(AddVec(w, e));
            long WwM = W(SubVec(w, e));
            long Wu = W(u);

            long t1 = ((WuP * WuM) % E.P) * ((Ww * Ww) % E.P) % E.P;
            long t2 = ((WwP * WwM) % E.P) * ((Wu * Wu) % E.P) % E.P;
            long ans = E.Mod(t1 - t2) * E.Inv(Wb) % E.P;
            _wCache[key] = ans;
            return ans;
        }

        private int[] ChooseStepMod2(int[] v)
        {
            int[] parity = new int[S];
            bool allEven = true;
            for (int i = 0; i < S; i++)
            {
                parity[i] = ((v[i] & 1) != 0) ? 1 : 0;
                if (parity[i] != 0) allEven = false;
            }
            if (allEven)
            {
                int[] b = new int[S];
                b[0] = 2; // W_{2 e_1} = Z_1 != 0 always
                return b;
            }

            // Try parity with sign variations (signs chosen to align with signs of v to shrink L1 norm!)
            int[] baseB = new int[S];
            List<int> oddIdx = new List<int>();
            for (int i = 0; i < S; i++)
            {
                if (parity[i] == 1)
                {
                    baseB[i] = (v[i] >= 0) ? 1 : -1;
                    oddIdx.Add(i);
                }
            }
            if (WConfluent(baseB) != 0) return baseB;

            int numMasks = 1 << oddIdx.Count;
            for (int mask = 1; mask < numMasks; mask++)
            {
                int[] cand = (int[])baseB.Clone();
                for (int bit = 0; bit < oddIdx.Count; bit++)
                {
                    if ((mask & (1 << bit)) != 0) cand[oddIdx[bit]] = -cand[oddIdx[bit]];
                }
                if (L1Norm(cand) <= 6 && WConfluent(cand) != 0) return cand;
            }

            // Try shifting by +-2*e_j
            for (int j = 0; j < S; j++)
            {
                for (int sgn = -1; sgn <= 1; sgn += 2)
                {
                    int[] cand = (int[])baseB.Clone();
                    cand[j] += 2 * sgn;
                    if (L1Norm(cand) <= 6 && WConfluent(cand) != 0) return cand;
                }
            }
            return null;
        }

        public long Xval(int[] v)
        {
            int[] e = new int[S];
            e[0] = 1;
            long Wv = W(v);
            long Wvp = W(AddVec(v, e));
            long Wvm = W(SubVec(v, e));
            return E.Mod(Bases[0].X * ((Wv * Wv) % E.P) - Wvp * Wvm);
        }

        // Exact homogenized division polynomial C_{b, v} for arbitrary positive odd b >= 1.
        // Evaluates P_b^{hom}(X_v, W_v^2) directly via binary recurrence in O(log b) steps.
        public long Cval(long b, int[] v)
        {
            if (b <= 0 || (b & 1) == 0) throw new ArgumentException("b must be positive odd");
            long X = Xval(v);
            long Wv = W(v);
            long L = (Wv * Wv) % E.P;
            return HomogDivPoly((int)b, X, L);
        }

        private long HomogDivPoly(int m, long X, long L)
        {
            Dictionary<int, long> cache = new Dictionary<int, long>();
            long F = E.Mod(4 * (((X * X % E.P) * X) % E.P)
                + E.B2 * ((X * X % E.P) * L % E.P)
                + 2 * E.B4 * ((X * L % E.P) * L % E.P)
                + E.B6 * (((L * L % E.P) * L) % E.P));
            long F2 = (F * F) % E.P;
            return EvalP(m, X, L, F2, cache);
        }

        private long EvalP(int m, long X, long L, long F2, Dictionary<int, long> cache)
        {
            long val;
            if (cache.TryGetValue(m, out val)) return val;
            long res;
            long X2 = (X * X) % E.P;
            long L2 = (L * L) % E.P;
            if (m == 1 || m == 2)
            {
                res = 1;
            }
            else if (m == 3)
            {
                // P3 = 3 X^4 + b2 X^3 L + 3 b4 X^2 L^2 + 3 b6 X L^3 + b8 L^4
                long X3 = (X2 * X) % E.P;
                long X4 = (X2 * X2) % E.P;
                long L3 = (L2 * L) % E.P;
                long L4 = (L2 * L2) % E.P;
                res = E.Mod(
                    3 * X4
                    + E.B2 * (X3 * L % E.P)
                    + 3 * E.B4 * (X2 * L2 % E.P)
                    + 3 * E.B6 * (X * L3 % E.P)
                    + E.B8 * L4);
            }
            else if (m == 4)
            {
                // P4 = 2 X^6 + b2 X^5 L + 5 b4 X^4 L^2 + 10 b6 X^3 L^3 + 10 b8 X^2 L^4 + (b2 b8 - b4 b6) X L^5 + (b4 b8 - b6^2) L^6
                long X3 = (X2 * X) % E.P;
                long X4 = (X2 * X2) % E.P;
                long X5 = (X4 * X) % E.P;
                long X6 = (X3 * X3) % E.P;
                long L3 = (L2 * L) % E.P;
                long L4 = (L2 * L2) % E.P;
                long L5 = (L4 * L) % E.P;
                long L6 = (L3 * L3) % E.P;
                long c5 = E.Mod(E.B2 * E.B8 - E.B4 * E.B6);
                long c6 = E.Mod(E.B4 * E.B8 - E.B6 * E.B6);
                res = E.Mod(
                    2 * X6
                    + E.B2 * (X5 * L % E.P)
                    + 5 * E.B4 * (X4 * L2 % E.P)
                    + 10 * E.B6 * (X3 * L3 % E.P)
                    + 10 * E.B8 * (X2 * L4 % E.P)
                    + c5 * (X * L5 % E.P)
                    + c6 * L6);
            }
            else if ((m & 1) == 1)
            {
                int k = (m - 1) / 2;
                long pk = EvalP(k, X, L, F2, cache);
                long pk3 = ((pk * pk % E.P) * pk) % E.P;
                long pk2 = EvalP(k + 2, X, L, F2, cache);
                long pkm1 = EvalP(k - 1, X, L, F2, cache);
                long pkp1 = EvalP(k + 1, X, L, F2, cache);
                long pkp13 = ((pkp1 * pkp1 % E.P) * pkp1) % E.P;
                long tA = (pk2 * pk3) % E.P;
                long tB = (pkm1 * pkp13) % E.P;
                if ((k & 1) == 0)
                    res = E.Mod(F2 * tA - tB);
                else
                    res = E.Mod(tA - F2 * tB);
            }
            else
            {
                int k = m / 2;
                long pk = EvalP(k, X, L, F2, cache);
                long pkp2 = EvalP(k + 2, X, L, F2, cache);
                long pkm1 = EvalP(k - 1, X, L, F2, cache);
                long pkm2 = EvalP(k - 2, X, L, F2, cache);
                long pkp1 = EvalP(k + 1, X, L, F2, cache);
                long tA = (pkp2 * ((pkm1 * pkm1) % E.P)) % E.P;
                long tB = (pkm2 * ((pkp1 * pkp1) % E.P)) % E.P;
                res = (pk * E.Mod(tA - tB)) % E.P;
            }
            cache[m] = res;
            return res;
        }
    }

    public class GlvAnnihilator
    {
        public long P;
        public long GroupOrder;
        public long Beta;
        public long A1;
        public long A2; // [A1]P + [A2]phi_beta(P) = O, both odd, A1 > 0
    }

    public class Program
    {
        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static bool IsPrime(long n)
        {
            if (n < 2) return false;
            for (long d = 2; d * d <= n; d++)
            {
                if (n % d == 0) return false;
            }
            return true;
        }

        static void CheckBaselineF13()
        {
            // Reproduce kzoacn check_net.py F13 example verbatim:
            // y^2 = x^3 + x + 1 mod 13, base (4, 2) (order 9), A = [0, 1, 4, 9], i in [0, 1, 8, 9]
            WeierstrassCurve E = new WeierstrassCurve(13, 0, 0, 0, 1, 1);
            EllipticNet net = new EllipticNet(E, new Point[] { Point.Affine(4, 2) });
            Assert(net.EvalPoint(new int[] { 9 }).IsInf, "9*(4,2) should be O");
            Assert(!net.EvalPoint(new int[] { 3 }).IsInf, "3*(4,2) should not be O");

            int[] A = new int[] { 0, 1, 4, 9 };
            int[] iset = new int[] { 0, 1, 8, 9 };
            int[][] expected = new int[][] {
                new int[] { 4, 12, 7, 10 },
                new int[] { 12, 9, 5, 0 },
                new int[] { 9, 4, 0, 0 },
                new int[] { 12, 10, 8, 4 }
            };

            for (int rowIdx = 0; rowIdx < iset.Length; rowIdx++)
            {
                int i = iset[rowIdx];
                long total = 0;
                for (int j = 0; j < 3; j++)
                {
                    long val = net.Cval(A[j + 1] - A[j], new int[] { i });
                    val = (val * net.W(new int[] { (A[j + 1] + A[j]) * i + 2 })) % 13;
                    for (int h = 0; h < A.Length; h++)
                    {
                        if (h != j && h != j + 1)
                        {
                            long wh = net.W(new int[] { A[h] * i + 1 });
                            val = (val * ((wh * wh) % 13)) % 13;
                        }
                    }
                    Assert(val == expected[rowIdx][j], string.Format("F13 row {0} col {1} mismatch: got {2}", i, j, val));
                    total = (total + val) % 13;
                }
                Assert(total == expected[rowIdx][3], string.Format("F13 row {0} sum mismatch: got {1}", i, total));
            }
            Console.WriteLine("[PASS] Baseline check_net.py F13 example matched verbatim: [[4,12,7,10],[12,9,5,0],[9,4,0,0],[12,10,8,4]]");
        }

        static GlvAnnihilator FindGlvAnnihilator(WeierstrassCurve E)
        {
            long p = E.P;
            long N = E.OrderOfGroup();
            if ((N & 1) == 0 || (N % p) == 0) return null;

            List<long> betas = new List<long>();
            for (long b = 2; b < p; b++)
            {
                if ((b * b + b + 1) % p == 0) betas.Add(b);
            }
            if (betas.Count != 2) return null;

            // Enumerate all short Eisenstein integers (a1, a2) with a1^2 - a1*a2 + a2^2 == N, a1 odd, a2 odd, a1 > 0
            long lim = (long)Math.Ceiling(Math.Sqrt(4.0 * N / 3.0)) + 2;
            long a2Start = ((lim & 1) == 1) ? -lim : -(lim + 1);
            List<Point> pts = E.AllAffineNon2TorsionPoints();
            foreach (long beta in betas)
            {
                for (long a1 = 1; a1 <= lim; a1 += 2)
                {
                    for (long a2 = a2Start; a2 <= -a2Start; a2 += 2)
                    {
                        if (a1 * a1 - a1 * a2 + a2 * a2 != N) continue;
                        if (((a1 + a2 * beta) % p) == 0) continue;
                        bool ok = true;
                        for (int idx = 0; idx < pts.Count; idx++)
                        {
                            Point pt = pts[idx];
                            Point phi = Point.Affine((beta * pt.X) % p, pt.Y);
                            Point sum = E.Add(E.Mul(a1, pt), E.Mul(a2, phi));
                            if (!sum.IsInf) { ok = false; break; }
                        }
                        if (ok)
                        {
                            GlvAnnihilator g = new GlvAnnihilator();
                            g.P = p;
                            g.GroupOrder = N;
                            g.Beta = beta;
                            g.A1 = a1;
                            g.A2 = a2;
                            return g;
                        }
                    }
                }
            }
            throw new Exception("Failed to find odd Eisenstein annihilator for prime p=" + p);
        }

        static long EvalChainOmega1(EllipticNet net, int[] chainA, int[] v)
        {
            long p = net.E.P;
            int t = chainA.Length - 1;
            int S = net.S;
            int[] e1 = new int[S];
            e1[0] = 1;

            long[] pVals = new long[t + 1];
            for (int h = 0; h <= t; h++)
            {
                int[] ph = AddVec(ScaleVec(chainA[h], v), e1);
                long w = net.W(ph);
                pVals[h] = (w * w) % p;
            }

            long total = 0;
            for (int j = 0; j < t; j++)
            {
                long b = chainA[j + 1] - chainA[j];
                long term = net.Cval(b, v);
                int[] sumIdx = AddVec(ScaleVec(chainA[j + 1] + chainA[j], v), ScaleVec(2, e1));
                term = (term * net.W(sumIdx)) % p;
                for (int h = 0; h <= t; h++)
                {
                    if (h != j && h != j + 1)
                    {
                        term = (term * pVals[h]) % p;
                    }
                }
                total = (total + term) % p;
            }
            return total;
        }

        static int[] BuildOddChain(long targetAbs, int maxStep)
        {
            // Target must be odd positive.
            // Use steps in {1, 3, ..., maxStep} odd to reach targetAbs.
            List<int> A = new List<int>();
            A.Add(0);
            int cur = 0;
            // First step must be odd to make A_1 odd; after that wait:
            // If cur is odd and targetAbs - cur is even, an even remaining gap would need two odd steps!
            while (cur < targetAbs)
            {
                long rem = targetAbs - cur;
                int step;
                if (rem <= maxStep && (rem & 1) == 1)
                {
                    step = (int)rem;
                }
                else
                {
                    // Keep remaining parity consistent with number of steps; always leave odd remainder after choosing an odd step?
                    // Wait: if rem is odd, taking odd step leaves even rem -> needs >= 2 more odd steps!
                    // So if rem is even -> take largest odd step <= maxStep so remaining stays odd? Wait: even - odd = odd!
                    // If rem is odd and rem > maxStep -> we must take an odd step giving even rem, then next step takes odd leaving odd.
                    if ((rem & 1) == 0)
                    {
                        step = (int)Math.Min(maxStep, rem - 1);
                        if ((step & 1) == 0) step--;
                    }
                    else
                    {
                        step = (int)Math.Min(maxStep, rem - 2);
                        if ((step & 1) == 0) step--;
                        if (step < 1) step = 1;
                    }
                }
                cur += step;
                A.Add(cur);
            }
            return A.ToArray();
        }

        static int[] AddVec(int[] a, int[] b)
        {
            int[] c = new int[a.Length];
            for (int i = 0; i < a.Length; i++) c[i] = a[i] + b[i];
            return c;
        }

        static int[] ScaleVec(int k, int[] a)
        {
            int[] c = new int[a.Length];
            for (int i = 0; i < a.Length; i++) c[i] = k * a[i];
            return c;
        }

        static long ComputeDv(int[] v)
        {
            long sumSq = 0;
            long cross = 0;
            for (int i = 0; i < v.Length; i++)
            {
                sumSq += (long)v[i] * v[i];
                for (int j = i + 1; j < v.Length; j++)
                {
                    cross += (long)v[i] * v[j];
                }
            }
            return sumSq - cross;
        }

        // Two-chain GLV indicator Omega_GLV(v) on rank-(2s) net (R_1..R_s, phi(R_1)..phi(R_s))
        static long EvalGlvOmega(
            EllipticNet jointNet,
            int s,
            long beta,
            long sigma,
            int[] chainA,
            int[] chainB,
            int[] v,
            out int zeroIntermediateCount)
        {
            long p = jointNet.E.P;
            int t1 = chainA.Length - 1;
            int t2 = chainB.Length - 1;
            int T = t1 + t2;

            int[] u = new int[2 * s];
            int[] utilde = new int[2 * s];
            for (int i = 0; i < s; i++)
            {
                u[i] = v[i];
                utilde[s + i] = v[i];
            }
            int[] e1 = new int[2 * s];
            e1[0] = 1;

            int[][] P = new int[T + 1][];
            for (int r = 0; r <= t1; r++)
            {
                P[r] = AddVec(ScaleVec(chainA[r], u), e1);
            }
            int[] endSeg1 = ScaleVec(chainA[t1], u);
            for (int k = 0; k <= t2; k++)
            {
                P[t1 + k] = AddVec(AddVec(endSeg1, ScaleVec((int)(sigma * chainB[k]), utilde)), e1);
            }

            long[] pVals = new long[T + 1];
            zeroIntermediateCount = 0;
            for (int h = 0; h <= T; h++)
            {
                long w = jointNet.W(P[h]);
                if (w == 0) zeroIntermediateCount++;
                pVals[h] = (w * w) % p;
            }

            long total = 0;
            // Segment 1
            for (int r = 0; r < t1; r++)
            {
                long br = chainA[r + 1] - chainA[r];
                long term = jointNet.Cval(br, u);
                term = (term * jointNet.W(AddVec(P[r + 1], P[r]))) % p;
                for (int h = 0; h <= T; h++)
                {
                    if (h != r && h != r + 1) term = (term * pVals[h]) % p;
                }
                total = (total + term) % p;
            }

            // Segment 2: multiply by sigma * beta^((1 - D_v) mod 3)
            long Dv = ComputeDv(v);
            int exp = (int)(((1 - Dv) % 3 + 3) % 3);
            long homFactor = WeierstrassCurve.PowMod(beta, exp, p);
            if (sigma < 0) homFactor = jointNet.E.Mod(-homFactor);

            long seg2 = 0;
            for (int k = 0; k < t2; k++)
            {
                long ck = chainB[k + 1] - chainB[k];
                long term = jointNet.Cval(ck, utilde);
                int idx = t1 + k;
                term = (term * jointNet.W(AddVec(P[idx + 1], P[idx]))) % p;
                for (int h = 0; h <= T; h++)
                {
                    if (h != idx && h != idx + 1) term = (term * pVals[h]) % p;
                }
                seg2 = (seg2 + term) % p;
            }
            total = (total + homFactor * seg2) % p;
            return total;
        }

        // Integer sphere generator for balanced sphere search over Z^a
        static void GenVectorsWithSqNorm(int dim, int maxCoord, int remSq, int idx, int[] cur, List<int[]> outList)
        {
            if (idx == dim)
            {
                if (remSq == 0) outList.Add((int[])cur.Clone());
                return;
            }
            int lim = Math.Min(maxCoord, (int)Math.Floor(Math.Sqrt(remSq)));
            for (int x = -lim; x <= lim; x++)
            {
                cur[idx] = x;
                GenVectorsWithSqNorm(dim, maxCoord, remSq - x * x, idx + 1, cur, outList);
            }
        }

        public static void Main()
        {
            Console.WriteLine("===========================================================================");
            Console.WriteLine("EXPERIMENT 1: GLV (Z[w]) ELLIPTIC-NET HOMOGENEITY & HALF-LENGTH ANNIHILATOR");
            Console.WriteLine("===========================================================================");

            CheckBaselineF13();

            // Discover all primes p = 1 (mod 3) <= 220 with odd #E(F_p) on y^2 = x^3 + 7
            List<GlvAnnihilator> curves = new List<GlvAnnihilator>();
            for (long p = 13; p <= 220; p++)
            {
                if (p % 3 != 1 || !IsPrime(p)) continue;
                WeierstrassCurve E = new WeierstrassCurve(p, 0, 0, 0, 0, 7);
                GlvAnnihilator glv = FindGlvAnnihilator(E);
                if (glv != null) curves.Add(glv);
            }

            Console.WriteLine("\nDiscovered {0} odd-order CM curves y^2 = x^3 + 7 (p = 1 mod 3 <= 220):", curves.Count);
            Console.WriteLine("   p |    N | beta |  (a1, a2) | max(|a1|,|a2|) | hom checks | C_b checks");
            Console.WriteLine("-----+------+------+-----------+----------------+------------+-----------");

            long totalHomChecks = 0;
            long totalDivPolyChecks = 0;
            long totalGlvExhaustiveChecks = 0;
            long totalGlvRelationsHit = 0;
            long totalZeroIntermediatesSurvived = 0;

            foreach (GlvAnnihilator glv in curves)
            {
                long p = glv.P;
                WeierstrassCurve E = new WeierstrassCurve(p, 0, 0, 0, 0, 7);
                List<Point> allPts = E.AllAffineNon2TorsionPoints();
                // Pick up to 3 base points in distinct GLV orbits (and distinct x)
                List<Point> chosen = new List<Point>();
                HashSet<long> usedOrbits = new HashSet<long>();
                foreach (Point pt in allPts)
                {
                    if (pt.X == 0) continue;
                    // Also avoid phi_beta(x) colliding with chosen
                    long x1 = pt.X;
                    long x2 = (glv.Beta * x1) % p;
                    long x3 = (glv.Beta * x2) % p;
                    long orbKey = Math.Min(x1, Math.Min(x2, x3));
                    if (usedOrbits.Add(orbKey))
                    {
                        chosen.Add(pt);
                        if (chosen.Count == 3) break;
                    }
                }
                if (chosen.Count < 2) continue;

                // Part 1A: Verify Ward reduction vs confluent det on small vectors
                Point[] basesS2 = new Point[] { chosen[0], chosen[1] };
                EllipticNet net2 = new EllipticNet(E, basesS2);
                Point[] phiBasesS2 = new Point[] {
                    Point.Affine((glv.Beta * chosen[0].X) % p, chosen[0].Y),
                    Point.Affine((glv.Beta * chosen[1].X) % p, chosen[1].Y)
                };
                EllipticNet phiNet2 = new EllipticNet(E, phiBasesS2);

                int homCount = 0;
                int cCount = 0;
                for (int v0 = -3; v0 <= 3; v0++)
                {
                    for (int v1 = -3; v1 <= 3; v1++)
                    {
                        int[] v = new int[] { v0, v1 };
                        long w1 = net2.W(v);
                        long w1c = net2.WConfluent(v);
                        Assert(w1 == w1c, string.Format("Ward vs confluent mismatch at p={0}, v=({1},{2})", p, v0, v1));

                        long wPhi = phiNet2.W(v);
                        long Dv = ComputeDv(v);
                        int exp = (int)(((1 - Dv) % 3 + 3) % 3);
                        long expectedPhi = (WeierstrassCurve.PowMod(glv.Beta, exp, p) * w1) % p;
                        Assert(wPhi == expectedPhi, string.Format("Homogeneity W fail p={0}, v=({1},{2}): got {3}, exp {4}", p, v0, v1, wPhi, expectedPhi));
                        homCount++;

                        if (Math.Abs(v0) <= 2 && Math.Abs(v1) <= 2)
                        {
                            foreach (int b in new int[] { 1, 3, 5, 7 })
                            {
                                long cb = net2.Cval(b, v);
                                long wbv = net2.W(ScaleVec(b, v));
                                Assert(wbv == (w1 * cb) % p, string.Format("W(bv)!=W(v)C(b,v) at p={0}, b={1}", p, b));

                                long cbPhi = phiNet2.Cval(b, v);
                                long expC = (int)((((1L - (long)b * b) * Dv) % 3 + 3) % 3);
                                long expectedCPhi = (WeierstrassCurve.PowMod(glv.Beta, expC, p) * cb) % p;
                                Assert(cbPhi == expectedCPhi, string.Format("Homogeneity C_{{{0},v}} fail p={1}", b, p));
                                cCount++;
                            }
                        }
                    }
                }
                // Also verify rank-3 homogeneity on a slice when chosen.Count == 3
                if (chosen.Count == 3)
                {
                    Point[] basesS3 = new Point[] { chosen[0], chosen[1], chosen[2] };
                    Point[] phiBasesS3 = new Point[] {
                        Point.Affine((glv.Beta * chosen[0].X) % p, chosen[0].Y),
                        Point.Affine((glv.Beta * chosen[1].X) % p, chosen[1].Y),
                        Point.Affine((glv.Beta * chosen[2].X) % p, chosen[2].Y)
                    };
                    EllipticNet net3 = new EllipticNet(E, basesS3);
                    EllipticNet phiNet3 = new EllipticNet(E, phiBasesS3);
                    for (int a = -1; a <= 1; a++)
                    {
                        for (int b = -1; b <= 1; b++)
                        {
                            for (int c = -1; c <= 1; c++)
                            {
                                int[] v = new int[] { a, b, c };
                                long Dv = ComputeDv(v);
                                int exp = (int)(((1 - Dv) % 3 + 3) % 3);
                                Assert(phiNet3.WConfluent(v) == (WeierstrassCurve.PowMod(glv.Beta, exp, p) * net3.WConfluent(v)) % p,
                                    "Rank-3 GLV homogeneity failed");
                                homCount++;
                            }
                        }
                    }
                }

                totalHomChecks += homCount;
                totalDivPolyChecks += cCount;
                Console.WriteLine("{0,4} | {1,4} | {2,4} | ({3,3},{4,3}) | {5,14} | {6,10} | {7,9}",
                    p, glv.GroupOrder, glv.Beta, glv.A1, glv.A2, Math.Max(glv.A1, Math.Abs(glv.A2)), homCount, cCount);
            }

            Console.WriteLine("[PASS] Total exact GLV homogeneity checks: {0} (W_v) + {1} (C_{{b,v}} & W_{{bv}}) = 100% PASS!",
                totalHomChecks, totalDivPolyChecks);

            // Part 1B: Exhaustive Two-Chain Omega_GLV Indicator Verification vs kzoacn's Omega_N
            Console.WriteLine("\nTwo-Chain Half-Length Annihilator Omega_GLV(v) vs Full-Order Omega_N(v) (max step b <= 5):");
            Console.WriteLine("   p |   N | (a1, a2) | len(kzo) vs len(GLV) | rank | checks | hits (O) | zero p_h survived | support match");
            Console.WriteLine("-----+-----+----------+----------------------+------+--------+----------+-------------------+--------------");

            foreach (GlvAnnihilator glv in curves)
            {
                long p = glv.P;
                if (p > 160) continue; // Keep runtime brisk while covering p up to 157!
                WeierstrassCurve E = new WeierstrassCurve(p, 0, 0, 0, 0, 7);
                List<Point> allPts = E.AllAffineNon2TorsionPoints();
                Point gen = Point.Inf();
                foreach (Point pt in allPts)
                {
                    if (E.PointOrder(pt) == glv.GroupOrder) { gen = pt; break; }
                }
                if (gen.IsInf) gen = allPts[0];

                Point r1 = gen;
                Point phiR1 = Point.Affine((glv.Beta * r1.X) % p, r1.Y);
                Point r2 = E.Mul(2, r1);
                if (r2.X == r1.X || r2.X == phiR1.X) r2 = E.Mul(3, r1);
                Point phiR2 = Point.Affine((glv.Beta * r2.X) % p, r2.Y);

                int[] chainFull = BuildOddChain(glv.GroupOrder, 5);
                int[] chainA = BuildOddChain(glv.A1, 5);
                int[] chainB = BuildOddChain(Math.Abs(glv.A2), 5);
                long sigma = glv.A2 >= 0 ? 1 : -1;

                // Test s=1 (rank-2 joint net (R1, phi(R1))) exhaustively over v = 0..N+1 (and negative v = -5..0)
                EllipticNet joint1 = new EllipticNet(E, new Point[] { r1, phiR1 });
                EllipticNet kzo1 = new EllipticNet(E, new Point[] { r1 });
                int checks1 = 0, hits1 = 0, zeros1 = 0;
                for (int v = -5; v <= glv.GroupOrder + 2; v++)
                {
                    int zeroCnt;
                    long omGlv = EvalGlvOmega(joint1, 1, glv.Beta, sigma, chainA, chainB, new int[] { v }, out zeroCnt);
                    bool isInf = E.Mul(v, r1).IsInf;
                    Assert((omGlv != 0) == isInf, string.Format("s=1 Omega_GLV support mismatch at p={0}, v={1}: om={2}, isInf={3}", p, v, omGlv, isInf));
                    if (p <= 43 && v >= 0 && v <= glv.GroupOrder)
                    {
                        long omKzo = EvalChainOmega1(kzo1, chainFull, new int[] { v });
                        Assert((omKzo != 0) == isInf, "kzoacn Omega_N mismatch");
                    }
                    checks1++;
                    if (isInf) hits1++;
                    zeros1 += zeroCnt;
                }
                totalGlvExhaustiveChecks += checks1;
                totalGlvRelationsHit += hits1;
                totalZeroIntermediatesSurvived += zeros1;

                // Test s=2 (rank-4 joint net (R1, R2, phi(R1), phi(R2))) for smaller primes
                if (p <= 79)
                {
                    Point[] bases4 = new Point[] { r1, r2, phiR1, phiR2 };
                    HashSet<long> xs = new HashSet<long>();
                    bool ok4 = true;
                    foreach (Point pt in bases4) { if (!xs.Add(pt.X)) ok4 = false; }
                    if (ok4)
                    {
                        EllipticNet joint2 = new EllipticNet(E, bases4);
                        int checks2 = 0, hits2 = 0, zeros2 = 0;
                        int rad = (p <= 43) ? 4 : 3;
                        for (int v0 = -rad; v0 <= rad; v0++)
                        {
                            for (int v1 = -rad; v1 <= rad; v1++)
                            {
                                int zeroCnt;
                                long omGlv = EvalGlvOmega(joint2, 2, glv.Beta, sigma, chainA, chainB, new int[] { v0, v1 }, out zeroCnt);
                                bool isInf = E.Add(E.Mul(v0, r1), E.Mul(v1, r2)).IsInf;
                                Assert((omGlv != 0) == isInf, string.Format("s=2 Omega_GLV mismatch at p={0}, v=({1},{2}): om={3}, isInf={4}", p, v0, v1, omGlv, isInf));
                                checks2++;
                                if (isInf) hits2++;
                                zeros2 += zeroCnt;
                            }
                        }
                        totalGlvExhaustiveChecks += checks2;
                        totalGlvRelationsHit += hits2;
                        totalZeroIntermediatesSurvived += zeros2;
                        Console.WriteLine("{0,4} | {1,3} | ({2,2},{3,3}) | {4,8} vs {5,8} |  s=2 | {6,6} | {7,8} | {8,17} | EXACT (100%)",
                            p, glv.GroupOrder, glv.A1, glv.A2, chainFull.Length - 1, (chainA.Length - 1) + (chainB.Length - 1), checks2, hits2, zeros2);
                    }
                }

                Console.WriteLine("{0,4} | {1,3} | ({2,2},{3,3}) | {4,8} vs {5,8} |  s=1 | {6,6} | {7,8} | {8,17} | EXACT (100%)",
                    p, glv.GroupOrder, glv.A1, glv.A2, chainFull.Length - 1, (chainA.Length - 1) + (chainB.Length - 1), checks1, hits1, zeros1);
            }

            Console.WriteLine("[PASS] Total Omega_GLV support evaluations: {0} ({1} relations hit, {2} vanishing intermediate W_{{P_h}}=0 survived) -> ZERO errors!",
                totalGlvExhaustiveChecks, totalGlvRelationsHit, totalZeroIntermediatesSurvived);

            // Part 1C: Synthetic 2D GLV Sphere ECDLP Solve using Omega_GLV
            Console.WriteLine("\nSynthetic 2D GLV Sphere Search Verification (solving Q = [k]P via Omega_GLV(v) != 0):");
            foreach (GlvAnnihilator glv in curves)
            {
                long p = glv.P;
                if (p < 31 || p > 103) continue;
                WeierstrassCurve E = new WeierstrassCurve(p, 0, 0, 0, 0, 7);
                List<Point> allPts = E.AllAffineNon2TorsionPoints();
                Point Ppt = Point.Inf();
                foreach (Point pt in allPts)
                {
                    if (E.PointOrder(pt) == glv.GroupOrder) { Ppt = pt; break; }
                }
                if (Ppt.IsInf) continue;

                // Solve Q = [k]P via 2D Eisenstein decomposition: k = k1 + k2 * lambda_beta (mod N)
                // Compute eigenvalue lambda of phi_beta on <P> just to pick ground truth k & verify recovered k
                Point phiP = Point.Affine((glv.Beta * Ppt.X) % p, Ppt.Y);
                long lambda = -1;
                for (long t = 0; t < glv.GroupOrder; t++)
                {
                    if (E.Mul(t, Ppt).X == phiP.X && E.Mul(t, Ppt).Y == phiP.Y) { lambda = t; break; }
                }
                Assert(lambda > 0, "lambda_beta exists");

                Random rng = new Random((int)p * 17 + 13);
                long trueK = rng.Next(2, (int)glv.GroupOrder - 1);
                Point Qpt = E.Mul(trueK, Ppt);
                if (Qpt.X == Ppt.X || Qpt.X == phiP.X)
                {
                    trueK = (trueK + 5) % glv.GroupOrder;
                    Qpt = E.Mul(trueK, Ppt);
                }
                int[] chainA = BuildOddChain(glv.A1, 5);
                int[] chainB = BuildOddChain(Math.Abs(glv.A2), 5);
                long sigma = glv.A2 >= 0 ? 1 : -1;

                int bStep = 3;
                long foundK = -1;
                int nonZeroSpheres = 0, totalSpheres = 0;

                // Test balanced base-3 sphere search over s=1 with 2D outer k2 splitting:
                // k = u1 + k2 * lambda (where |u1|, |k2| ~ sqrt(N)/2)
                int limK2 = (int)Math.Ceiling(Math.Sqrt(glv.GroupOrder)) + 1;
                for (int k2 = -limK2; k2 <= limK2 && foundK < 0; k2++)
                {
                    Point qShifted = E.Add(Qpt, E.Neg(E.Mul(k2, phiP)));
                    if (qShifted.IsInf)
                    {
                        foundK = ((k2 * lambda) % glv.GroupOrder + glv.GroupOrder) % glv.GroupOrder;
                        break;
                    }
                    // Handle degenerate x-collision with {P, phi(P), phi^2(P)} (i.e. Q_shifted is in {+-P, +-phiP, +-phi^2P})
                    Point phiQs = Point.Affine((glv.Beta * qShifted.X) % p, qShifted.Y);
                    if (qShifted.X == Ppt.X || qShifted.X == phiP.X || phiQs.X == Ppt.X || phiQs.X == phiP.X || phiQs.X == qShifted.X)
                    {
                        for (int u1 = -1; u1 <= 1; u1++)
                        {
                            long kCand = ((u1 + k2 * lambda) % glv.GroupOrder + glv.GroupOrder) % glv.GroupOrder;
                            Point test = E.Mul(kCand, Ppt);
                            if (test.X == Qpt.X && test.Y == Qpt.Y) { foundK = kCand; break; }
                        }
                        continue;
                    }

                    EllipticNet netK = new EllipticNet(E, new Point[] { Ppt, qShifted, phiP, phiQs });
                    // Balanced base-3 representation of u1 in [-4..4]: u1 = d0 + 3*d1 with d0, d1 in {-1, 0, 1}, center A*3
                    for (int A = -limK2 / 3 - 1; A <= limK2 / 3 + 1; A++)
                    {
                        for (int J = 0; J <= 2; J++)
                        {
                            totalSpheres++;
                            List<int[]> sphere = new List<int[]>();
                            GenVectorsWithSqNorm(2, 1, J, 0, new int[2], sphere);
                            long sphereSum = 0;
                            List<int> candU1s = new List<int>();
                            foreach (int[] d in sphere)
                            {
                                int u1 = d[0] + bStep * (A + d[1]);
                                int zc;
                                // Note: signs v = (u1, -1) tests u1*P - Q_shifted = O
                                long om = EvalGlvOmega(netK, 2, glv.Beta, sigma, chainA, chainB, new int[] { u1, -1 }, out zc);
                                sphereSum = (sphereSum + om) % p;
                                if (om != 0) candU1s.Add(u1);
                            }
                            if (sphereSum != 0)
                            {
                                nonZeroSpheres++;
                                // Confirm unique term on sphere survived and recovered u1!
                                foreach (int u1 in candU1s)
                                {
                                    long kCand = ((u1 + k2 * lambda) % glv.GroupOrder + glv.GroupOrder) % glv.GroupOrder;
                                    if (E.Mul(kCand, Ppt).X == Qpt.X && E.Mul(kCand, Ppt).Y == Qpt.Y)
                                    {
                                        foundK = kCand;
                                        break;
                                    }
                                }
                                if (foundK >= 0) break;
                            }
                        }
                        if (foundK >= 0) break;
                    }
                }
                Assert(foundK == trueK, string.Format("GLV sphere ECDLP failed for p={0}: found {1}, true {2}", p, foundK, trueK));
                Console.WriteLine("  [PASS] p={0,3}, N={1,3}, target k={2,3} recovered via Omega_GLV balanced sphere search (checked {3} spheres, hit {4} nonzero)",
                    p, glv.GroupOrder, trueK, totalSpheres, nonZeroSpheres);
            }

            Console.WriteLine("\nEXPERIMENT 1 ALL CHECKS PASSED!");
        }
    }
}
