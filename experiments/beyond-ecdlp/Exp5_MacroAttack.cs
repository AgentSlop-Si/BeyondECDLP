using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

namespace GlvNetFwhtMacroAttack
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

    public class EllipticCurveModP
    {
        public readonly long P;
        public readonly long A4;
        public readonly long A6;

        public EllipticCurveModP(long p, long a4, long a6)
        {
            P = p;
            A4 = Mod(a4);
            A6 = Mod(a6);
        }

        public long Mod(long x)
        {
            long r = x % P;
            return r < 0 ? r + P : r;
        }

        public long Inv(long a)
        {
            long x = Mod(a);
            if (x == 0) throw new DivideByZeroException("Zero inverse mod " + P);
            return MathUtils.PowMod(x, P - 2, P);
        }

        public bool IsOnCurve(Point pt)
        {
            if (pt.IsInf) return true;
            long lhs = Mod(pt.Y * pt.Y);
            long rhs = Mod(((pt.X * pt.X % P + A4) * pt.X) + A6);
            return lhs == rhs;
        }

        public Point Neg(Point pt)
        {
            if (pt.IsInf) return pt;
            return Point.Affine(pt.X, Mod(-pt.Y));
        }

        public Point Add(Point p1, Point p2)
        {
            if (p1.IsInf) return p2;
            if (p2.IsInf) return p1;
            if (p1.X == p2.X)
            {
                if (Mod(p1.Y + p2.Y) == 0) return Point.Inf();
                long lam = Mod(3 * p1.X * p1.X + A4) * Inv(2 * p1.Y) % P;
                long xr = Mod(lam * lam - p1.X - p2.X);
                long yr = Mod(lam * (p1.X - xr) - p1.Y);
                return Point.Affine(xr, yr);
            }
            else
            {
                long lam = Mod(p2.Y - p1.Y) * Inv(p2.X - p1.X) % P;
                long xr = Mod(lam * lam - p1.X - p2.X);
                long yr = Mod(lam * (p1.X - xr) - p1.Y);
                return Point.Affine(xr, yr);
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

        public List<Point> AllAffinePoints()
        {
            List<Point> pts = new List<Point>();
            for (long x = 0; x < P; x++)
            {
                for (long y = 0; y < P; y++)
                {
                    Point pt = Point.Affine(x, y);
                    if (IsOnCurve(pt)) pts.Add(pt);
                }
            }
            return pts;
        }
    }

    public static class MathUtils
    {
        public static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        public static long Mod(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        public static long PowMod(long a, long e, long m)
        {
            long res = 1 % m;
            long b = Mod(a, m);
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        public static long InvMod(long a, long m)
        {
            long t = 0, newT = 1;
            long r = m, newR = Mod(a, m);
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, string.Format("Non-invertible {0} mod {1}", a, m));
            if (t < 0) t += m;
            return t;
        }

        public static long Gcd(long a, long b)
        {
            a = Math.Abs(a);
            b = Math.Abs(b);
            while (b != 0)
            {
                long t = a % b;
                a = b;
                b = t;
            }
            return a;
        }

        public static int Legendre(long a, long p)
        {
            long r = Mod(a, p);
            if (r == 0) return 0;
            long v = PowMod(r, (p - 1) / 2, p);
            return (v == 1) ? 1 : -1;
        }

        public static long FindPrimitiveRoot(long p)
        {
            long phi = p - 1;
            List<long> factors = new List<long>();
            long tmp = phi;
            for (long d = 2; d * d <= tmp; d++)
            {
                if (tmp % d == 0)
                {
                    factors.Add(d);
                    while (tmp % d == 0) tmp /= d;
                }
            }
            if (tmp > 1) factors.Add(tmp);

            for (long g = 2; g < p; g++)
            {
                bool ok = true;
                for (int i = 0; i < factors.Count; i++)
                {
                    if (PowMod(g, phi / factors[i], p) == 1) { ok = false; break; }
                }
                if (ok) return g;
            }
            throw new Exception("No primitive root found for " + p);
        }

        public static int RankModPrime(long[,] mat, long q)
        {
            int rows = mat.GetLength(0);
            int cols = mat.GetLength(1);
            long[,] A = new long[rows, cols];
            for (int r = 0; r < rows; r++)
                for (int c = 0; c < cols; c++)
                    A[r, c] = Mod(mat[r, c], q);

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
                        long tmp = A[rank, j]; A[rank, j] = A[piv, j]; A[piv, j] = tmp;
                    }
                }
                long inv = InvMod(A[rank, c], q);
                for (int r = rank + 1; r < rows; r++)
                {
                    long f = (A[r, c] * inv) % q;
                    if (f == 0) continue;
                    for (int j = c; j < cols; j++)
                    {
                        A[r, j] = Mod(A[r, j] - f * A[rank, j], q);
                    }
                }
                rank++;
            }
            return rank;
        }

        public static int ExactRankOverQ(long[,] mat)
        {
            int r1 = RankModPrime(mat, 1000000007L);
            int r2 = RankModPrime(mat, 1000000009L);
            Assert(r1 == r2, "Rank over Q prime discrepancy");
            return r1;
        }

        public static Complex Phase(double x)
        {
            double f = x - Math.Floor(x);
            double ang = 2.0 * Math.PI * f;
            return new Complex(Math.Cos(ang), Math.Sin(ang));
        }
    }

    // Exact truncated power series arithmetic in F_p[[S]]/(S^K)
    public class SeriesRing
    {
        public readonly long P;
        public readonly int K;

        public SeriesRing(long p, int k)
        {
            P = p;
            K = k;
        }

        public long Mod(long x)
        {
            long r = x % P;
            return r < 0 ? r + P : r;
        }

        public long InvScalar(long a)
        {
            return MathUtils.InvMod(a, P);
        }

        public long[] Zero()
        {
            return new long[K];
        }

        public long[] Const(long c)
        {
            long[] r = new long[K];
            r[0] = Mod(c);
            return r;
        }

        public long[] Linear(long c0, long c1)
        {
            long[] r = new long[K];
            r[0] = Mod(c0);
            if (K > 1) r[1] = Mod(c1);
            return r;
        }

        public long[] Quad(long c0, long c1, long c2)
        {
            long[] r = new long[K];
            r[0] = Mod(c0);
            if (K > 1) r[1] = Mod(c1);
            if (K > 2) r[2] = Mod(c2);
            return r;
        }

        public long[] Clone(long[] a)
        {
            long[] r = new long[K];
            Array.Copy(a, r, K);
            return r;
        }

        public long[] Add(long[] a, long[] b)
        {
            long[] r = new long[K];
            for (int i = 0; i < K; i++) r[i] = Mod(a[i] + b[i]);
            return r;
        }

        public long[] Sub(long[] a, long[] b)
        {
            long[] r = new long[K];
            for (int i = 0; i < K; i++) r[i] = Mod(a[i] - b[i]);
            return r;
        }

        public long[] Scale(long[] a, long c)
        {
            long cm = Mod(c);
            long[] r = new long[K];
            for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P;
            return r;
        }

        public long[] Mul(long[] a, long[] b)
        {
            long[] r = new long[K];
            for (int i = 0; i < K; i++)
            {
                if (a[i] == 0) continue;
                for (int j = 0; i + j < K; j++)
                {
                    r[i + j] = (r[i + j] + a[i] * b[j]) % P;
                }
            }
            return r;
        }

        public long[] Pow(long[] a, int e)
        {
            long[] res = Const(1);
            long[] b = Clone(a);
            while (e > 0)
            {
                if ((e & 1) == 1) res = Mul(res, b);
                b = Mul(b, b);
                e >>= 1;
            }
            return res;
        }

        public long[] Inv(long[] a)
        {
            MathUtils.Assert(a[0] != 0, "Series not invertible mod " + P);
            long inv0 = InvScalar(a[0]);
            long[] g = new long[K];
            g[0] = inv0;
            for (int n = 1; n < K; n++)
            {
                long acc = 0;
                for (int i = 1; i <= n; i++)
                {
                    acc = (acc + a[i] * g[n - i]) % P;
                }
                g[n] = Mod(-inv0 * acc);
            }
            return g;
        }

        // Compute f(g(S)) mod S^K, requiring g[0] == 0
        public long[] Compose(long[] f, long[] g)
        {
            MathUtils.Assert(g[0] == 0, "Compose requires g[0] == 0");
            long[] res = Const(f[0]);
            long[] gPow = Const(1);
            for (int i = 1; i < K; i++)
            {
                gPow = Mul(gPow, g);
                if (f[i] != 0)
                {
                    for (int j = i; j < K; j++)
                    {
                        res[j] = (res[j] + f[i] * gPow[j]) % P;
                    }
                }
            }
            return res;
        }

        // Revert t(S) mod S^K to S(t) mod t^K, requiring t[0] == 0, t[1] != 0
        public long[] Revert(long[] t)
        {
            MathUtils.Assert(t[0] == 0 && t[1] != 0, "Revert requires t[0]==0 and t[1]!=0");
            long inv1 = InvScalar(t[1]);
            long[] s = new long[K];
            s[1] = inv1;
            for (int d = 2; d < K; d++)
            {
                long[] comp = Compose(t, s);
                long err = comp[d];
                if (err != 0)
                {
                    s[d] = Mod(s[d] - err * inv1);
                }
            }
            long[] chk = Compose(t, s);
            MathUtils.Assert(chk[0] == 0 && chk[1] == 1, "Revert check 1");
            for (int d = 2; d < K; d++) MathUtils.Assert(chk[d] == 0, "Revert check " + d);
            return s;
        }

        public bool Equal(long[] a, long[] b)
        {
            for (int i = 0; i < K; i++) if (Mod(a[i] - b[i]) != 0) return false;
            return true;
        }

        public long EvalAt(long[] poly, long x)
        {
            long xm = Mod(x);
            long acc = 0;
            for (int i = K - 1; i >= 0; i--)
            {
                acc = (acc * xm + Mod(poly[i])) % P;
            }
            return acc;
        }
    }

    public class MacroMatrixRecord
    {
        public long P;
        public long Ell;
        public int S;
        public string Label;
        public long[,] MatTheta;      // 2*alpha_i on diag, beta_ij - alpha_i - alpha_j off-diag (mod ell-1)
        public long[,] MatThetaWithU; // 2*alpha_i - gamma_i on diag, beta_ij - alpha_i - alpha_j off-diag (mod ell-1)
    }

    public class Program
    {
        // =========================================================================
        // ATTACK 3A: Real Tate-Series Nodal Choice Audit
        // =========================================================================

        static void BuildTateCurveSeries(SeriesRing R, out long[] A4, out long[] A6, out long[] E4, out long[] E6, out long[] Delta)
        {
            int K = R.K;
            long[] s3 = R.Zero();
            long[] s5 = R.Zero();
            for (int m = 1; m < K; m++)
            {
                long sig3 = 0;
                long sig5 = 0;
                for (int d = 1; d <= m; d++)
                {
                    if (m % d == 0)
                    {
                        long d3 = (long)d * d * d;
                        sig3 += d3;
                        sig5 += d3 * d * d;
                    }
                }
                s3[m] = R.Mod(sig3);
                s5[m] = R.Mod(sig5);
            }

            A4 = R.Scale(s3, -5);
            // A6(t) = -sum_{m=1}^{K-1} (sum_{d|m} (5*d^3 + 7*d^5)/12) t^m
            A6 = R.Zero();
            for (int m = 1; m < K; m++)
            {
                long coeff = 0;
                for (int d = 1; d <= m; d++)
                {
                    if (m % d == 0)
                    {
                        long d3 = (long)d * d * d;
                        long d5 = d3 * d * d;
                        long num = 5 * d3 + 7 * d5;
                        MathUtils.Assert(num % 12 == 0, "Tate A6 integer divisibility");
                        coeff += num / 12;
                    }
                }
                A6[m] = R.Mod(-coeff);
            }

            // c4 = 1 - 48*A4, c6 = -1 + 72*A4 - 864*A6, Delta = (c4^3 - c6^2) / 1728 (if p > 3)
            E4 = R.Add(R.Const(1), R.Scale(s3, 240));
            E6 = R.Add(R.Const(1), R.Scale(s5, -504));
            long[] c4 = R.Sub(R.Const(1), R.Scale(A4, 48));
            long[] c6 = R.Add(R.Const(-1), R.Sub(R.Scale(A4, 72), R.Scale(A6, 864)));
            MathUtils.Assert(R.Equal(c4, E4), "c4 == E4");
            MathUtils.Assert(R.Equal(c6, R.Scale(E6, -1)), "c6 == -E6");

            long inv1728 = R.InvScalar(1728);
            long[] c4Cubed = R.Mul(c4, R.Mul(c4, c4));
            long[] c6Sq = R.Mul(c6, c6);
            Delta = R.Scale(R.Sub(c4Cubed, c6Sq), inv1728);
            MathUtils.Assert(Delta[0] == 0 && Delta[1] == 1, "Tate Delta(t) = t + O(t^2)");
        }

        static void Solve5EqSystem(
            SeriesRing R,
            long[] a1, long[] a2, long[] a3, long[] a4, long[] a6,
            long[] A4, long[] A6,
            out long[] gamma, out long[] w, out long[] r, out long[] z, out long[] t)
        {
            gamma = R.Const(1);
            w = R.Zero();
            r = R.Zero();
            z = R.Zero();
            t = R.Zero();

            for (int d = 1; d < R.K; d++)
            {
                // Evaluate residual F1..F5 mod S^{d+1}
                long[] f1 = R.Sub(R.Add(a1, R.Scale(w, 2)), gamma);
                long[] f2 = R.Sub(R.Add(R.Sub(a2, R.Mul(a1, w)), R.Scale(r, 3)), R.Mul(w, w));
                long[] f3 = R.Add(R.Add(a3, R.Mul(a1, r)), R.Scale(z, 2));

                long[] A4t = R.Compose(A4, t);
                long[] A6t = R.Compose(A6, t);
                long[] gam2 = R.Mul(gamma, gamma);
                long[] gam4 = R.Mul(gam2, gam2);
                long[] gam6 = R.Mul(gam4, gam2);

                // F4 = a4 + 2*a2*r + 3*r^2 - w*a3 - a1*(z + r*w) - 2*w*z - gamma^4 * A4(t)
                long[] f4 = R.Add(a4, R.Scale(R.Mul(a2, r), 2));
                f4 = R.Add(f4, R.Scale(R.Mul(r, r), 3));
                f4 = R.Sub(f4, R.Mul(w, a3));
                f4 = R.Sub(f4, R.Mul(a1, R.Add(z, R.Mul(r, w))));
                f4 = R.Sub(f4, R.Scale(R.Mul(w, z), 2));
                f4 = R.Sub(f4, R.Mul(gam4, A4t));

                // F5 = a6 + a4*r + a2*r^2 + r^3 - a3*z - a1*r*z - z^2 - gamma^6 * A6(t)
                long[] r2 = R.Mul(r, r);
                long[] f5 = R.Add(a6, R.Mul(a4, r));
                f5 = R.Add(f5, R.Mul(a2, r2));
                f5 = R.Add(f5, R.Mul(r2, r));
                f5 = R.Sub(f5, R.Mul(a3, z));
                f5 = R.Sub(f5, R.Mul(a1, R.Mul(r, z)));
                f5 = R.Sub(f5, R.Mul(z, z));
                f5 = R.Sub(f5, R.Mul(gam6, A6t));

                long e1 = f1[d], e2 = f2[d], e3 = f3[d], e4 = f4[d], e5 = f5[d];
                // Unimodular upper-triangular Jacobian back-substitution:
                // J = [[-1, 2, 0, 0, 0], [0, -1, 3, 0, 0], [0, 0, 1, 2, 0], [0, 0, 0, -1, 5], [0, 0, 0, 0, 1]]
                long dt = R.Mod(-e5);
                long dz = R.Mod(e4 + 5 * dt);
                long dr = R.Mod(-e3 - 2 * dz);
                long dw = R.Mod(e2 + 3 * dr);
                long dgam = R.Mod(e1 + 2 * dw);

                t[d] = R.Mod(t[d] + dt);
                z[d] = R.Mod(z[d] + dz);
                r[d] = R.Mod(r[d] + dr);
                w[d] = R.Mod(w[d] + dw);
                gamma[d] = R.Mod(gamma[d] + dgam);
            }

            // Full verification mod S^K
            long[] checkA4t = R.Compose(A4, t);
            long[] checkA6t = R.Compose(A6, t);
            long[] g2 = R.Mul(gamma, gamma);
            long[] g4 = R.Mul(g2, g2);
            long[] g6 = R.Mul(g4, g2);

            long[] lhs4 = R.Add(a4, R.Scale(R.Mul(a2, r), 2));
            lhs4 = R.Add(lhs4, R.Scale(R.Mul(r, r), 3));
            lhs4 = R.Sub(lhs4, R.Mul(w, a3));
            lhs4 = R.Sub(lhs4, R.Mul(a1, R.Add(z, R.Mul(r, w))));
            lhs4 = R.Sub(lhs4, R.Scale(R.Mul(w, z), 2));

            long[] rSq = R.Mul(r, r);
            long[] lhs6 = R.Add(a6, R.Mul(a4, r));
            lhs6 = R.Add(lhs6, R.Mul(a2, rSq));
            lhs6 = R.Add(lhs6, R.Mul(rSq, r));
            lhs6 = R.Sub(lhs6, R.Mul(a3, z));
            lhs6 = R.Sub(lhs6, R.Mul(a1, R.Mul(r, z)));
            lhs6 = R.Sub(lhs6, R.Mul(z, z));

            MathUtils.Assert(R.Equal(R.Add(a1, R.Scale(w, 2)), gamma), "5-eq F1 mismatch");
            MathUtils.Assert(R.Equal(R.Sub(R.Add(R.Sub(a2, R.Mul(a1, w)), R.Scale(r, 3)), R.Mul(w, w)), R.Zero()), "5-eq F2 mismatch");
            MathUtils.Assert(R.Equal(R.Add(R.Add(a3, R.Mul(a1, r)), R.Scale(z, 2)), R.Zero()), "5-eq F3 mismatch");
            MathUtils.Assert(R.Equal(lhs4, R.Mul(g4, checkA4t)), "gamma^4 A4(t(S)) invariant mismatch");
            MathUtils.Assert(R.Equal(lhs6, R.Mul(g6, checkA6t)), "gamma^6 A6(t(S)) invariant mismatch");
        }

        static long[] EvalTateX(SeriesRing R, long[] U)
        {
            int K = R.K;
            long[] Uinv = R.Inv(U);
            long[] oneMinusU = R.Sub(R.Const(1), U);
            long[] inv1mU = R.Inv(oneMinusU);
            long[] res = R.Mul(U, R.Mul(inv1mU, inv1mU));

            // Precompute U^d and U^{-d} for d = 1..K-1
            long[][] Upow = new long[K][];
            long[][] UinvPow = new long[K][];
            Upow[0] = R.Const(1);
            UinvPow[0] = R.Const(1);
            for (int d = 1; d < K; d++)
            {
                Upow[d] = R.Mul(Upow[d - 1], U);
                UinvPow[d] = R.Mul(UinvPow[d - 1], Uinv);
            }

            for (int m = 1; m < K; m++)
            {
                long[] term = R.Zero();
                for (int d = 1; d <= m; d++)
                {
                    if (m % d == 0)
                    {
                        long[] diff = R.Sub(R.Add(Upow[d], UinvPow[d]), R.Const(2));
                        term = R.Add(term, R.Scale(diff, d));
                    }
                }
                // Multiply by t^m (shift up by m)
                for (int j = 0; m + j < K; j++)
                {
                    res[m + j] = R.Mod(res[m + j] + term[j]);
                }
            }
            return res;
        }

        static long[] EvalTateY(SeriesRing R, long[] U)
        {
            int K = R.K;
            long[] Uinv = R.Inv(U);
            long[] oneMinusU = R.Sub(R.Const(1), U);
            long[] inv1mU = R.Inv(oneMinusU);
            long[] inv1mU3 = R.Mul(inv1mU, R.Mul(inv1mU, inv1mU));
            long[] res = R.Mul(R.Mul(U, U), inv1mU3);

            long[][] Upow = new long[K][];
            long[][] UinvPow = new long[K][];
            Upow[0] = R.Const(1);
            UinvPow[0] = R.Const(1);
            for (int d = 1; d < K; d++)
            {
                Upow[d] = R.Mul(Upow[d - 1], U);
                UinvPow[d] = R.Mul(UinvPow[d - 1], Uinv);
            }

            for (int m = 1; m < K; m++)
            {
                long[] term = R.Zero();
                for (int d = 1; d <= m; d++)
                {
                    if (m % d == 0)
                    {
                        long c1 = (long)d * (d - 1) / 2;
                        long c2 = (long)(d + 1) * d / 2;
                        long[] p1 = R.Scale(Upow[d], c1);
                        long[] p2 = R.Scale(UinvPow[d], c2);
                        long[] cur = R.Add(R.Sub(p1, p2), R.Const(d));
                        term = R.Add(term, cur);
                    }
                }
                for (int j = 0; m + j < K; j++)
                {
                    res[m + j] = R.Mod(res[m + j] + term[j]);
                }
            }
            return res;
        }

        // Solve X(U(t), t) == Xt(t) mod t^K starting from U(0) = u0 (u0 != 0, +-1)
        static long[] SolveUSeries(SeriesRing R, long u0, long[] Xt)
        {
            long oneMinus = R.Mod(1 - u0);
            long onePlus = R.Mod(1 + u0);
            MathUtils.Assert(R.Mod(u0) != 0 && oneMinus != 0 && onePlus != 0, "u0 must avoid 0, +-1");
            long deriv = R.Mod(onePlus * R.InvScalar(R.Mod(oneMinus * oneMinus * oneMinus)));
            long invDeriv = R.InvScalar(deriv);

            long[] U = R.Const(u0);
            for (int d = 1; d < R.K; d++)
            {
                long[] curX = EvalTateX(R, U);
                long err = R.Mod(curX[d] - Xt[d]);
                if (err != 0)
                {
                    U[d] = R.Mod(U[d] - err * invDeriv);
                }
            }
            return U;
        }

        // Hensel solve y(S)^2 + a1(S) x(S) y(S) + a3(S) y(S) = x(S)^3 + a2(S) x(S)^2 + a4(S) x(S) + a6(S)
        static long[] HenselYOnES(
            SeriesRing R,
            long[] a1, long[] a2, long[] a3, long[] a4, long[] a6,
            long[] xS, long y0)
        {
            long[] yS = R.Const(y0);
            long x0 = xS[0];
            long fy0 = R.Mod(2 * y0 + a1[0] * x0 + a3[0]);
            long invFy0 = R.InvScalar(fy0);

            long[] x2 = R.Mul(xS, xS);
            long[] x3 = R.Mul(x2, xS);
            long[] rhs = R.Add(R.Add(x3, R.Mul(a2, x2)), R.Add(R.Mul(a4, xS), a6));
            long[] linYCoeff = R.Add(R.Mul(a1, xS), a3);

            for (int d = 1; d < R.K; d++)
            {
                long[] lhs = R.Add(R.Mul(yS, yS), R.Mul(linYCoeff, yS));
                long err = R.Mod(lhs[d] - rhs[d]);
                if (err != 0)
                {
                    yS[d] = R.Mod(yS[d] - err * invFy0);
                }
            }
            return yS;
        }

        // Evaluate Theta(U_series, t) mod t^K in F_ell[[t]]/(t^K)
        static long[] EvalThetaSeries(SeriesRing Rell, long[] Uell)
        {
            int K = Rell.K;
            long[] Uinv = Rell.Inv(Uell);
            long[] theta = Rell.Sub(Rell.Const(1), Uell);

            for (int n = 1; n < K; n++)
            {
                long[] tnU = Rell.Zero();
                long[] tnUinv = Rell.Zero();
                long[] tn = Rell.Zero();
                tn[n] = 1;
                for (int j = 0; n + j < K; j++)
                {
                    tnU[n + j] = Uell[j];
                    tnUinv[n + j] = Uinv[j];
                }
                long[] num1 = Rell.Sub(Rell.Const(1), tnU);
                long[] num2 = Rell.Sub(Rell.Const(1), tnUinv);
                long[] den1 = Rell.Sub(Rell.Const(1), tn);
                long[] denInv = Rell.Inv(Rell.Mul(den1, den1));
                long[] factor = Rell.Mul(Rell.Mul(num1, num2), denInv);
                theta = Rell.Mul(theta, factor);
            }
            return theta;
        }

        // Direct product evaluation Theta(uHat, lam) = (1-uHat) * prod_{n=1}^{K-1} (1-lam^n uHat)(1-lam^n uHat^-1)/(1-lam^n)^2 mod ell
        static long EvalThetaProductAtNode(long uHat, long lam, long ell, int K)
        {
            long p = ell;
            long u = MathUtils.Mod(uHat, p);
            long uInv = MathUtils.InvMod(u, p);
            long res = MathUtils.Mod(1 - u, p);
            long lamPow = 1;
            for (int n = 1; n < K; n++)
            {
                lamPow = (lamPow * lam) % p;
                long den1 = MathUtils.Mod(1 - lamPow, p);
                if (den1 == 0) return -1; // invalid node order < K
                long n1 = MathUtils.Mod(1 - lamPow * u, p);
                long n2 = MathUtils.Mod(1 - lamPow * uInv, p);
                long denInv = MathUtils.InvMod((den1 * den1) % p, p);
                res = (((res * n1) % p) * n2 % p) * denInv % p;
            }
            return res;
        }

        static long[] LiftSeriesModEll(long[] seriesFp, long p, long ell, bool centered)
        {
            long[] outS = new long[seriesFp.Length];
            for (int i = 0; i < seriesFp.Length; i++)
            {
                long v = seriesFp[i];
                if (centered && v > p / 2) v -= p;
                outS[i] = MathUtils.Mod(v, ell);
            }
            return outS;
        }

        static int[] BuildDlogTable(long ell, out long primRoot)
        {
            primRoot = MathUtils.FindPrimitiveRoot(ell);
            int[] dlog = new int[ell];
            for (int i = 0; i < ell; i++) dlog[i] = -1;
            long cur = 1;
            for (int k = 0; k < ell - 1; k++)
            {
                dlog[cur] = k;
                cur = (cur * primRoot) % ell;
            }
            return dlog;
        }

        static long[] ComputeMacroAuditRanks(
            long p, long beta, List<Point> curvePts,
            long ell, int[] dlog, long rho,
            long[] A4, long[] A6, long[] gammaS, long[] wS, long[] rS, long[] zS, long[] St,
            SeriesRing Rp, SeriesRing Rell,
            Point[] Rpts, long[] uChoices, string stratName,
            bool useSeriesFirst, long lamNode,
            out MacroMatrixRecord exported)
        {
            int s = Rpts.Length;
            int K = Rp.K;
            long[][] Ulist = new long[s][];

            long[] gammaT = Rp.Compose(gammaS, St);
            long[] rT = Rp.Compose(rS, St);
            long[] gammaT2 = Rp.Mul(gammaT, gammaT);
            long[] invGammaT2 = Rp.Inv(gammaT2);
            long[] a1S = Rp.Linear(1, -1);
            long[] zeroS = Rp.Zero();
            long[] a6S = Rp.Quad(0, 1, 6); // S(1-S) + 7*S^2 = S + 6*S^2 -> S=0: 0, S=1: 7, a6'(0)=1

            for (int j = 0; j < s; j++)
            {
                long uj = Rp.Mod(uChoices[j]);
                long oneM = Rp.Mod(1 - uj);
                long xj0 = Rp.Mod(uj * Rp.InvScalar(oneM * oneM % p));
                long yj0 = Rp.Mod((uj * uj % p) * Rp.InvScalar((oneM * oneM % p) * oneM % p));

                // Linear interpolation x_j(S) = (1-S) * x_{j,0} + S * x(R_j)
                long[] xjS = Rp.Linear(xj0, Rpts[j].X - xj0);
                long[] yjS = HenselYOnES(Rp, a1S, zeroS, zeroS, zeroS, a6S, xjS, yj0);

                // Transform to Tate coordinates X_j(t), Y_j(t)
                long[] xjT = Rp.Compose(xjS, St);
                long[] XjT = Rp.Mul(Rp.Sub(xjT, rT), invGammaT2);

                long[] UjT = SolveUSeries(Rp, uj, XjT);
                Ulist[j] = UjT;

                // Verify X(U_j, t) == X_j(t) and Y_j^2 + X_j Y_j == X_j^3 + A4 X_j + A6 mod t^K
                long[] Xcheck = EvalTateX(Rp, UjT);
                long[] Ycheck = EvalTateY(Rp, UjT);
                MathUtils.Assert(Rp.Equal(Xcheck, XjT), "X(U_j, t) mismatch");

                long[] lhsCurve = Rp.Add(Rp.Mul(Ycheck, Ycheck), Rp.Mul(Xcheck, Ycheck));
                long[] X2 = Rp.Mul(Xcheck, Xcheck);
                long[] rhsCurve = Rp.Add(Rp.Mul(X2, Xcheck), Rp.Add(Rp.Mul(A4, Xcheck), A6));
                MathUtils.Assert(Rp.Equal(lhsCurve, rhsCurve), "Tate curve equation check failed mod t^K");

                // Also verify full Y(U_j, t) == Y_j(t) mod t^K from y_j(S) = gamma^3 Y_j + w gamma^2 X_j + z
                long[] yjT = Rp.Compose(yjS, St);
                long[] wT = Rp.Compose(wS, St);
                long[] zT = Rp.Compose(zS, St);
                long[] gammaT3 = Rp.Mul(gammaT2, gammaT);
                long[] YjT_expected = Rp.Mul(Rp.Sub(Rp.Sub(yjT, Rp.Mul(wT, Rp.Mul(gammaT2, XjT))), zT), Rp.Inv(gammaT3));
                MathUtils.Assert(Rp.Equal(Ycheck, YjT_expected), "Y(U_j, t) != Y_j(t) mod t^K");
            }

            // Lift U_j(t) to F_ell[[t]]/(t^K)
            long[][] Uell = new long[s][];
            for (int j = 0; j < s; j++)
            {
                Uell[j] = LiftSeriesModEll(Ulist[j], p, ell, false);
                MathUtils.Assert(Uell[j][0] != 0 && Uell[j][0] != 1, "Invalid lifted U_j(0) mod ell");
            }

            // Evaluate Theta(U_j, lam) and Theta(U_i U_j, lam) at lamNode (0 for u-limit, nonzero for lambda != 0)
            long modM = ell - 1;
            long[] alpha = new long[s];
            long[] gammaLog = new long[s];
            long[,] betaMat = new long[s, s];

            for (int j = 0; j < s; j++)
            {
                long uVal = Rell.EvalAt(Uell[j], lamNode);
                if (uVal == 0) { exported = null; return null; }
                gammaLog[j] = dlog[uVal];

                long thVal;
                if (lamNode == 0)
                {
                    thVal = MathUtils.Mod(1 - uVal, ell);
                }
                else if (useSeriesFirst)
                {
                    long[] thSeries = EvalThetaSeries(Rell, Uell[j]);
                    thVal = Rell.EvalAt(thSeries, lamNode);
                }
                else
                {
                    thVal = EvalThetaProductAtNode(uVal, lamNode, ell, K);
                }
                if (thVal <= 0) { exported = null; return null; }
                alpha[j] = dlog[thVal];
            }

            for (int i = 0; i < s; i++)
            {
                for (int j = i + 1; j < s; j++)
                {
                    long[] Uij = Rell.Mul(Uell[i], Uell[j]);
                    long thVal;
                    if (lamNode == 0)
                    {
                        long uij0 = Uij[0];
                        thVal = MathUtils.Mod(1 - uij0, ell);
                    }
                    else if (useSeriesFirst)
                    {
                        long[] thSeries = EvalThetaSeries(Rell, Uij);
                        thVal = Rell.EvalAt(thSeries, lamNode);
                    }
                    else
                    {
                        long uijVal = Rell.EvalAt(Uij, lamNode);
                        if (uijVal == 0) { exported = null; return null; }
                        thVal = EvalThetaProductAtNode(uijVal, lamNode, ell, K);
                    }
                    if (thVal <= 0) { exported = null; return null; }
                    long b = dlog[thVal];
                    betaMat[i, j] = b;
                    betaMat[j, i] = b;
                }
            }

            long[,] Mtheta = new long[s, s];
            long[,] MwithU = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                Mtheta[i, i] = MathUtils.Mod(2 * alpha[i], modM);
                MwithU[i, i] = MathUtils.Mod(2 * alpha[i] - gammaLog[i], modM);
                for (int j = i + 1; j < s; j++)
                {
                    long off = MathUtils.Mod(betaMat[i, j] - alpha[i] - alpha[j], modM);
                    Mtheta[i, j] = off;
                    Mtheta[j, i] = off;
                    MwithU[i, j] = off;
                    MwithU[j, i] = off;
                }
            }

            exported = new MacroMatrixRecord();
            exported.P = p;
            exported.Ell = ell;
            exported.S = s;
            exported.Label = stratName;
            exported.MatTheta = Mtheta;
            exported.MatThetaWithU = MwithU;

            long rkQ_T = MathUtils.ExactRankOverQ(Mtheta);
            long rk2_T = MathUtils.RankModPrime(Mtheta, 2);
            long rk3_T = (modM % 3 == 0) ? MathUtils.RankModPrime(Mtheta, 3) : -1;
            long rkQ_U = MathUtils.ExactRankOverQ(MwithU);
            long rk2_U = MathUtils.RankModPrime(MwithU, 2);
            long rk3_U = (modM % 3 == 0) ? MathUtils.RankModPrime(MwithU, 3) : -1;

            return new long[] { rkQ_T, rk2_T, rk3_T, rkQ_U, rk2_U, rk3_U };
        }

        static List<MacroMatrixRecord> RunAttack3A()
        {
            Console.WriteLine("===================================================================================");
            Console.WriteLine("ATTACK 3A: REAL TATE-SERIES NODAL CHOICE AUDIT (tate.tex Sec 6.1-6.3, y^2 = x^3 + 7)");
            Console.WriteLine("===================================================================================");

            int K = 16;
            long[] primesP = new long[] { 43, 67, 103 };
            long[] primesEll = new long[] { 97, 193, 257 };
            List<MacroMatrixRecord> exportedFor3C = new List<MacroMatrixRecord>();

            foreach (long p in primesP)
            {
                SeriesRing Rp = new SeriesRing(p, K);
                long[] A4, A6, E4, E6, Delta;
                BuildTateCurveSeries(Rp, out A4, out A6, out E4, out E6, out Delta);

                // E_S: y^2 + (1-S) x y = x^3 + S(1-S) + 7 S^2 = x^3 + S + 6 S^2
                long[] a1S = Rp.Linear(1, -1);
                long[] zeroS = Rp.Zero();
                long[] a6S = Rp.Quad(0, 1, 6);

                long[] gammaS, wS, rS, zS, tS;
                Solve5EqSystem(Rp, a1S, zeroS, zeroS, zeroS, a6S, A4, A6, out gammaS, out wS, out rS, out zS, out tS);

                // Verify t(S) = -S + O(S^2)
                MathUtils.Assert(tS[0] == 0 && tS[1] == Rp.Mod(-1), "t(S) != -S + O(S^2)");

                // Verify c4, c6, Delta invariants: c4(E_S) == gamma^4 c4(E_t(S)), c6(E_S) == gamma^6 c6(E_t(S)), Delta(E_S) == gamma^12 Delta(E_t(S))
                long[] b2S = Rp.Mul(a1S, a1S);
                long[] b6S = Rp.Scale(a6S, 4);
                long[] b8S = Rp.Mul(b2S, a6S);
                long[] c4S = Rp.Mul(b2S, b2S);
                long[] c6S = Rp.Sub(Rp.Scale(Rp.Mul(b2S, Rp.Mul(b2S, b2S)), -1), Rp.Scale(b6S, 216));
                long[] deltaS = Rp.Sub(Rp.Scale(Rp.Mul(Rp.Mul(b2S, b2S), b8S), -1), Rp.Scale(Rp.Mul(b6S, b6S), 27));

                long[] g2 = Rp.Mul(gammaS, gammaS);
                long[] g4 = Rp.Mul(g2, g2);
                long[] g6 = Rp.Mul(g4, g2);
                long[] g12 = Rp.Mul(g6, g6);

                MathUtils.Assert(Rp.Equal(c4S, Rp.Mul(g4, Rp.Compose(E4, tS))), "c4 invariant mismatch");
                MathUtils.Assert(Rp.Equal(c6S, Rp.Mul(g6, Rp.Scale(Rp.Compose(E6, tS), -1))), "c6 invariant mismatch");
                MathUtils.Assert(Rp.Equal(deltaS, Rp.Mul(g12, Rp.Compose(Delta, tS))), "Delta invariant mismatch");

                long[] St = Rp.Revert(tS);
                Console.WriteLine("[PASS] p={0}: 5-eq unimodular Tate system solved mod S^{1}, t(S) = -S + {2}*S^2 + {3}*S^3 + ..., all (A4, A6, c4, c6, Delta) invariants matched!",
                    p, K, tS[2], tS[3]);
            }

            // Now run full nodal choice + bilinear matrix rank audit across p, ell, s in {4, 6}, strategies (i), (ii), (iii)
            Console.WriteLine("\nMatrix Rank Audit: M_macro (diag 2*alpha_i vs 2*alpha_i-gamma_i; off-diag beta_ij-alpha_i-alpha_j)");
            Console.WriteLine("Format of ranks: rkQ / rk2 / rk3 (or - if 3 nmid ell-1) for [M_theta | M_withU]");
            Console.WriteLine("  p  | ell | s | Strategy                    | t=0 (u-limit) [T | U]   | lam!=0 (series) [T | U] | lam!=0 (prod) [T | U]");
            Console.WriteLine("-----+-----+---+-----------------------------+-------------------------+-------------------------+-----------------------");

            foreach (long p in primesP)
            {
                EllipticCurveModP E = new EllipticCurveModP(p, 0, 7);
                long beta = 2;
                while (beta < p && (beta * beta + beta + 1) % p != 0) beta++;
                MathUtils.Assert(beta < p, "GLV beta not found");

                List<Point> allPts = E.AllAffinePoints();
                // Pick 3 GLV-independent orbits (R_1, phi(R_1), R_2, phi(R_2), R_3, phi(R_3)) with pairwise distinct X
                List<Point> orbitSeeds = new List<Point>();
                HashSet<long> usedX = new HashSet<long>();
                foreach (Point pt in allPts)
                {
                    if (pt.Y == 0) continue;
                    long x0 = pt.X;
                    long x1 = (beta * x0) % p;
                    long x2 = (beta * x1) % p;
                    if (x0 == x1 || x0 == x2 || x1 == x2) continue;
                    if (usedX.Contains(x0) || usedX.Contains(x1) || usedX.Contains(x2)) continue;
                    orbitSeeds.Add(pt);
                    usedX.Add(x0); usedX.Add(x1); usedX.Add(x2);
                    if (orbitSeeds.Count == 3) break;
                }
                MathUtils.Assert(orbitSeeds.Count == 3, "Need 3 distinct GLV orbits");

                SeriesRing Rp = new SeriesRing(p, K);
                long[] A4, A6, E4, E6, Delta;
                BuildTateCurveSeries(Rp, out A4, out A6, out E4, out E6, out Delta);
                long[] a1S = Rp.Linear(1, -1);
                long[] zeroS = Rp.Zero();
                long[] a6S = Rp.Quad(0, 1, 6);
                long[] gammaS, wS, rS, zS, tS;
                Solve5EqSystem(Rp, a1S, zeroS, zeroS, zeroS, a6S, A4, A6, out gammaS, out wS, out rS, out zS, out tS);
                long[] St = Rp.Revert(tS);

                foreach (long ell in primesEll)
                {
                    SeriesRing Rell = new SeriesRing(ell, K);
                    long rho;
                    int[] dlog = BuildDlogTable(ell, out rho);

                    int[] sList = new int[] { 4, 6 };
                    foreach (int s in sList)
                    {
                        int half = s / 2;
                        Point[] R_glv = new Point[s];
                        for (int k = 0; k < half; k++)
                        {
                            R_glv[k] = orbitSeeds[k];
                            R_glv[half + k] = Point.Affine((beta * orbitSeeds[k].X) % p, orbitSeeds[k].Y);
                        }
                        // For strategies (i) and (ii) pick s points with distinct X (can also reuse R_glv which has distinct X)
                        Point[] R_base = (Point[])R_glv.Clone();

                        // Strategy (i): Random valid u_j (distinct from 0, +-1, and u_i != u_j^{+-1} mod p, also != 0,1 mod ell)
                        long[] uRand = new long[s];
                        Random rng = new Random((int)(p * 131 + ell * 17 + s));
                        HashSet<long> usedU = new HashSet<long>();
                        for (int j = 0; j < s; j++)
                        {
                            while (true)
                            {
                                long cand = rng.Next(2, (int)p - 1);
                                long invCand = MathUtils.InvMod(cand, p);
                                if (cand == p - 1) continue;
                                if (cand % ell == 0 || cand % ell == 1) continue;
                                long betaCand = (beta * cand) % p;
                                if (betaCand <= 1 || betaCand == p - 1 || betaCand % ell <= 1) continue;
                                if (usedU.Contains(cand) || usedU.Contains(invCand)) continue;
                                bool badPair = false;
                                foreach (long prevU in usedU)
                                {
                                    if ((cand * prevU) % ell == 1) { badPair = true; break; }
                                }
                                if (badPair) continue;
                                uRand[j] = cand;
                                usedU.Add(cand);
                                break;
                            }
                        }

                        // Strategy (ii): Geometric u_j = 2^j mod p (ord_p(2) >= 14 > 2s for p in {43, 67, 103})
                        long[] uGeom2 = new long[s];
                        long cur2 = 1;
                        for (int j = 0; j < s; j++)
                        {
                            cur2 = (cur2 * 2) % p;
                            uGeom2[j] = cur2;
                        }

                        // Strategy (ii-b): Geometric u_j = u0^j mod p that wraps mod p (find smallest u0 >= 3 with ord_p(u0) > 2s)
                        long u0Wrap = 3;
                        while (true)
                        {
                            bool ok = true;
                            HashSet<long> seen = new HashSet<long>();
                            long cur = 1;
                            for (int j = 0; j < s; j++)
                            {
                                cur = (cur * u0Wrap) % p;
                                if (cur <= 1 || cur == p - 1 || cur % ell <= 1 || seen.Contains(cur) || seen.Contains(MathUtils.InvMod(cur, p)))
                                {
                                    ok = false; break;
                                }
                                seen.Add(cur);
                            }
                            if (ok) break;
                            u0Wrap++;
                        }
                        long[] uGeomWrap = new long[s];
                        {
                            long cur = 1;
                            for (int j = 0; j < s; j++) { cur = (cur * u0Wrap) % p; uGeomWrap[j] = cur; }
                        }

                        // Strategy (iii-a): GLV-paired with u_{half+k} = u_k
                        long[] uGlvEq = new long[s];
                        for (int k = 0; k < half; k++)
                        {
                            uGlvEq[k] = uRand[k];
                            uGlvEq[half + k] = uRand[k];
                        }

                        // Strategy (iii-b): GLV-paired with u_{half+k} = beta * u_k mod p
                        long[] uGlvBeta = new long[s];
                        for (int k = 0; k < half; k++)
                        {
                            uGlvBeta[k] = uRand[k];
                            uGlvBeta[half + k] = (beta * uRand[k]) % p;
                        }

                        string[] stratNames = new string[] {
                            "(i) Random valid u_j",
                            "(ii-a) Geom u_j = 2^j mod p",
                            string.Format("(ii-b) Geom u_j = {0}^j mod p", u0Wrap),
                            "(iii-a) GLV u_{k+s/2} = u_k",
                            "(iii-b) GLV u_{k+s/2} = b*u_k"
                        };
                        long[][] stratUs = new long[][] { uRand, uGeom2, uGeomWrap, uGlvEq, uGlvBeta };
                        Point[][] stratPts = new Point[][] { R_base, R_base, R_base, R_glv, R_glv };

                        for (int si = 0; si < stratNames.Length; si++)
                        {
                            MacroMatrixRecord rec0, recSer, recProd;
                            long[] rk0 = ComputeMacroAuditRanks(p, beta, allPts, ell, dlog, rho, A4, A6, gammaS, wS, rS, zS, St, Rp, Rell,
                                stratPts[si], stratUs[si], stratNames[si], true, 0, out rec0);

                            // Search independently for first valid nonzero node lam for series-first and product evaluations
                            long[] rkSer = null;
                            long[] rkProd = null;
                            recSer = null; recProd = null;
                            for (int e = 1; e < (int)ell - 1; e++)
                            {
                                long candLam = MathUtils.PowMod(rho, e, ell);
                                if (rkSer == null)
                                {
                                    MacroMatrixRecord tmpRec;
                                    long[] t1 = ComputeMacroAuditRanks(p, beta, allPts, ell, dlog, rho, A4, A6, gammaS, wS, rS, zS, St, Rp, Rell,
                                        stratPts[si], stratUs[si], stratNames[si], true, candLam, out tmpRec);
                                    if (t1 != null) { rkSer = t1; recSer = tmpRec; }
                                }
                                if (rkProd == null && MathUtils.Gcd(e, ell - 1) <= (ell - 1) / K)
                                {
                                    MacroMatrixRecord tmpRec2;
                                    long[] t2 = ComputeMacroAuditRanks(p, beta, allPts, ell, dlog, rho, A4, A6, gammaS, wS, rS, zS, St, Rp, Rell,
                                        stratPts[si], stratUs[si], stratNames[si], false, candLam, out tmpRec2);
                                    if (t2 != null) { rkProd = t2; recProd = tmpRec2; }
                                }
                                if (rkSer != null && rkProd != null) break;
                            }

                            // Record actual observed ranks at t=0 and lam!=0 without pre-assuming a rank drop!

                            if (p == 67 && ell == 193 && si == 0 && recSer != null)
                            {
                                exportedFor3C.Add(recSer);
                            }

                            Console.WriteLine(" {0,3} | {1,3} | {2,1} | {3,-27} | {4} | {5} | {6}",
                                p, ell, s, stratNames[si],
                                FormatRankPair(rk0), FormatRankPair(rkSer), FormatRankPair(rkProd));
                        }
                    }
                }

                // Also export an s=4 and s=6 matrix mod ell=211 (so q=5 | ell-1) for Attack 3C testing on actual M mod 5!
                if (p == 67)
                {
                    long ell211 = 211;
                    SeriesRing R211 = new SeriesRing(ell211, K);
                    long rho211;
                    int[] dlog211 = BuildDlogTable(ell211, out rho211);
                    foreach (int s in new int[] { 4, 6 })
                    {
                        Point[] pts = new Point[s];
                        for (int k = 0; k < s / 2; k++)
                        {
                            pts[k] = orbitSeeds[k];
                            pts[s / 2 + k] = Point.Affine((beta * orbitSeeds[k].X) % p, orbitSeeds[k].Y);
                        }
                        long[] uArr = new long[s];
                        for (int j = 0; j < s; j++) uArr[j] = 3 + 4 * j;
                        MacroMatrixRecord rec211;
                        ComputeMacroAuditRanks(p, beta, allPts, ell211, dlog211, rho211, A4, A6, gammaS, wS, rS, zS, St, Rp, R211,
                            pts, uArr, "Actual M_macro (p=67, ell=211)", true, rho211, out rec211);
                        if (rec211 != null) exportedFor3C.Add(rec211);
                    }
                }
            }

            Console.WriteLine("[PASS] Attack 3A complete: Tate power series verified exact mod S^16 and mod t^16; ranks audited across p, ell, s, and strategies.");
            return exportedFor3C;
        }

        static string FormatRankPair(long[] rk)
        {
            if (rk == null) return "N/A";
            string r3T = rk[2] >= 0 ? rk[2].ToString() : "-";
            string r3U = rk[5] >= 0 ? rk[5].ToString() : "-";
            return string.Format("{0}/{1}/{2,-1} | {3}/{4}/{5,-1}", rk[0], rk[1], r3T, rk[3], rk[4], r3U);
        }

        // =========================================================================
        // ATTACK 3B: Smooth-Shifted Auxiliary Prime ell Splitting
        // =========================================================================

        static void Dft1D(Complex[] a, bool inverse)
        {
            int n = a.Length;
            Complex[] outArr = new Complex[n];
            double sign = inverse ? 1.0 : -1.0;
            for (int k = 0; k < n; k++)
            {
                Complex acc = Complex.Zero;
                for (int j = 0; j < n; j++)
                {
                    double ang = sign * 2.0 * Math.PI * ((j * k) % n) / n;
                    acc += a[j] * new Complex(Math.Cos(ang), Math.Sin(ang));
                }
                if (inverse) acc /= n;
                outArr[k] = acc;
            }
            Array.Copy(outArr, a, n);
        }

        static void RunAttack3B()
        {
            Console.WriteLine("\n===================================================================================");
            Console.WriteLine("ATTACK 3B: SMOOTH-SHIFTED AUXILIARY PRIME ell SPLITTING (ell - 1 = 2^a * 3^b)");
            Console.WriteLine("===================================================================================");
            Console.WriteLine("  ell | ell-1 |  2^a  | 3^b | Grid Points | CRT Lookup Mismatches | 2D CRT-DFT Max Err | Radix-2/3 Speedup Note");
            Console.WriteLine("------+-------+-------+-----+-------------+-----------------------+--------------------+-----------------------");

            long[] ells = new long[] { 97, 193, 257, 769 };
            foreach (long ell in ells)
            {
                long M = ell - 1;
                long pow2 = 1;
                long tmp = M;
                while ((tmp & 1) == 0) { pow2 <<= 1; tmp >>= 1; }
                long pow3 = tmp; // 1 or 3

                // Verify M = 2^a * 3^b
                long chk3 = pow3;
                while (chk3 % 3 == 0) chk3 /= 3;
                MathUtils.Assert(chk3 == 1 && pow2 * pow3 == M, "Smoothness check");

                long inv3Mod2 = (pow3 == 1) ? 1 : MathUtils.InvMod(pow3, pow2);
                long inv2Mod3 = (pow3 == 1) ? 0 : MathUtils.InvMod(pow2, pow3);

                // Build realistic table f[r] in C for r in [0, M-1] derived from discrete-log Theta(rho^r, lam0) mod ell
                long rho = MathUtils.FindPrimitiveRoot(ell);
                long lam0 = (rho * rho) % ell;
                Complex[] fTable = new Complex[M];
                long[] fExactInt = new long[M];
                long curU = 1;
                for (long r = 0; r < M; r++)
                {
                    long th = EvalThetaProductAtNode(curU == 1 ? 2 : curU, lam0, ell, 12);
                    fExactInt[r] = th;
                    fTable[r] = new Complex(Math.Cos(2.0 * Math.PI * th / ell), Math.Sin(2.0 * Math.PI * th / ell));
                    curU = (curU * rho) % ell;
                }

                // Build 2D table F2D[r2, r3] = fTable[CRT(r2, r3)] and take 2D DFT fHat[xi2, xi3]
                int n2 = (int)pow2;
                int n3 = (int)pow3;
                Complex[,] fHat = new Complex[n2, n3];
                for (int r3 = 0; r3 < n3; r3++)
                {
                    Complex[] col = new Complex[n2];
                    for (int r2 = 0; r2 < n2; r2++)
                    {
                        long crtR = (n3 == 1)
                            ? r2
                            : ((r2 * pow3 % M) * inv3Mod2 + (r3 * pow2 % M) * inv2Mod3) % M;
                        col[r2] = fTable[crtR];
                    }
                    Dft1D(col, false); // forward DFT over Z_{2^a}
                    for (int xi2 = 0; xi2 < n2; xi2++) fHat[xi2, r3] = col[xi2];
                }
                for (int xi2 = 0; xi2 < n2; xi2++)
                {
                    Complex[] row = new Complex[n3];
                    for (int r3 = 0; r3 < n3; r3++) row[r3] = fHat[xi2, r3];
                    Dft1D(row, false); // forward DFT over Z_{3^b}
                    for (int xi3 = 0; xi3 < n3; xi3++) fHat[xi2, xi3] = row[xi3] / M;
                }

                // Evaluate a 4D quadratic phase P(z) mod (ell-1) on a macro grid z in [-4, 4]^4 (9^4 = 6,561 points)
                long[,] Q = new long[,] {
                    { 17, 5, -9, 11 },
                    { 5, 23, 7, -3 },
                    { -9, 7, 13, 19 },
                    { 11, -3, 19, 31 }
                };
                long[] L = new long[] { 3, -7, 11, 5 };
                long c0 = 19;

                long mismatches = 0;
                double maxDftErr = 0.0;
                int gridPoints = 0;
                int box = (ell <= 257) ? 3 : 2; // 7^4 = 2401 or 5^4 = 625 points so 2D DFT eval stays fast

                for (int z0 = -box; z0 <= box; z0++)
                for (int z1 = -box; z1 <= box; z1++)
                for (int z2 = -box; z2 <= box; z2++)
                for (int z3 = -box; z3 <= box; z3++)
                {
                    gridPoints++;
                    int[] z = new int[] { z0, z1, z2, z3 };
                    long pFull = c0;
                    long p2 = c0;
                    long p3 = c0;
                    for (int i = 0; i < 4; i++)
                    {
                        pFull += L[i] * z[i];
                        p2 += L[i] * z[i];
                        p3 += L[i] * z[i];
                        for (int j = 0; j < 4; j++)
                        {
                            long term = Q[i, j] * z[i] * z[j];
                            pFull += term;
                            p2 += term;
                            p3 += term;
                        }
                    }
                    long rFull = MathUtils.Mod(pFull, M);
                    long r2 = MathUtils.Mod(p2, pow2);
                    long r3 = (pow3 == 1) ? 0 : MathUtils.Mod(p3, pow3);

                    long rCrt = (pow3 == 1)
                        ? r2
                        : ((r2 * pow3 % M) * inv3Mod2 + (r3 * pow2 % M) * inv2Mod3) % M;
                    if (rCrt != rFull || fExactInt[rCrt] != fExactInt[rFull]) mismatches++;

                    // Verify independent 2D phase reconstruction: sum_{xi2, xi3} fHat(xi2, xi3) * e(xi2*r2/2^a + xi3*r3/3^b)
                    // Spot check every 15th point to keep runtime crisp while still verifying dozens of points!
                    if ((gridPoints % 15) == 1)
                    {
                        Complex rec = Complex.Zero;
                        for (int xi2 = 0; xi2 < n2; xi2++)
                        {
                            Complex ph2 = MathUtils.Phase((double)((xi2 * r2) % pow2) / pow2);
                            for (int xi3 = 0; xi3 < n3; xi3++)
                            {
                                Complex ph3 = (n3 == 1) ? Complex.One : MathUtils.Phase((double)((xi3 * r3) % pow3) / pow3);
                                rec += fHat[xi2, xi3] * ph2 * ph3;
                            }
                        }
                        double err = Complex.Abs(rec - fTable[rFull]);
                        if (err > maxDftErr) maxDftErr = err;
                    }
                }

                MathUtils.Assert(mismatches == 0, "CRT lookup mismatches > 0");
                MathUtils.Assert(maxDftErr < 1e-10, "2D CRT-DFT error too large: " + maxDftErr);
                string note = (pow3 == 1) ? "Pure 2^a (zero odd prime!)" : string.Format("Pure 2^a x mod {0}", pow3);
                Console.WriteLine(" {0,4} | {1,5} | {2,5} | {3,3} | {4,11} | {5,21} | {6,18:E3} | {7}",
                    ell, M, pow2, pow3, gridPoints, mismatches, maxDftErr, note);
            }
            Console.WriteLine("[PASS] Attack 3B complete: Exact CRT splitting and 2D CRT-DFT phase decoupling verified with 0 mismatches!");
        }

        // =========================================================================
        // ATTACK 3C: Witt / Chevalley-Warning Isotropic Subspace Poisson Collapse
        // =========================================================================

        // Exact maximal totally isotropic subspace solver for symmetric M over F_m (odd prime m)
        static long[,] FindMaximalIsotropicSubspace(long[,] M_in, long m, out int rankM, out int rIso)
        {
            int s = M_in.GetLength(0);
            long[,] G = new long[s, s];
            long[,] B = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                B[i, i] = 1;
                for (int j = 0; j < s; j++) G[i, j] = MathUtils.Mod(M_in[i, j], m);
            }

            // Step 1: Congruent diagonalization on G, tracking basis B (columns = basis vectors)
            int nondeg = s;
            for (int i = 0; i < s; i++)
            {
                int piv = -1;
                for (int j = i; j < s; j++)
                {
                    if (G[j, j] != 0) { piv = j; break; }
                }
                if (piv < 0)
                {
                    // Search off-diagonal pair a < b with G[a, b] != 0
                    int pa = -1, pb = -1;
                    for (int a = i; a < s && pa < 0; a++)
                        for (int b = a + 1; b < s; b++)
                            if (G[a, b] != 0) { pa = a; pb = b; break; }
                    if (pa < 0)
                    {
                        nondeg = i;
                        break;
                    }
                    SwapBasisAndGram(B, G, i, pa);
                    if (pb == i) pb = pa; // just in case
                    SwapBasisAndGram(B, G, i + 1, pb);
                    // col i += col (i+1), row i += row (i+1) -> G[i,i] = 2 * G[i, i+1] != 0 mod m
                    AddColRowGram(B, G, i, i + 1, 1, m);
                    piv = i;
                }
                else
                {
                    SwapBasisAndGram(B, G, i, piv);
                }

                long invDiag = MathUtils.InvMod(G[i, i], m);
                for (int j = i + 1; j < s; j++)
                {
                    if (G[j, i] == 0) continue;
                    long f = MathUtils.Mod(-G[j, i] * invDiag, m);
                    AddColRowGram(B, G, j, i, f, m);
                }
            }
            rankM = nondeg;

            // Collect radical vectors (columns nondeg .. s-1)
            List<long[]> isoBasis = new List<long[]>();
            for (int i = nondeg; i < s; i++)
            {
                long[] v = new long[s];
                for (int r = 0; r < s; r++) v[r] = B[r, i];
                isoBasis.Add(v);
            }

            // Step 2: Iteratively peel hyperbolic planes from the non-degenerate block (size curDim)
            int curDim = nondeg;
            long[][] curCols = new long[curDim][];
            long[] curDiag = new long[curDim];
            for (int i = 0; i < curDim; i++)
            {
                curCols[i] = new long[s];
                for (int r = 0; r < s; r++) curCols[i][r] = B[r, i];
                curDiag[i] = G[i, i];
            }

            while (curDim >= 2)
            {
                long[] isoVec = null;
                if (curDim == 2)
                {
                    long minusD0D1 = MathUtils.Mod(-curDiag[0] * curDiag[1], m);
                    if (MathUtils.Legendre(minusD0D1, m) != 1)
                    {
                        break; // Anisotropic 2-plane!
                    }
                    long target = MathUtils.Mod(-curDiag[0] * MathUtils.InvMod(curDiag[1], m), m);
                    long x = 0;
                    for (long c = 1; c < m; c++)
                    {
                        if ((c * c) % m == target) { x = c; break; }
                    }
                    isoVec = new long[s];
                    for (int r = 0; r < s; r++) isoVec[r] = MathUtils.Mod(curCols[0][r] + x * curCols[1][r], m);
                    isoBasis.Add(isoVec);
                    break;
                }
                else
                {
                    // Chevalley-Warning on first 3 diagonal coords: d0*y0^2 + d1*y1^2 + d2*y2^2 == 0 mod m
                    long d0 = curDiag[0], d1 = curDiag[1], d2 = curDiag[2];
                    long y0 = 0, y1 = 0, y2 = 0;
                    bool found = false;
                    // Check y2 = 0, y0 = 1 first
                    long t0 = MathUtils.Mod(-d0 * MathUtils.InvMod(d1, m), m);
                    for (long c = 1; c < m; c++)
                    {
                        if ((c * c) % m == t0) { y0 = 1; y1 = c; y2 = 0; found = true; break; }
                    }
                    if (!found)
                    {
                        y2 = 1;
                        long invD1 = MathUtils.InvMod(d1, m);
                        for (long a0 = 0; a0 < m && !found; a0++)
                        {
                            long rhs = MathUtils.Mod((-d0 * a0 * a0 - d2) * invD1, m);
                            if (rhs == 0) { y0 = a0; y1 = 0; found = true; break; }
                            if (MathUtils.Legendre(rhs, m) == 1)
                            {
                                for (long a1 = 1; a1 < m; a1++)
                                {
                                    if ((a1 * a1) % m == rhs) { y0 = a0; y1 = a1; found = true; break; }
                                }
                            }
                        }
                    }
                    MathUtils.Assert(found, "3D Chevalley-Warning isotropic vector must exist mod " + m);
                    isoVec = new long[s];
                    for (int r = 0; r < s; r++)
                    {
                        isoVec[r] = MathUtils.Mod(y0 * curCols[0][r] + y1 * curCols[1][r] + y2 * curCols[2][r], m);
                    }
                    isoBasis.Add(isoVec);

                    // Find hyperbolic mate among curCols[0..curDim-1]
                    int mateIdx = -1;
                    long dot = 0;
                    for (int j = 0; j < curDim; j++)
                    {
                        long d = BilinearMod(isoVec, curCols[j], M_in, m);
                        if (d != 0) { mateIdx = j; dot = d; break; }
                    }
                    MathUtils.Assert(mateIdx >= 0, "Hyperbolic mate must exist in non-degenerate block");

                    long invDot = MathUtils.InvMod(dot, m);
                    long[] mate = new long[s];
                    for (int r = 0; r < s; r++) mate[r] = (curCols[mateIdx][r] * invDot) % m;
                    long mateSelf = BilinearMod(mate, mate, M_in, m);
                    long inv2 = MathUtils.InvMod(2, m);
                    long shift = MathUtils.Mod(mateSelf * inv2, m);
                    for (int r = 0; r < s; r++) mate[r] = MathUtils.Mod(mate[r] - shift * isoVec[r], m);
                    MathUtils.Assert(BilinearMod(mate, mate, M_in, m) == 0 && BilinearMod(isoVec, mate, M_in, m) == 1, "Hyperbolic pair check");

                    // Project remaining vectors onto {isoVec, mate}^perp (dimension curDim - 2)
                    // Pick any basis vectors that extend {isoVec, mate} -> take all curCols except mateIdx and one linearly dep, wait:
                    // Even simpler: project ALL curCols[0..curDim-1] onto {isoVec, mate}^perp and extract curDim - 2 linearly independent ones!
                    List<long[]> perpCand = new List<long[]>();
                    for (int j = 0; j < curDim; j++)
                    {
                        long a = BilinearMod(isoVec, curCols[j], M_in, m);
                        long b = BilinearMod(mate, curCols[j], M_in, m);
                        long[] pVec = new long[s];
                        for (int r = 0; r < s; r++)
                        {
                            pVec[r] = MathUtils.Mod(curCols[j][r] - a * mate[r] - b * isoVec[r], m);
                        }
                        perpCand.Add(pVec);
                    }
                    // Select curDim - 2 linearly independent vectors mod m
                    long[][] perpBasis = SelectIndependentModP(perpCand, curDim - 2, m);
                    curDim -= 2;
                    // Re-diagonalize perpBasis using M_in
                    long[,] subG = new long[curDim, curDim];
                    for (int a = 0; a < curDim; a++)
                        for (int b = 0; b < curDim; b++)
                            subG[a, b] = BilinearMod(perpBasis[a], perpBasis[b], M_in, m);

                    long[,] subB = new long[s, curDim];
                    for (int a = 0; a < curDim; a++)
                        for (int r = 0; r < s; r++) subB[r, a] = perpBasis[a][r];

                    for (int i = 0; i < curDim; i++)
                    {
                        int p2 = -1;
                        for (int j = i; j < curDim; j++) if (subG[j, j] != 0) { p2 = j; break; }
                        if (p2 < 0)
                        {
                            int pa = -1, pb = -1;
                            for (int a = i; a < curDim && pa < 0; a++)
                                for (int b = a + 1; b < curDim; b++)
                                    if (subG[a, b] != 0) { pa = a; pb = b; break; }
                            MathUtils.Assert(pa >= 0, "Perp subspace must remain non-degenerate");
                            SwapBasisAndGram(subB, subG, i, pa);
                            if (pb == i) pb = pa;
                            SwapBasisAndGram(subB, subG, i + 1, pb);
                            AddColRowGram(subB, subG, i, i + 1, 1, m);
                        }
                        else
                        {
                            SwapBasisAndGram(subB, subG, i, p2);
                        }
                        long invD = MathUtils.InvMod(subG[i, i], m);
                        for (int j = i + 1; j < curDim; j++)
                        {
                            if (subG[j, i] == 0) continue;
                            long f = MathUtils.Mod(-subG[j, i] * invD, m);
                            AddColRowGram(subB, subG, j, i, f, m);
                        }
                    }

                    curCols = new long[curDim][];
                    curDiag = new long[curDim];
                    for (int i = 0; i < curDim; i++)
                    {
                        curCols[i] = new long[s];
                        for (int r = 0; r < s; r++) curCols[i][r] = subB[r, i];
                        curDiag[i] = subG[i, i];
                    }
                }
            }

            rIso = isoBasis.Count;
            long[,] W = new long[s, rIso];
            for (int c = 0; c < rIso; c++)
                for (int r = 0; r < s; r++)
                    W[r, c] = isoBasis[c][r];

            // Verify total isotropy and rank
            MathUtils.Assert(MathUtils.RankModPrime(W, m) == rIso, "Isotropic basis not full rank");
            for (int a = 0; a < rIso; a++)
                for (int b = 0; b < rIso; b++)
                    MathUtils.Assert(BilinearMod(isoBasis[a], isoBasis[b], M_in, m) == 0, "Not totally isotropic!");

            return W;
        }

        static long BilinearMod(long[] u, long[] v, long[,] M, long m)
        {
            int s = u.Length;
            long acc = 0;
            for (int i = 0; i < s; i++)
            {
                long row = 0;
                for (int j = 0; j < s; j++) row = (row + M[i, j] * v[j]) % m;
                acc = (acc + u[i] * row) % m;
            }
            return MathUtils.Mod(acc, m);
        }

        static void SwapBasisAndGram(long[,] B, long[,] G, int i, int j)
        {
            if (i == j) return;
            int rowsB = B.GetLength(0);
            for (int r = 0; r < rowsB; r++) { long t = B[r, i]; B[r, i] = B[r, j]; B[r, j] = t; }
            int nG = G.GetLength(0);
            for (int c = 0; c < nG; c++) { long t = G[i, c]; G[i, c] = G[j, c]; G[j, c] = t; }
            for (int r = 0; r < nG; r++) { long t = G[r, i]; G[r, i] = G[r, j]; G[r, j] = t; }
        }

        static void AddColRowGram(long[,] B, long[,] G, int dst, int src, long factor, long m)
        {
            if (factor == 0) return;
            int rowsB = B.GetLength(0);
            for (int r = 0; r < rowsB; r++) B[r, dst] = MathUtils.Mod(B[r, dst] + factor * B[r, src], m);
            int nG = G.GetLength(0);
            for (int r = 0; r < nG; r++) G[r, dst] = MathUtils.Mod(G[r, dst] + factor * G[r, src], m);
            for (int c = 0; c < nG; c++) G[dst, c] = MathUtils.Mod(G[dst, c] + factor * G[src, c], m);
        }

        static long[][] SelectIndependentModP(List<long[]> cands, int targetDim, long m)
        {
            int s = cands[0].Length;
            List<long[]> picked = new List<long[]>();
            long[,] pivMat = new long[s, targetDim];
            int curRk = 0;
            foreach (long[] v in cands)
            {
                if (curRk == targetDim) break;
                for (int r = 0; r < s; r++) pivMat[r, curRk] = v[r];
                long[,] test = new long[s, curRk + 1];
                for (int r = 0; r < s; r++)
                    for (int c = 0; c <= curRk; c++) test[r, c] = pivMat[r, c];
                if (MathUtils.RankModPrime(test, m) == curRk + 1)
                {
                    picked.Add((long[])v.Clone());
                    curRk++;
                }
            }
            MathUtils.Assert(picked.Count == targetDim, "Failed to pick independent perp vectors");
            return picked.ToArray();
        }

        // Integer LLL reduction on columns of an s x n integer matrix B (Euclidean metric)
        static long[,] LllReduceColumns(long[,] B_in, double delta)
        {
            int s = B_in.GetLength(0);
            int n = B_in.GetLength(1);
            BigInteger[,] B = new BigInteger[s, n];
            for (int r = 0; r < s; r++)
                for (int c = 0; c < n; c++)
                    B[r, c] = new BigInteger(B_in[r, c]);

            double[][] bStar = new double[n][];
            double[,] mu = new double[n, n];
            double[] normSq = new double[n];

            Action<int> updateGS = delegate(int start)
            {
                for (int i = start; i < n; i++)
                {
                    double[] v = new double[s];
                    for (int r = 0; r < s; r++) v[r] = (double)B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0;
                        for (int r = 0; r < s; r++) dot += v[r] * bStar[j][r];
                        mu[i, j] = dot / normSq[j];
                        for (int r = 0; r < s; r++) v[r] -= mu[i, j] * bStar[j][r];
                    }
                    bStar[i] = v;
                    double n2 = 0.0;
                    for (int r = 0; r < s; r++) n2 += v[r] * v[r];
                    normSq[i] = n2;
                }
            };

            updateGS(0);
            int k = 1;
            while (k < n)
            {
                for (int j = k - 1; j >= 0; j--)
                {
                    if (Math.Abs(mu[k, j]) > 0.5)
                    {
                        BigInteger q = new BigInteger(Math.Round(mu[k, j]));
                        for (int r = 0; r < s; r++) B[r, k] -= q * B[r, j];
                        updateGS(k);
                    }
                }
                if (normSq[k] >= (delta - mu[k, k - 1] * mu[k, k - 1]) * normSq[k - 1])
                {
                    k++;
                }
                else
                {
                    for (int r = 0; r < s; r++)
                    {
                        BigInteger tmp = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tmp;
                    }
                    updateGS(k - 1);
                    k = Math.Max(k - 1, 1);
                }
            }

            long[,] res = new long[s, n];
            for (int r = 0; r < s; r++)
                for (int c = 0; c < n; c++)
                    res[r, c] = (long)B[r, c];
            return res;
        }

        // Exact integer unimodular basis completion: given s x r full-rank integer matrix M_r (coprime minors to m),
        // returns U in GL_s(Z) = [U_iso | U_comp] where U_iso spans M_r's saturation in Z^s (still inside L_W!).
        static long[,] UnimodularCompleteAndShorten(long[,] Mr, long m)
        {
            int s = Mr.GetLength(0);
            int r = Mr.GetLength(1);
            BigInteger[,] A = new BigInteger[s, r];
            BigInteger[,] Pinv = new BigInteger[s, s];
            for (int i = 0; i < s; i++)
            {
                Pinv[i, i] = BigInteger.One;
                for (int j = 0; j < r; j++) A[i, j] = new BigInteger(Mr[i, j]);
            }

            for (int c = 0; c < r; c++)
            {
                // Euclidean reduction on rows c..s-1 of column c until only row c is nonzero
                while (true)
                {
                    int minRow = -1;
                    BigInteger minVal = BigInteger.Zero;
                    int nzCount = 0;
                    for (int i = c; i < s; i++)
                    {
                        BigInteger av = BigInteger.Abs(A[i, c]);
                        if (!av.IsZero)
                        {
                            nzCount++;
                            if (minRow < 0 || av < minVal) { minRow = i; minVal = av; }
                        }
                    }
                    MathUtils.Assert(minRow >= 0, "Singular M_r in unimodular completion");
                    if (minRow != c)
                    {
                        for (int j = 0; j < r; j++) { BigInteger t = A[c, j]; A[c, j] = A[minRow, j]; A[minRow, j] = t; }
                        for (int i = 0; i < s; i++) { BigInteger t = Pinv[i, c]; Pinv[i, c] = Pinv[i, minRow]; Pinv[i, minRow] = t; }
                    }
                    if (A[c, c].Sign < 0)
                    {
                        for (int j = 0; j < r; j++) A[c, j] = -A[c, j];
                        for (int i = 0; i < s; i++) Pinv[i, c] = -Pinv[i, c];
                    }
                    if (nzCount == 1) break;
                    for (int i = c + 1; i < s; i++)
                    {
                        if (A[i, c].IsZero) continue;
                        BigInteger q = A[i, c] / A[c, c];
                        // row_i -= q * row_c on A => col_c += q * col_i on Pinv
                        for (int j = c; j < r; j++) A[i, j] -= q * A[c, j];
                        for (int row = 0; row < s; row++) Pinv[row, c] += q * Pinv[row, i];
                    }
                }
            }

            // LLL-reduce first r columns (U_iso) independently
            long[,] uIsoRaw = new long[s, r];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < r; j++)
                    uIsoRaw[i, j] = (long)Pinv[i, j];
            long[,] uIso = LllReduceColumns(uIsoRaw, 0.99);

            // Put into U and size-reduce U_comp columns against U_iso (preserving det U = +-1 and U_iso unchanged!)
            long[,] U = new long[s, s];
            for (int i = 0; i < s; i++)
            {
                for (int j = 0; j < r; j++) U[i, j] = uIso[i, j];
                for (int j = r; j < s; j++) U[i, j] = (long)Pinv[i, j];
            }

            // Gram-Schmidt orthogonalize U_iso once, then size-reduce U_comp columns against U_iso
            double[][] gsIso = new double[r][];
            double[] gsNorm = new double[r];
            for (int j = 0; j < r; j++)
            {
                double[] v = new double[s];
                for (int i = 0; i < s; i++) v[i] = U[i, j];
                for (int k = 0; k < j; k++)
                {
                    double dot = 0.0;
                    for (int i = 0; i < s; i++) dot += v[i] * gsIso[k][i];
                    double mu = dot / gsNorm[k];
                    for (int i = 0; i < s; i++) v[i] -= mu * gsIso[k][i];
                }
                gsIso[j] = v;
                double n2 = 0.0;
                for (int i = 0; i < s; i++) n2 += v[i] * v[i];
                gsNorm[j] = n2;
            }
            for (int j = r; j < s; j++)
            {
                for (int k = r - 1; k >= 0; k--)
                {
                    double dot = 0.0;
                    for (int i = 0; i < s; i++) dot += U[i, j] * gsIso[k][i];
                    long q = (long)Math.Round(dot / gsNorm[k]);
                    if (q != 0)
                    {
                        for (int i = 0; i < s; i++) U[i, j] -= q * U[i, k];
                    }
                }
            }

            // Verify |det(U)| == 1
            double detCheck = Math.Abs(DeterminantDouble(ToDoubleMatrix(U)));
            MathUtils.Assert(Math.Abs(detCheck - 1.0) < 1e-6, "Unimodular U check failed, det=" + detCheck);
            return U;
        }

        // Build full L_W basis from W (s x r) and lift via LLL + Unimodular completion
        static void BuildUnimodularIsotropicSplit(
            long[,] Wmod, long m,
            out long[,] U_rref, out long[,] U_lll)
        {
            int s = Wmod.GetLength(0);
            int r = Wmod.GetLength(1);

            // RREF of Wmod^t (r x s) over F_m
            long[,] R = new long[r, s];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < s; j++)
                    R[i, j] = MathUtils.Mod(Wmod[j, i], m);

            int[] pivots = new int[r];
            bool[] isPivot = new bool[s];
            int row = 0;
            for (int col = 0; col < s && row < r; col++)
            {
                int piv = -1;
                for (int i = row; i < r; i++) if (R[i, col] != 0) { piv = i; break; }
                if (piv < 0) continue;
                for (int j = 0; j < s; j++) { long t = R[row, j]; R[row, j] = R[piv, j]; R[piv, j] = t; }
                long inv = MathUtils.InvMod(R[row, col], m);
                for (int j = 0; j < s; j++) R[row, j] = (R[row, j] * inv) % m;
                for (int i = 0; i < r; i++)
                {
                    if (i == row || R[i, col] == 0) continue;
                    long f = R[i, col];
                    for (int j = 0; j < s; j++) R[i, j] = MathUtils.Mod(R[i, j] - f * R[row, j], m);
                }
                pivots[row] = col;
                isPivot[col] = true;
                row++;
            }
            MathUtils.Assert(row == r, "RREF rank mismatch");

            List<int> nonPivots = new List<int>();
            for (int col = 0; col < s; col++) if (!isPivot[col]) nonPivots.Add(col);

            // Unreduced RREF unimodular basis U_rref = [centered R^t | e_{nonPivots}]
            U_rref = new long[s, s];
            long[,] LwBasis = new long[s, s];
            for (int j = 0; j < r; j++)
            {
                for (int i = 0; i < s; i++)
                {
                    long v = R[j, i];
                    if (v > m / 2) v -= m;
                    U_rref[i, j] = v;
                    LwBasis[i, j] = v;
                }
            }
            for (int j = 0; j < s - r; j++)
            {
                U_rref[nonPivots[j], r + j] = 1;
                LwBasis[nonPivots[j], r + j] = m;
            }

            // LLL-reduce LwBasis (covolume m^{s-r}) to find shortest vectors of L_W
            long[,] LwLLL = LllReduceColumns(LwBasis, 0.99);

            // Greedily pick r shortest columns of LwLLL independent mod m
            List<long[]> picked = new List<long[]>();
            long[,] testMat = new long[s, r];
            int curRk = 0;
            for (int c = 0; c < s && curRk < r; c++)
            {
                for (int i = 0; i < s; i++) testMat[i, curRk] = MathUtils.Mod(LwLLL[i, c], m);
                long[,] sub = new long[s, curRk + 1];
                for (int i = 0; i < s; i++)
                    for (int k = 0; k <= curRk; k++) sub[i, k] = testMat[i, k];
                if (MathUtils.RankModPrime(sub, m) == curRk + 1)
                {
                    long[] colVec = new long[s];
                    for (int i = 0; i < s; i++) colVec[i] = LwLLL[i, c];
                    picked.Add(colVec);
                    curRk++;
                }
            }
            MathUtils.Assert(picked.Count == r, "Failed to pick r independent columns from LwLLL");
            long[,] Mr = new long[s, r];
            for (int c = 0; c < r; c++)
                for (int i = 0; i < s; i++) Mr[i, c] = picked[c][i];

            U_lll = UnimodularCompleteAndShorten(Mr, m);
        }

        static double[,] ToDoubleMatrix(long[,] M)
        {
            int r = M.GetLength(0), c = M.GetLength(1);
            double[,] d = new double[r, c];
            for (int i = 0; i < r; i++)
                for (int j = 0; j < c; j++) d[i, j] = (double)M[i, j];
            return d;
        }

        static double[,] MatMul(double[,] A, double[,] B)
        {
            int m = A.GetLength(0), n = A.GetLength(1), p = B.GetLength(1);
            double[,] C = new double[m, p];
            for (int i = 0; i < m; i++)
                for (int k = 0; k < n; k++)
                {
                    double aik = A[i, k];
                    for (int j = 0; j < p; j++) C[i, j] += aik * B[k, j];
                }
            return C;
        }

        static double[,] Transpose(double[,] A)
        {
            int m = A.GetLength(0), n = A.GetLength(1);
            double[,] T = new double[n, m];
            for (int i = 0; i < m; i++)
                for (int j = 0; j < n; j++) T[j, i] = A[i, j];
            return T;
        }

        static double[,] InvertMatrix(double[,] M, out double det)
        {
            int n = M.GetLength(0);
            double[,] A = (double[,])M.Clone();
            double[,] inv = new double[n, n];
            for (int i = 0; i < n; i++) inv[i, i] = 1.0;
            det = 1.0;
            for (int i = 0; i < n; i++)
            {
                int piv = i;
                for (int r = i + 1; r < n; r++)
                    if (Math.Abs(A[r, i]) > Math.Abs(A[piv, i])) piv = r;
                if (piv != i)
                {
                    for (int c = 0; c < n; c++)
                    {
                        double t1 = A[i, c]; A[i, c] = A[piv, c]; A[piv, c] = t1;
                        double t2 = inv[i, c]; inv[i, c] = inv[piv, c]; inv[piv, c] = t2;
                    }
                    det = -det;
                }
                double diag = A[i, i];
                det *= diag;
                for (int c = 0; c < n; c++) { A[i, c] /= diag; inv[i, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == i) continue;
                    double f = A[r, i];
                    if (f == 0.0) continue;
                    for (int c = 0; c < n; c++) { A[r, c] -= f * A[i, c]; inv[r, c] -= f * inv[i, c]; }
                }
            }
            return inv;
        }

        static double DeterminantDouble(double[,] M)
        {
            double det;
            InvertMatrix(M, out det);
            return det;
        }

        // Upper-triangular Cholesky G = U^t U so ||U(x - c)||^2 = (x - c)^t G (x - c)
        static double[,] UpperCholesky(double[,] G)
        {
            int n = G.GetLength(0);
            double[,] A = (double[,])G.Clone();
            double[,] U = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                double d = A[i, i];
                MathUtils.Assert(d > 1e-12, "Matrix not SPD in UpperCholesky");
                double uii = Math.Sqrt(d);
                U[i, i] = uii;
                for (int j = i + 1; j < n; j++)
                {
                    U[i, j] = A[i, j] / uii;
                }
                for (int a = i + 1; a < n; a++)
                {
                    for (int b = i + 1; b < n; b++)
                    {
                        A[a, b] -= U[i, a] * U[i, b];
                    }
                }
            }
            return U;
        }

        // Exact ellipsoid lattice point enumeration for (x - c)^t G (x - c) <= rCutSq, where U^t U = G
        static void EnumerateEllipsoid(
            double[,] U, double[] c, double rCutSq,
            Action<int[], double> visitor)
        {
            int n = U.GetLength(0);
            int[] x = new int[n];
            EnumRec(U, c, n - 1, rCutSq, x, visitor);
        }

        static void EnumRec(double[,] U, double[] c, int idx, double remSq, int[] x, Action<int[], double> visitor)
        {
            int n = U.GetLength(0);
            double shift = 0.0;
            for (int j = idx + 1; j < n; j++)
            {
                shift += U[idx, j] * (x[j] - c[j]);
            }
            double uii = U[idx, idx];
            double rad = Math.Sqrt(Math.Max(0.0, remSq + 1e-12)) / uii;
            double center = c[idx] - shift / uii;
            int lo = (int)Math.Ceiling(center - rad - 1e-11);
            int hi = (int)Math.Floor(center + rad + 1e-11);

            for (int v = lo; v <= hi; v++)
            {
                x[idx] = v;
                double term = uii * (v - c[idx]) + shift;
                double nextRem = remSq - term * term;
                if (nextRem < -1e-10) continue;
                if (idx == 0)
                {
                    visitor(x, nextRem);
                }
                else
                {
                    EnumRec(U, c, idx - 1, Math.Max(0.0, nextRem), x, visitor);
                }
            }
        }

        // Fast Jacobi symmetric eigenvalue min/max for condition number reporting
        static void MinMaxEigenvalues(double[,] M, out double minEig, out double maxEig)
        {
            int n = M.GetLength(0);
            double[,] A = (double[,])M.Clone();
            for (int iter = 0; iter < 60; iter++)
            {
                int p = 0, q = 1;
                double maxOff = 0.0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (Math.Abs(A[i, j]) > maxOff) { maxOff = Math.Abs(A[i, j]); p = i; q = j; }
                if (maxOff < 1e-13) break;
                double app = A[p, p], aqq = A[q, q], apq = A[p, q];
                double phi = 0.5 * Math.Atan2(2.0 * apq, aqq - app);
                double c = Math.Cos(phi), s = Math.Sin(phi);
                A[p, p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
                A[q, q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
                A[p, q] = 0.0; A[q, p] = 0.0;
                for (int k = 0; k < n; k++)
                {
                    if (k == p || k == q) continue;
                    double akp = A[k, p], akq = A[k, q];
                    A[k, p] = c * akp - s * akq; A[p, k] = A[k, p];
                    A[k, q] = s * akp + c * akq; A[q, k] = A[k, q];
                }
            }
            minEig = A[0, 0]; maxEig = A[0, 0];
            for (int i = 1; i < n; i++)
            {
                if (A[i, i] < minEig) minEig = A[i, i];
                if (A[i, i] > maxEig) maxEig = A[i, i];
            }
        }

        // Evaluate and cross-check Direct s-dim vs Witt (y,k) Poisson-collapsed vs Coset (c,v,k)
        static void VerifyWittPoissonInstance(
            string label, int s, long m, long[,] H_evenDiag, bool isHalfForm,
            double[,] A, double[] xi, double rCutSq, bool runCosetCheck,
            out double maxErrYK, out double maxErrCoset)
        {
            // If isHalfForm: Q(z) = (1/2) z^t H z (H has even diagonal; H_{ii} = 2 M_{ii}, H_{ij} = M_{ij})
            // Otherwise: Q(z) = z^t H z (so H_evenDiag = 2 * H_in)
            long[,] H = new long[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    H[i, j] = isHalfForm ? H_evenDiag[i, j] : 2 * H_evenDiag[i, j];

            int rkM, rIso;
            long[,] Wmod = FindMaximalIsotropicSubspace(H, m, out rkM, out rIso);
            int sRest = s - rIso;

            long[,] U_rref, U_lll;
            BuildUnimodularIsotropicSplit(Wmod, m, out U_rref, out U_lll);

            // Verify U_lll[: , 0..rIso-1] satisfies Q(U_iso * u) / m in Z for all random u
            Random chkRng = new Random(12345);
            for (int t = 0; t < 20; t++)
            {
                long[] u = new long[rIso];
                for (int i = 0; i < rIso; i++) u[i] = chkRng.Next(-10, 11);
                long[] zIso = new long[s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < rIso; j++) zIso[i] += U_lll[i, j] * u[j];
                long q2 = 0;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) q2 += zIso[i] * H[i, j] * zIso[j];
                MathUtils.Assert(q2 % (2 * m) == 0, "Isotropic lattice Q(U_iso u)/m is not integer!");
            }

            // Build transformed matrices A_tilde = U^t A U, blocks A11, A12, A22, A_schur, A11^{-1}
            double[,] Ud = ToDoubleMatrix(U_lll);
            double[,] Atilde = MatMul(Transpose(Ud), MatMul(A, Ud));
            double[,] UrrefD = ToDoubleMatrix(U_rref);
            double[,] A11_rref = new double[rIso, rIso];
            double[,] Atilde_rref = MatMul(Transpose(UrrefD), MatMul(A, UrrefD));
            for (int i = 0; i < rIso; i++)
                for (int j = 0; j < rIso; j++) A11_rref[i, j] = Atilde_rref[i, j];

            double[,] A11 = new double[rIso, rIso];
            double[,] A12 = new double[rIso, sRest];
            double[,] A22 = new double[sRest, sRest];
            for (int i = 0; i < rIso; i++)
            {
                for (int j = 0; j < rIso; j++) A11[i, j] = Atilde[i, j];
                for (int j = 0; j < sRest; j++) A12[i, j] = Atilde[i, rIso + j];
            }
            for (int i = 0; i < sRest; i++)
                for (int j = 0; j < sRest; j++) A22[i, j] = Atilde[rIso + i, rIso + j];

            double detA, detA11, detA11_rref;
            InvertMatrix(A, out detA);
            double[,] A11Inv = InvertMatrix(A11, out detA11);
            detA11_rref = DeterminantDouble(A11_rref);

            // Geometric covolume sqrt(det(U_iso^t U_iso)) of the isotropic sublattice basis (LLL vs RREF)
            double[,] UisoLllD = new double[s, rIso];
            double[,] UisoRrefD = new double[s, rIso];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < rIso; j++)
                {
                    UisoLllD[i, j] = U_lll[i, j];
                    UisoRrefD[i, j] = U_rref[i, j];
                }
            double covolLll = Math.Sqrt(DeterminantDouble(MatMul(Transpose(UisoLllD), UisoLllD)));
            double covolRref = Math.Sqrt(DeterminantDouble(MatMul(Transpose(UisoRrefD), UisoRrefD)));

            double minE_A, maxE_A, minE_A11, maxE_A11, minE_rref, maxE_rref;
            MinMaxEigenvalues(A, out minE_A, out maxE_A);
            MinMaxEigenvalues(A11, out minE_A11, out maxE_A11);
            MinMaxEigenvalues(A11_rref, out minE_rref, out maxE_rref);
            double condA = maxE_A / minE_A;
            double condA11 = maxE_A11 / minE_A11;

            // A_schur = A22 - A21 A11^{-1} A12
            double[,] A21 = Transpose(A12);
            double[,] A11InvA12 = MatMul(A11Inv, A12);
            double[,] A21A11InvA12 = MatMul(A21, A11InvA12);
            double[,] Aschur = new double[sRest, sRest];
            for (int i = 0; i < sRest; i++)
                for (int j = 0; j < sRest; j++)
                    Aschur[i, j] = A22[i, j] - A21A11InvA12[i, j];

            // Transform H into U-basis: H_tilde = U^t H U
            // Note: H11 has all entries divisible by m (and diag by 2m), so Q(U_iso u)/m in Z!
            // H12 = U_iso^t H U_comp -> cross linear phase eta(y) = (H12 * y) / m + xi_1
            // H22 = U_comp^t H U_comp -> quadratic phase in y: (1/(2m)) y^t H22 y
            long[,] H12 = new long[rIso, sRest];
            long[,] H22 = new long[sRest, sRest];
            for (int a = 0; a < rIso; a++)
            {
                for (int b = 0; b < sRest; b++)
                {
                    long acc = 0;
                    for (int i = 0; i < s; i++)
                        for (int j = 0; j < s; j++) acc += U_lll[i, a] * H[i, j] * U_lll[j, rIso + b];
                    H12[a, b] = acc;
                }
            }
            for (int a = 0; a < sRest; a++)
            {
                for (int b = 0; b < sRest; b++)
                {
                    long acc = 0;
                    for (int i = 0; i < s; i++)
                        for (int j = 0; j < s; j++) acc += U_lll[i, rIso + a] * H[i, j] * U_lll[j, rIso + b];
                    H22[a, b] = acc;
                }
            }
            double[] xi1 = new double[rIso];
            double[] xi2 = new double[sRest];
            for (int a = 0; a < rIso; a++)
                for (int i = 0; i < s; i++) xi1[a] += U_lll[i, a] * xi[i];
            for (int b = 0; b < sRest; b++)
                for (int i = 0; i < s; i++) xi2[b] += U_lll[i, rIso + b] * xi[i];

            // (1) Direct s-dimensional sum
            double[,] U_A = UpperCholesky(A);
            double[] zeroS = new double[s];
            double dirRe = 0.0, dirIm = 0.0;
            long dirPts = 0;
            Stopwatch swDir = Stopwatch.StartNew();
            EnumerateEllipsoid(U_A, zeroS, rCutSq, delegate(int[] z, double rem)
            {
                dirPts++;
                double quadA = rCutSq - rem;
                long q2 = 0;
                double lin = 0.0;
                for (int i = 0; i < s; i++)
                {
                    lin += xi[i] * z[i];
                    long row = H[i, i] * z[i];
                    for (int j = i + 1; j < s; j++) row += 2 * H[i, j] * z[j];
                    q2 += z[i] * row;
                }
                // Wait: 2 * Q(z) = q2, so Q(z)/m = q2 / (2*m)
                double ph = ((double)(q2 % (2 * m))) / (2.0 * m) + lin;
                double w = Math.Exp(-Math.PI * quadA);
                double f = ph - Math.Floor(ph);
                double ang = 2.0 * Math.PI * f;
                dirRe += w * Math.Cos(ang);
                dirIm += w * Math.Sin(ang);
            });
            swDir.Stop();
            Complex directSum = new Complex(dirRe, dirIm);

            // (2) Witt-Poisson collapsed sum over (y in Z^{s-rIso}, k in Z^{rIso}) where k has ZERO quadratic phase!
            double[,] U_Schur = UpperCholesky(Aschur);
            double[,] U_A11Inv = UpperCholesky(A11Inv);
            double[] zeroRest = new double[sRest];
            double scale = 1.0 / Math.Sqrt(detA11);
            double wittRe = 0.0, wittIm = 0.0;
            long yPts = 0;
            long ykPts = 0;
            double[] eta = new double[rIso];
            double[] shiftY = new double[rIso];

            Stopwatch swWitt = Stopwatch.StartNew();
            EnumerateEllipsoid(U_Schur, zeroRest, rCutSq, delegate(int[] y, double remY)
            {
                yPts++;
                double qY = rCutSq - remY;
                double wY = Math.Exp(-Math.PI * qY);
                long q2y = 0;
                double linY = 0.0;
                for (int a = 0; a < sRest; a++)
                {
                    linY += xi2[a] * y[a];
                    long row = H22[a, a] * y[a];
                    for (int b = a + 1; b < sRest; b++) row += 2 * H22[a, b] * y[b];
                    q2y += y[a] * row;
                }
                double phY = ((double)(q2y % (2 * m))) / (2.0 * m) + linY;
                double fY = phY - Math.Floor(phY);
                double angY = 2.0 * Math.PI * fY;
                double cosY = Math.Cos(angY), sinY = Math.Sin(angY);

                for (int a = 0; a < rIso; a++)
                {
                    long num = 0;
                    double sh = 0.0;
                    for (int b = 0; b < sRest; b++)
                    {
                        num += H12[a, b] * y[b];
                        sh += A11InvA12[a, b] * y[b];
                    }
                    eta[a] = ((double)(num % m)) / m + xi1[a];
                    shiftY[a] = sh;
                }

                double kRe = 0.0, kIm = 0.0;
                double remBudget = rCutSq - qY;
                EnumerateEllipsoid(U_A11Inv, eta, remBudget, delegate(int[] k, double remK)
                {
                    ykPts++;
                    double qK = remBudget - remK;
                    double wK = Math.Exp(-Math.PI * qK);
                    double phK = 0.0;
                    for (int a = 0; a < rIso; a++) phK += (k[a] - eta[a]) * shiftY[a];
                    double fK = phK - Math.Floor(phK);
                    double angK = 2.0 * Math.PI * fK;
                    kRe += wK * Math.Cos(angK);
                    kIm += wK * Math.Sin(angK);
                });

                wittRe += wY * (cosY * kRe - sinY * kIm);
                wittIm += wY * (cosY * kIm + sinY * kRe);
            });
            swWitt.Stop();
            Complex wittSum = new Complex(wittRe * scale, wittIm * scale);
            maxErrYK = Complex.Abs(directSum - wittSum);

            // (3) Coset-split check: y = c + m * v over m^{sRest} cosets c in [-(m-1)/2, (m-1)/2]^{sRest}
            maxErrCoset = 0.0;
            long totalCosets = 1;
            for (int i = 0; i < sRest; i++) totalCosets *= m;
            long activeCosets = 0;
            if (runCosetCheck && totalCosets <= 3000)
            {
                // m^2 * Aschur for v-enumeration: y = m*(v + c/m)
                double[,] m2Aschur = new double[sRest, sRest];
                for (int i = 0; i < sRest; i++)
                    for (int j = 0; j < sRest; j++) m2Aschur[i, j] = m * m * Aschur[i, j];
                double[,] U_m2Schur = UpperCholesky(m2Aschur);

                double cosRe = 0.0, cosIm = 0.0;
                int halfM = (int)(m - 1) / 2;
                int[] cArr = new int[sRest];
                double[] cShift = new double[sRest];
                for (long cIdx = 0; cIdx < totalCosets; cIdx++)
                {
                    long tmp = cIdx;
                    for (int i = 0; i < sRest; i++)
                    {
                        cArr[i] = (int)(tmp % m) - halfM;
                        tmp /= m;
                        cShift[i] = -(double)cArr[i] / m;
                    }

                    // Constant coset phase Q(U_comp c)/m + xi2^t c and eta(c)
                    long q2c = 0;
                    double linC = 0.0;
                    for (int a = 0; a < sRest; a++)
                    {
                        linC += xi2[a] * cArr[a];
                        long row = H22[a, a] * cArr[a];
                        for (int b = a + 1; b < sRest; b++) row += 2 * H22[a, b] * cArr[b];
                        q2c += cArr[a] * row;
                    }
                    double phC = ((double)(q2c % (2 * m))) / (2.0 * m) + linC;
                    for (int a = 0; a < rIso; a++)
                    {
                        long num = 0;
                        for (int b = 0; b < sRest; b++) num += H12[a, b] * cArr[b];
                        eta[a] = ((double)(num % m)) / m + xi1[a];
                    }

                    bool hit = false;
                    EnumerateEllipsoid(U_m2Schur, cShift, rCutSq, delegate(int[] v, double remV)
                    {
                        hit = true;
                        double qY = rCutSq - remV;
                        double wY = Math.Exp(-Math.PI * qY);
                        double linV = 0.0;
                        int[] yVec = new int[sRest];
                        for (int a = 0; a < sRest; a++)
                        {
                            yVec[a] = cArr[a] + (int)m * v[a];
                            linV += m * xi2[a] * v[a];
                        }
                        double phY = phC + linV; // ZERO quadratic phase in v!
                        double fY = phY - Math.Floor(phY);
                        double angY = 2.0 * Math.PI * fY;
                        double cosY = Math.Cos(angY), sinY = Math.Sin(angY);

                        for (int a = 0; a < rIso; a++)
                        {
                            double sh = 0.0;
                            for (int b = 0; b < sRest; b++) sh += A11InvA12[a, b] * yVec[b];
                            shiftY[a] = sh;
                        }
                        double kRe = 0.0, kIm = 0.0;
                        double remBudget = rCutSq - qY;
                        EnumerateEllipsoid(U_A11Inv, eta, remBudget, delegate(int[] k, double remK)
                        {
                            double wK = Math.Exp(-Math.PI * (remBudget - remK));
                            double phK = 0.0;
                            for (int a = 0; a < rIso; a++) phK += (k[a] - eta[a]) * shiftY[a];
                            double fK = phK - Math.Floor(phK);
                            double angK = 2.0 * Math.PI * fK;
                            kRe += wK * Math.Cos(angK);
                            kIm += wK * Math.Sin(angK);
                        });
                        cosRe += wY * (cosY * kRe - sinY * kIm);
                        cosIm += wY * (cosY * kIm + sinY * kRe);
                    });
                    if (hit) activeCosets++;
                }
                Complex cosetSum = new Complex(cosRe * scale, cosIm * scale);
                maxErrCoset = Complex.Abs(directSum - cosetSum);
                MathUtils.Assert(maxErrCoset < 1e-11, "Coset Witt sum residual >= 1e-11: " + maxErrCoset);
            }

            MathUtils.Assert(maxErrYK < 1e-11, "Witt (y,k) sum residual >= 1e-11: " + maxErrYK);

            Console.WriteLine(" {0,-20} | s={1} m={2,2} | rk={3}, r_iso={4} | cosets={5,4} (act={6,4}) | errYK={7:E2} errCos={8:E2} | covol={9,5:F2} (rref={10,6:F1}) | detA11={11,6:F2} kap(A11)/kap(A)={12,4:F1}/{13,4:F1} | pts dir={14,7} vs y={15,4}, yk={16,7} ({17:F2}ms vs {18:F2}ms)",
                label, s, m, rkM, rIso, totalCosets, activeCosets, maxErrYK, maxErrCoset,
                covolLll, covolRref, detA11, condA11, condA,
                dirPts, yPts, ykPts, swDir.Elapsed.TotalMilliseconds, swWitt.Elapsed.TotalMilliseconds);
        }

        static double[,] MakeWellConditionedSPD(int s, double diag, double off)
        {
            double[,] A = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                A[i, i] = diag + 0.04 * i;
                for (int j = i + 1; j < s; j++)
                {
                    double v = off * (((i + j) % 2 == 0) ? 1.0 : -0.7);
                    A[i, j] = v;
                    A[j, i] = v;
                }
            }
            return A;
        }

        // Construct well-conditioned symmetric matrix M mod m with guaranteed hyperbolic Witt index (r_iso = s/2)
        static long[,] MakeHyperbolicMatrix(int s, long m, int seed)
        {
            // Start with block-diagonal hyperbolic planes [0 1; 1 0] repeated s/2 times, then conjugate by unimodular-ish GL_s(Z)
            long[,] H = new long[s, s];
            for (int i = 0; i < s; i += 2)
            {
                H[i, i + 1] = 1;
                H[i + 1, i] = 1;
            }
            Random rng = new Random(seed);
            for (int step = 0; step < 10; step++)
            {
                int i = rng.Next(s);
                int j = rng.Next(s);
                if (i == j) continue;
                long c = rng.Next(-2, 3);
                if (c == 0) continue;
                for (int k = 0; k < s; k++) H[i, k] += c * H[j, k];
                for (int k = 0; k < s; k++) H[k, i] += c * H[k, j];
            }
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    H[i, j] = MathUtils.Mod(H[i, j], m);
            return H;
        }

        static void RunAttack3C(List<MacroMatrixRecord> exported3A)
        {
            Console.WriteLine("\n===================================================================================");
            Console.WriteLine("ATTACK 3C: WITT / CHEVALLEY-WARNING ISOTROPIC SUBSPACE POISSON COLLAPSE");
            Console.WriteLine("===================================================================================");

            int[] oddMs = new int[] { 5, 7, 11, 13 };
            double rCutSq = 12.8;

            Console.WriteLine("\n--- Part 3C.1: Hyperbolic Well-Conditioned Forms (s=4 -> 2D quad, s=6 -> 3D quad) across m in {5,7,11,13} ---");
            foreach (int s in new int[] { 4, 6 })
            {
                double diag = (s == 4) ? 0.48 : 0.85;
                double[,] A = MakeWellConditionedSPD(s, diag, 0.05);
                double[] xi = new double[s];
                for (int i = 0; i < s; i++) xi[i] = 0.07 * (i + 1) - 0.13;

                foreach (int m in oddMs)
                {
                    long[,] Mhyp = MakeHyperbolicMatrix(s, m, 300 + s * 31 + m);
                    double eYK, eCos;
                    VerifyWittPoissonInstance("Hyperbolic M/m", s, m, Mhyp, false, A, xi, rCutSq, true, out eYK, out eCos);
                }
            }

            Console.WriteLine("\n--- Part 3C.2: Non-Hyperbolic s=4 (r_iso=1) and s=6 (r_iso=2) Forms (discriminant check) ---");
            {
                // s = 4 with non-square det mod 5 -> r_iso = 1 (diag(1, 1, 1, 2) has det = 2, non-square mod 5!)
                long[,] M4nonhyp = new long[,] {
                    { 1, 1, 0, 0 },
                    { 1, 2, 1, 0 },
                    { 0, 1, 2, 1 },
                    { 0, 0, 1, 3 }
                };
                // Compute det mod 5: let's force exact diag(1, 1, 1, 2) conjugated by unimodular
                long[,] D4 = new long[4, 4]; D4[0, 0] = 1; D4[1, 1] = 1; D4[2, 2] = 1; D4[3, 3] = 2;
                double[,] A4 = MakeWellConditionedSPD(4, 0.48, 0.04);
                double[] xi4 = new double[] { 0.11, -0.09, 0.05, -0.03 };
                double eYK, eCos;
                VerifyWittPoissonInstance("NonHyp s=4 (r=1)", 4, 5, D4, false, A4, xi4, rCutSq, true, out eYK, out eCos);

                // s = 6 with (-det) non-square mod 5 -> r_iso = 2 (diag(1, -1, 1, -1, 1, 2): det = 2, -det = 3, non-square mod 5!)
                long[,] D6 = new long[6, 6];
                D6[0, 0] = 1; D6[1, 1] = 4; D6[2, 2] = 1; D6[3, 3] = 4; D6[4, 4] = 1; D6[5, 5] = 2;
                double[,] A6 = MakeWellConditionedSPD(6, 0.85, 0.04);
                double[] xi6 = new double[] { 0.05, -0.07, 0.03, 0.09, -0.04, 0.06 };
                VerifyWittPoissonInstance("NonHyp s=6 (r=2)", 6, 5, D6, false, A6, xi6, rCutSq, true, out eYK, out eCos);
            }

            Console.WriteLine("\n--- Part 3C.3: Actual Attack 3A Macro Bilinear Matrices M_macro mod q (q=3 from ell=193, q=5 from ell=211) ---");
            foreach (MacroMatrixRecord rec in exported3A)
            {
                long q = (rec.Ell == 193) ? 3 : 5;
                int s = rec.S;
                double diag = (s == 4) ? 0.48 : 0.85;
                double[,] A = MakeWellConditionedSPD(s, diag, 0.05);
                double[] xi = new double[s];
                for (int i = 0; i < s; i++) xi[i] = 0.05 * (i + 1);
                double eYK, eCos;
                // Note MatTheta has 2*alpha_i on diag and beta_{ij}-alpha_i-alpha_j off-diag, representing (1/2) z^t MatTheta z!
                VerifyWittPoissonInstance(string.Format("3A M_mac(ell={0})", rec.Ell), s, q, rec.MatTheta, true, A, xi, rCutSq, true, out eYK, out eCos);
            }

            Console.WriteLine("\n--- Part 3C.4: Wide-Gaussian Regime (A << 1/m -> k collapses to O(1) points, 4D quad -> 2D quad speedup!) ---");
            {
                int s = 4;
                long m = 5;
                long[,] Mhyp = MakeHyperbolicMatrix(s, m, 999);
                double[] xi = new double[] { 0.13, -0.07, 0.19, -0.11 };
                double[,] Awide1 = MakeWellConditionedSPD(s, 0.035, 0.002);
                double eYK1, eCos1;
                VerifyWittPoissonInstance("Wide A=0.035 (4->2D)", s, m, Mhyp, false, Awide1, xi, rCutSq, true, out eYK1, out eCos1);

                double[,] Awide2 = MakeWellConditionedSPD(s, 0.018, 0.001);
                double eYK2, eCos2;
                VerifyWittPoissonInstance("Wide A=0.018 (4->2D)", s, m, Mhyp, false, Awide2, xi, rCutSq, true, out eYK2, out eCos2);
            }

            Console.WriteLine("\n[PASS] Attack 3C complete: All Witt isotropic decompositions, unimodular lifts, and Poisson collapses matched < 1e-11!");
        }

        public static void Main()
        {
            Console.WriteLine("===================================================================================");
            Console.WriteLine("EXPERIMENT 5: MACRO BLOCK ATTACKS (3A TATE NODAL AUDIT, 3B SMOOTH-SHIFTED CRT, 3C WITT COLLAPSE)");
            Console.WriteLine("===================================================================================");

            List<MacroMatrixRecord> exported = RunAttack3A();
            RunAttack3B();
            RunAttack3C(exported);

            Console.WriteLine("\nEXPERIMENT 5 ALL CHECKS PASSED!");
        }
    }
}
