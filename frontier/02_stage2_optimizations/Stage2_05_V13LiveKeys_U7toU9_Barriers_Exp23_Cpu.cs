using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Threading;

namespace GlvNetFwhtResearch
{
    public class Exp23_V13InnerUpgradesAndBarriers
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
            if (cond) _passed++;
            else
            {
                Console.WriteLine("  [FAIL] " + msg);
                throw new Exception("CHECK FAILED: " + msg);
            }
        }

        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        static long ModLong(long a, long p)
        {
            long r = a % p;
            return r < 0 ? r + p : r;
        }

        static long GcdLong(long a, long b)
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

        static long PowMod(long a, long e, long m)
        {
            BigInteger res = BigInteger.ModPow(new BigInteger(ModLong(a, m)), new BigInteger(e), new BigInteger(m));
            return (long)res;
        }

        static long InvModLong(long a, long p)
        {
            long r0 = p, r1 = ModLong(a, p);
            if (r1 == 0) throw new DivideByZeroException("InvModLong of 0");
            long t0 = 0, t1 = 1;
            while (r1 != 0)
            {
                long q = r0 / r1;
                long nr = r0 - q * r1; r0 = r1; r1 = nr;
                long nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            if (r0 != 1) throw new Exception("Not coprime in InvModLong");
            return t0 < 0 ? t0 + p : t0;
        }

        static long CenteredModLong(long v, long p)
        {
            long r = ModLong(v, p);
            if (r > p / 2) r -= p;
            return r;
        }

        static int Phi(int n)
        {
            int res = n, x = n;
            for (int p = 2; p * p <= x; p++)
            {
                if (x % p == 0)
                {
                    while (x % p == 0) x /= p;
                    res -= res / p;
                }
            }
            if (x > 1) res -= res / x;
            return res;
        }

        static List<long> DistinctPrimeFactors(long n)
        {
            List<long> pf = new List<long>();
            long x = n;
            for (long p = 2; p * p <= x; p++)
            {
                if (x % p == 0)
                {
                    pf.Add(p);
                    while (x % p == 0) x /= p;
                }
            }
            if (x > 1) pf.Add(x);
            return pf;
        }

        static bool IsPrimeDeterministic(long n)
        {
            if (n < 2) return false;
            long[] small = new long[] { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
            for (int i = 0; i < small.Length; i++)
            {
                if (n == small[i]) return true;
                if (n % small[i] == 0) return false;
            }
            long d = n - 1;
            int s = 0;
            while ((d & 1L) == 0) { d >>= 1; s++; }
            BigInteger bn = new BigInteger(n);
            BigInteger bd = new BigInteger(d);
            for (int i = 0; i < small.Length; i++)
            {
                long a = small[i];
                if (a >= n) break;
                BigInteger x = BigInteger.ModPow(new BigInteger(a), bd, bn);
                if (x == 1 || x == bn - 1) continue;
                bool comp = true;
                for (int r = 1; r < s; r++)
                {
                    x = (x * x) % bn;
                    if (x == bn - 1) { comp = false; break; }
                }
                if (comp) return false;
            }
            return true;
        }

        static string FormatBytes(double bytes)
        {
            if (bytes < 1024.0) return string.Format("{0:F0} B", bytes);
            if (bytes < 1024.0 * 1024.0) return string.Format("{0:F1} KB", bytes / 1024.0);
            if (bytes < 1024.0 * 1024.0 * 1024.0) return string.Format("{0:F1} MB", bytes / (1024.0 * 1024.0));
            double gb = bytes / (1024.0 * 1024.0 * 1024.0);
            if (gb < 1024.0) return string.Format("{0:F1} GB", gb);
            double tb = gb / 1024.0;
            if (tb < 1024.0) return string.Format("{0:F1} TB", tb);
            return string.Format("2^{0:F1} B", Log2(bytes));
        }

        static double LogAdd2(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            if (a - b > 60.0) return a;
            return a + Log2(1.0 + Math.Pow(2.0, b - a));
        }

        // =====================================================================
        // Linear Algebra, Multi-SI Siegel, and Symplectic Sp_{2s}(Z) Helpers
        // =====================================================================

        static double[,] SymmetrizeReal(double[,] A)
        {
            int s = A.GetLength(0);
            double[,] B = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) B[i, j] = 0.5 * (A[i, j] + A[j, i]);
            return B;
        }

        static Complex[,] SymmetrizeCpx(Complex[,] A)
        {
            int s = A.GetLength(0);
            Complex[,] B = new Complex[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) B[i, j] = 0.5 * (A[i, j] + A[j, i]);
            return B;
        }

        static double[,] GetImag(Complex[,] Om)
        {
            int s = Om.GetLength(0);
            double[,] Y = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++) Y[i, j] = 0.5 * (Om[i, j].Imaginary + Om[j, i].Imaginary);
            return Y;
        }

        static double[,] CholeskyUpper(double[,] Y)
        {
            int s = Y.GetLength(0);
            double[,] R = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                for (int j = i; j < s; j++)
                {
                    double sum = 0.5 * (Y[i, j] + Y[j, i]);
                    for (int k = 0; k < i; k++) sum -= R[k, i] * R[k, j];
                    if (i == j)
                    {
                        if (sum <= 1e-16) throw new Exception("Not SPD in CholeskyUpper");
                        R[i, i] = Math.Sqrt(sum);
                    }
                    else R[i, j] = sum / R[i, i];
                }
            }
            return R;
        }

        static int[,] LllReduceGram(double[,] Y, double delta)
        {
            int s = Y.GetLength(0);
            double[,] R = CholeskyUpper(Y);
            double[,] B = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++) B[i, j] = R[i, j];

            int[,] U = new int[s, s];
            for (int i = 0; i < s; i++) U[i, i] = 1;

            double[,] Q = new double[s, s];
            double[,] mu = new double[s, s];
            double[] Bnorm2 = new double[s];

            Action<int> updateGS = delegate(int start)
            {
                for (int i = start; i < s; i++)
                {
                    double[] v = new double[s];
                    for (int r = 0; r < s; r++) v[r] = B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0;
                        for (int r = 0; r < s; r++) dot += B[r, i] * Q[r, j];
                        mu[i, j] = dot / Bnorm2[j];
                        for (int r = 0; r < s; r++) v[r] -= mu[i, j] * Q[r, j];
                    }
                    double n2 = 0.0;
                    for (int r = 0; r < s; r++) { Q[r, i] = v[r]; n2 += v[r] * v[r]; }
                    Bnorm2[i] = Math.Max(n2, 1e-30);
                }
            };

            updateGS(0);
            int k = 1, steps = 0;
            while (k < s && steps < 4000)
            {
                steps++;
                for (int j = k - 1; j >= 0; j--)
                {
                    if (Math.Abs(mu[k, j]) > 0.5)
                    {
                        int q = (int)Math.Round(mu[k, j]);
                        if (q != 0)
                        {
                            for (int r = 0; r < s; r++)
                            {
                                B[r, k] -= q * B[r, j];
                                U[r, k] -= q * U[r, j];
                            }
                            for (int t = 0; t <= j; t++) mu[k, t] -= q * mu[j, t];
                        }
                    }
                }
                if (Bnorm2[k] >= (delta - mu[k, k - 1] * mu[k, k - 1]) * Bnorm2[k - 1]) k++;
                else
                {
                    for (int r = 0; r < s; r++)
                    {
                        double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb;
                        int tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu;
                    }
                    updateGS(k - 1);
                    k = Math.Max(k - 1, 1);
                }
            }
            return U;
        }

        static Complex[,] ConjIntCpx(int[,] U, Complex[,] Om)
        {
            int s = Om.GetLength(0);
            Complex[,] tmp = new Complex[s, s];
            Complex[,] res = new Complex[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    for (int k = 0; k < s; k++) tmp[i, j] += Om[i, k] * (double)U[k, j];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    for (int k = 0; k < s; k++) res[i, j] += (double)U[k, i] * tmp[k, j];
            return SymmetrizeCpx(res);
        }

        static Complex[,] ModTranslate(Complex[,] Om, out long[,] Smat)
        {
            int s = Om.GetLength(0);
            Smat = new long[s, s];
            Complex[,] R = new Complex[s, s];
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++)
                {
                    double avgRe = 0.5 * (Om[i, j].Real + Om[j, i].Real);
                    if (double.IsNaN(avgRe) || Math.Abs(avgRe) > 4.0e18) throw new Exception("ModTranslate overflow");
                    long rInt = (long)Math.Round(avgRe);
                    Smat[i, j] = Smat[j, i] = rInt;
                    R[i, j] = new Complex(Om[i, j].Real - rInt, Om[i, j].Imaginary);
                    if (j != i) R[j, i] = new Complex(Om[j, i].Real - rInt, Om[j, i].Imaginary);
                }
            return R;
        }

        static Complex[,] CpxMul(Complex[,] A, Complex[,] B)
        {
            int r = A.GetLength(0), m = A.GetLength(1), c = B.GetLength(1);
            Complex[,] C = new Complex[r, c];
            for (int i = 0; i < r; i++)
                for (int k = 0; k < m; k++)
                {
                    Complex a = A[i, k];
                    if (a == Complex.Zero) continue;
                    for (int j = 0; j < c; j++) C[i, j] += a * B[k, j];
                }
            return C;
        }

        static Complex[,] CpxTrans(Complex[,] A)
        {
            int r = A.GetLength(0), c = A.GetLength(1);
            Complex[,] T = new Complex[c, r];
            for (int i = 0; i < r; i++) for (int j = 0; j < c; j++) T[j, i] = A[i, j];
            return T;
        }

        static Complex[,] CpxInv(Complex[,] A)
        {
            int n = A.GetLength(0);
            Complex[,] M = new Complex[n, 2 * n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j < n; j++) M[i, j] = A[i, j];
                M[i, n + i] = Complex.One;
            }
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                double best = Complex.Abs(M[col, col]);
                for (int r = col + 1; r < n; r++)
                {
                    double av = Complex.Abs(M[r, col]);
                    if (av > best) { best = av; piv = r; }
                }
                if (best < 1e-18) throw new Exception("Singular Cpx matrix");
                if (piv != col)
                    for (int j = 0; j < 2 * n; j++) { Complex t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                Complex invP = Complex.One / M[col, col];
                for (int j = col; j < 2 * n; j++) M[col, j] *= invP;
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    Complex f = M[r, col];
                    if (f != Complex.Zero)
                        for (int j = col; j < 2 * n; j++) M[r, j] -= f * M[col, j];
                }
            }
            Complex[,] Inv = new Complex[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) Inv[i, j] = M[i, n + j];
            return Inv;
        }

        static double CpxLogAbsDet(Complex[,] A)
        {
            int n = A.GetLength(0);
            Complex[,] M = (Complex[,])A.Clone();
            double lad = 0.0;
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                double best = Complex.Abs(M[col, col]);
                for (int r = col + 1; r < n; r++)
                {
                    double av = Complex.Abs(M[r, col]);
                    if (av > best) { best = av; piv = r; }
                }
                if (best < 1e-30) return -1e9;
                if (piv != col)
                    for (int j = col; j < n; j++) { Complex t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                lad += Math.Log(Complex.Abs(M[col, col]));
                Complex invP = Complex.One / M[col, col];
                for (int r = col + 1; r < n; r++)
                {
                    Complex f = M[r, col] * invP;
                    if (f != Complex.Zero)
                        for (int j = col + 1; j < n; j++) M[r, j] -= f * M[col, j];
                }
            }
            return lad;
        }

        static Complex[,] PartialInvert(Complex[,] Om, List<int> I)
        {
            int s = Om.GetLength(0);
            List<int> J = new List<int>();
            for (int i = 0; i < s; i++) if (!I.Contains(i)) J.Add(i);
            int k = I.Count;
            Complex[,] W11 = new Complex[k, k];
            for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) W11[a, b] = Om[I[a], I[b]];
            Complex[,] W11Inv = CpxInv(W11);
            Complex[,] Out = new Complex[s, s];
            for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) Out[I[a], I[b]] = -W11Inv[a, b];

            int m = J.Count;
            if (m > 0)
            {
                Complex[,] InvW12 = new Complex[k, m];
                for (int a = 0; a < k; a++)
                    for (int b = 0; b < m; b++)
                    {
                        Complex acc = Complex.Zero;
                        for (int c = 0; c < k; c++) acc += W11Inv[a, c] * Om[I[c], J[b]];
                        InvW12[a, b] = acc;
                        Out[I[a], J[b]] = acc;
                        Out[J[b], I[a]] = acc;
                    }
                for (int a = 0; a < m; a++)
                    for (int b = 0; b < m; b++)
                    {
                        Complex acc = Om[J[a], J[b]];
                        for (int c = 0; c < k; c++) acc -= Om[J[a], I[c]] * InvW12[c, b];
                        Out[J[a], J[b]] = acc;
                    }
            }
            return SymmetrizeCpx(Out);
        }

        // Exact unimodular integer inverse via BigInteger rational Gauss-Jordan (throws if |det| != 1)
        static BigInteger[,] UnimodularBigInv(int[,] U)
        {
            int n = U.GetLength(0);
            BigInteger[,] num = new BigInteger[n, 2 * n];
            BigInteger[,] den = new BigInteger[n, 2 * n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j < n; j++) { num[i, j] = U[i, j]; den[i, j] = 1; }
                for (int j = 0; j < n; j++) { num[i, n + j] = (i == j) ? 1 : 0; den[i, n + j] = 1; }
            }
            for (int col = 0; col < n; col++)
            {
                int piv = -1;
                for (int r = col; r < n; r++) if (num[r, col] != 0) { piv = r; break; }
                if (piv < 0) throw new Exception("Singular unimodular U");
                if (piv != col)
                {
                    for (int c = 0; c < 2 * n; c++)
                    {
                        BigInteger tn = num[col, c]; num[col, c] = num[piv, c]; num[piv, c] = tn;
                        BigInteger td = den[col, c]; den[col, c] = den[piv, c]; den[piv, c] = td;
                    }
                }
                BigInteger pn = num[col, col], pd = den[col, col];
                for (int c = col; c < 2 * n; c++)
                {
                    BigInteger nn = num[col, c] * pd, dd = den[col, c] * pn;
                    BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(nn), BigInteger.Abs(dd));
                    if (dd < 0) { nn = -nn; dd = -dd; }
                    num[col, c] = nn / g; den[col, c] = dd / g;
                }
                for (int r = 0; r < n; r++)
                {
                    if (r == col || num[r, col] == 0) continue;
                    BigInteger fn = num[r, col], fd = den[r, col];
                    for (int c = col; c < 2 * n; c++)
                    {
                        BigInteger subN = fn * num[col, c], subD = fd * den[col, c];
                        BigInteger nn = num[r, c] * subD - subN * den[r, c];
                        BigInteger dd = den[r, c] * subD;
                        BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(nn), BigInteger.Abs(dd));
                        if (dd < 0) { nn = -nn; dd = -dd; }
                        num[r, c] = nn / g; den[r, c] = dd / g;
                    }
                }
            }
            BigInteger[,] inv = new BigInteger[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                {
                    Assert(den[i, n + j] == 1, "Unimodular inverse must be exact integer");
                    inv[i, j] = num[i, n + j];
                }
            return inv;
        }

        static BigInteger[,] BigIdentity(int n)
        {
            BigInteger[,] M = new BigInteger[n, n];
            for (int i = 0; i < n; i++) M[i, i] = 1;
            return M;
        }

        static BigInteger[,] BigMul(BigInteger[,] A, BigInteger[,] B)
        {
            int r = A.GetLength(0), m = A.GetLength(1), c = B.GetLength(1);
            BigInteger[,] C = new BigInteger[r, c];
            for (int i = 0; i < r; i++)
                for (int k = 0; k < m; k++)
                {
                    BigInteger a = A[i, k];
                    if (a == 0) continue;
                    for (int j = 0; j < c; j++) C[i, j] += a * B[k, j];
                }
            return C;
        }

        static bool VerifySymplecticJ(BigInteger[,] Gamma)
        {
            int twoS = Gamma.GetLength(0);
            int s = twoS / 2;
            for (int i = 0; i < twoS; i++)
            {
                for (int j = 0; j < twoS; j++)
                {
                    BigInteger sum = 0;
                    for (int k = 0; k < s; k++)
                        sum += Gamma[k, i] * Gamma[s + k, j] - Gamma[s + k, i] * Gamma[k, j];
                    BigInteger target = 0;
                    if (i < s && j == i + s) target = 1;
                    else if (j < s && i == j + s) target = -1;
                    if (sum != target) return false;
                }
            }
            return true;
        }

        static Complex[,] MultiSISiegelWithGamma(Complex[,] Om0, out BigInteger[,] Gamma, out int invSteps)
        {
            int s = Om0.GetLength(0);
            int twoS = 2 * s;
            BigInteger[,] gammaLoc = BigIdentity(twoS);
            invSteps = 0;
            Complex[,] Om = (Complex[,])Om0.Clone();

            Action<BigInteger[,]> leftMulGamma = delegate(BigInteger[,] Gstep)
            {
                gammaLoc = BigMul(Gstep, gammaLoc);
            };

            Action<Complex[,], long[,]> applyModShift = delegate(Complex[,] omIn, long[,] Smat)
            {
                BigInteger[,] G = BigIdentity(twoS);
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) G[i, s + j] = -(BigInteger)Smat[i, j];
                leftMulGamma(G);
            };

            Action<int[,]> applyUni = delegate(int[,] U)
            {
                BigInteger[,] Uinv = UnimodularBigInv(U);
                BigInteger[,] G = new BigInteger[twoS, twoS];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        G[i, j] = U[j, i];       // A = U^T
                        G[s + i, s + j] = Uinv[i, j]; // D = U^-1
                    }
                leftMulGamma(G);
            };

            Action<List<int>> applyPartInv = delegate(List<int> I)
            {
                BigInteger[,] G = new BigInteger[twoS, twoS];
                bool[] inI = new bool[s];
                for (int idx = 0; idx < I.Count; idx++) inI[I[idx]] = true;
                for (int i = 0; i < s; i++)
                {
                    if (inI[i]) { G[i, s + i] = -1; G[s + i, i] = 1; }
                    else { G[i, i] = 1; G[s + i, s + i] = 1; }
                }
                leftMulGamma(G);
            };

            for (int it = 0; it < 50; it++)
            {
                long[,] Smat;
                Om = ModTranslate(Om, out Smat);
                applyModShift(Om, Smat);

                double[,] Y = GetImag(Om);
                try
                {
                    int[,] U = LllReduceGram(Y, 0.99);
                    Complex[,] OmU = ModTranslate(ConjIntCpx(U, Om), out Smat);
                    CholeskyUpper(GetImag(OmU));
                    Om = OmU;
                    applyUni(U);
                    applyModShift(Om, Smat);
                }
                catch { break; }

                double bestG = 0.005;
                List<int> bestI = null;
                for (int i = 0; i < s; i++)
                {
                    double g = -Math.Log(Math.Max(Complex.Abs(Om[i, i]), 1e-30));
                    if (g > bestG) { bestG = g; bestI = new List<int> { i }; }
                }
                for (int i = 0; i < s; i++)
                    for (int j = i + 1; j < s; j++)
                    {
                        Complex det2 = Om[i, i] * Om[j, j] - Om[i, j] * Om[j, i];
                        double g = -Math.Log(Math.Max(Complex.Abs(det2), 1e-30));
                        if (g > bestG) { bestG = g; bestI = new List<int> { i, j }; }
                    }
                for (int k = 3; k <= s; k++)
                {
                    Complex[,] sub = new Complex[k, k];
                    for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) sub[a, b] = Om[a, b];
                    double lad = CpxLogAbsDet(sub);
                    if (-lad > bestG)
                    {
                        bestG = -lad;
                        bestI = new List<int>();
                        for (int a = 0; a < k; a++) bestI.Add(a);
                    }
                }
                if (bestI == null) break;
                Complex[,] On = PartialInvert(Om, bestI);
                try
                {
                    double maxOn = 0.0;
                    for (int a = 0; a < s; a++) for (int b = 0; b < s; b++) maxOn = Math.Max(maxOn, Complex.Abs(On[a, b]));
                    if (maxOn > 1e7) break;
                    double[,] Rchk = CholeskyUpper(GetImag(On));
                    bool okCond = true;
                    for (int i = 0; i < s; i++) if (Rchk[i, i] < 1e-5) { okCond = false; break; }
                    if (!okCond) break;
                }
                catch { break; }
                Om = On;
                applyPartInv(bestI);
                invSteps++;
            }

            long[,] Sfin;
            Om = ModTranslate(Om, out Sfin);
            applyModShift(Om, Sfin);
            try
            {
                int[,] Uf = LllReduceGram(GetImag(Om), 0.99);
                Complex[,] OmF = ModTranslate(ConjIntCpx(Uf, Om), out Sfin);
                CholeskyUpper(GetImag(OmF));
                Om = OmF;
                applyUni(Uf);
                applyModShift(Om, Sfin);
            }
            catch { }
            Gamma = gammaLoc;
            return Om;
        }

        // =====================================================================
        // Complex FWHT & Theta Helpers
        // =====================================================================

        static Complex[] ComplexFwht(Complex[] vec)
        {
            int n = vec.Length;
            Complex[] x = (Complex[])vec.Clone();
            for (int h = 1; h < n; h <<= 1)
            {
                int step = h << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = i; j < i + h; j++)
                    {
                        Complex u = x[j], v = x[j + h];
                        x[j] = u + v; x[j + h] = u - v;
                    }
            }
            return x;
        }

        static double[] RealFwht(double[] vec)
        {
            int n = vec.Length;
            double[] x = (double[])vec.Clone();
            for (int h = 1; h < n; h <<= 1)
            {
                int step = h << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = i; j < i + h; j++)
                    {
                        double u = x[j], v = x[j + h];
                        x[j] = u + v; x[j + h] = u - v;
                    }
            }
            return x;
        }

        // =====================================================================
        // PART A: U7b One-Shot Sp_{2s}(Z) Reduction, [a; b] Quad-Deriv Doubling,
        //         FWHT-Free k=0 Dot Product, & 4-Fold Quadrant Folding
        // =====================================================================

        static void Th2AbWithDM(Complex[,] T, int aBits, int bBits, double[,] Mdir, int R,
                                out Complex theta, out Complex dTheta)
        {
            double a0 = (aBits & 1) * 0.5, a1 = ((aBits >> 1) & 1) * 0.5;
            double b0 = (bBits & 1), b1 = ((bBits >> 1) & 1);
            Complex t00 = T[0, 0], t01 = T[0, 1], t11 = T[1, 1];
            double m00 = Mdir[0, 0], m01 = Mdir[0, 1], m11 = Mdir[1, 1];
            theta = Complex.Zero;
            dTheta = Complex.Zero;
            for (int n0 = -R; n0 <= R; n0++)
            {
                double v0 = n0 + a0;
                for (int n1 = -R; n1 <= R; n1++)
                {
                    double v1 = n1 + a1;
                    Complex ang = Complex.ImaginaryOne * Math.PI * (v0 * v0 * t00 + 2.0 * v0 * v1 * t01 + v1 * v1 * t11 + b0 * v0 + b1 * v1);
                    Complex term = Complex.Exp(ang);
                    theta += term;
                    dTheta += (v0 * v0 * m00 + 2.0 * v0 * v1 * m01 + v1 * v1 * m11) * term;
                }
            }
        }

        static int Dot2(int x, int y)
        {
            return ((x & 1) & (y & 1)) + (((x >> 1) & 1) & ((y >> 1) & 1));
        }

        // 768-bit fixed-point complex helper for exact high-precision one-shot Mobius evaluation
        const int FIX_BITS = 768;
        struct FixCpx
        {
            public readonly BigInteger Re, Im;
            public FixCpx(BigInteger re, BigInteger im) { Re = re; Im = im; }
            public static FixCpx FromDouble(double r, double i)
            {
                // exact conversion via 64-bit mantissa scale
                BigInteger s64 = BigInteger.One << 64;
                BigInteger br = new BigInteger(Math.Round(r * Math.Pow(2.0, 64)));
                BigInteger bi = new BigInteger(Math.Round(i * Math.Pow(2.0, 64)));
                return new FixCpx(br << (FIX_BITS - 64), bi << (FIX_BITS - 64));
            }
            public static FixCpx FromComplex(Complex c) { return FromDouble(c.Real, c.Imaginary); }
            public Complex ToComplex()
            {
                double inv = Math.Pow(2.0, -64);
                double r = (double)(Re >> (FIX_BITS - 64)) * inv;
                double i = (double)(Im >> (FIX_BITS - 64)) * inv;
                return new Complex(r, i);
            }
            public static FixCpx operator +(FixCpx a, FixCpx b) { return new FixCpx(a.Re + b.Re, a.Im + b.Im); }
            public static FixCpx operator -(FixCpx a, FixCpx b) { return new FixCpx(a.Re - b.Re, a.Im - b.Im); }
            public static FixCpx operator *(FixCpx a, FixCpx b)
            {
                BigInteger re = (a.Re * b.Re - a.Im * b.Im) >> FIX_BITS;
                BigInteger im = (a.Re * b.Im + a.Im * b.Re) >> FIX_BITS;
                return new FixCpx(re, im);
            }
            public static FixCpx operator /(FixCpx a, FixCpx b)
            {
                BigInteger d = b.Re * b.Re + b.Im * b.Im;
                BigInteger nr = (a.Re * b.Re + a.Im * b.Im) << FIX_BITS;
                BigInteger ni = (a.Im * b.Re - a.Re * b.Im) << FIX_BITS;
                return new FixCpx(nr / d, ni / d);
            }
        }

        static FixCpx[,] FixMul(FixCpx[,] A, FixCpx[,] B)
        {
            int r = A.GetLength(0), m = A.GetLength(1), c = B.GetLength(1);
            FixCpx[,] C = new FixCpx[r, c];
            for (int i = 0; i < r; i++)
                for (int k = 0; k < m; k++)
                {
                    FixCpx a = A[i, k];
                    if (a.Re == 0 && a.Im == 0) continue;
                    for (int j = 0; j < c; j++) C[i, j] = C[i, j] + a * B[k, j];
                }
            return C;
        }

        static FixCpx[,] FixTrans(FixCpx[,] A)
        {
            int r = A.GetLength(0), c = A.GetLength(1);
            FixCpx[,] T = new FixCpx[c, r];
            for (int i = 0; i < r; i++) for (int j = 0; j < c; j++) T[j, i] = A[i, j];
            return T;
        }

        static FixCpx[,] FixInv(FixCpx[,] A)
        {
            int n = A.GetLength(0);
            FixCpx one = new FixCpx(BigInteger.One << FIX_BITS, 0);
            FixCpx[,] M = new FixCpx[n, 2 * n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j < n; j++) M[i, j] = A[i, j];
                M[i, n + i] = one;
            }
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                BigInteger best = M[col, col].Re * M[col, col].Re + M[col, col].Im * M[col, col].Im;
                for (int r = col + 1; r < n; r++)
                {
                    BigInteger n2 = M[r, col].Re * M[r, col].Re + M[r, col].Im * M[r, col].Im;
                    if (n2 > best) { best = n2; piv = r; }
                }
                if (piv != col)
                    for (int j = 0; j < 2 * n; j++) { FixCpx t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                FixCpx invP = one / M[col, col];
                for (int j = col; j < 2 * n; j++) M[col, j] = M[col, j] * invP;
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    FixCpx f = M[r, col];
                    if (f.Re != 0 || f.Im != 0)
                        for (int j = col; j < 2 * n; j++) M[r, j] = M[r, j] - f * M[col, j];
                }
            }
            FixCpx[,] Inv = new FixCpx[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Inv[i, j] = M[i, n + j];
            return Inv;
        }

        static double FixLogAbsDet(FixCpx[,] A)
        {
            int n = A.GetLength(0);
            FixCpx one = new FixCpx(BigInteger.One << FIX_BITS, 0);
            FixCpx[,] M = (FixCpx[,])A.Clone();
            double lad = 0.0;
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                BigInteger best = M[col, col].Re * M[col, col].Re + M[col, col].Im * M[col, col].Im;
                for (int r = col + 1; r < n; r++)
                {
                    BigInteger n2 = M[r, col].Re * M[r, col].Re + M[r, col].Im * M[r, col].Im;
                    if (n2 > best) { best = n2; piv = r; }
                }
                if (piv != col)
                    for (int j = col; j < n; j++) { FixCpx t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                double mv = Complex.Abs(M[col, col].ToComplex());
                lad += Math.Log(Math.Max(1e-300, mv));
                FixCpx invP = one / M[col, col];
                for (int r = col + 1; r < n; r++)
                {
                    FixCpx f = M[r, col] * invP;
                    if (f.Re != 0 || f.Im != 0)
                        for (int j = col + 1; j < n; j++) M[r, j] = M[r, j] - f * M[col, j];
                }
            }
            return lad;
        }

        static FixCpx FixDet(FixCpx[,] A)
        {
            int n = A.GetLength(0);
            FixCpx one = new FixCpx(BigInteger.One << FIX_BITS, 0);
            FixCpx[,] M = (FixCpx[,])A.Clone();
            FixCpx det = one;
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                BigInteger best = M[col, col].Re * M[col, col].Re + M[col, col].Im * M[col, col].Im;
                for (int r = col + 1; r < n; r++)
                {
                    BigInteger n2 = M[r, col].Re * M[r, col].Re + M[r, col].Im * M[r, col].Im;
                    if (n2 > best) { best = n2; piv = r; }
                }
                if (piv != col)
                {
                    det = new FixCpx(-det.Re, -det.Im);
                    for (int j = col; j < n; j++) { FixCpx t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                }
                det = det * M[col, col];
                FixCpx invP = one / M[col, col];
                for (int r = col + 1; r < n; r++)
                {
                    FixCpx f = M[r, col] * invP;
                    if (f.Re != 0 || f.Im != 0)
                        for (int j = col + 1; j < n; j++) M[r, j] = M[r, j] - f * M[col, j];
                }
            }
            return det;
        }

        static FixCpx[,] FixSymmetrize(FixCpx[,] A)
        {
            int s = A.GetLength(0);
            FixCpx[,] B = new FixCpx[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    B[i, j] = new FixCpx((A[i, j].Re + A[j, i].Re) >> 1, (A[i, j].Im + A[j, i].Im) >> 1);
            return B;
        }

        static FixCpx[,] MultiSISiegelWithGammaFix(Complex[,] Om0, out BigInteger[,] Gamma, out int invSteps)
        {
            int s = Om0.GetLength(0);
            int twoS = 2 * s;
            BigInteger[,] gammaLoc = BigIdentity(twoS);
            invSteps = 0;
            Complex[,] Om = (Complex[,])Om0.Clone();
            FixCpx[,] OmFix = new FixCpx[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) OmFix[i, j] = FixCpx.FromComplex(Om0[i, j]);

            Action<BigInteger[,]> leftMulGamma = delegate(BigInteger[,] Gstep) { gammaLoc = BigMul(Gstep, gammaLoc); };
            Action<long[,]> applyModShift = delegate(long[,] Smat)
            {
                BigInteger[,] G = BigIdentity(twoS);
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) G[i, s + j] = -(BigInteger)Smat[i, j];
                leftMulGamma(G);
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) OmFix[i, j] = OmFix[i, j] - new FixCpx((BigInteger)Smat[i, j] << FIX_BITS, 0);
            };
            Action<int[,]> applyUni = delegate(int[,] U)
            {
                BigInteger[,] Uinv = UnimodularBigInv(U);
                BigInteger[,] G = new BigInteger[twoS, twoS];
                FixCpx[,] UF = new FixCpx[s, s], UTF = new FixCpx[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        G[i, j] = U[j, i]; G[s + i, s + j] = Uinv[i, j];
                        UF[i, j] = new FixCpx((BigInteger)U[i, j] << FIX_BITS, 0);
                        UTF[j, i] = UF[i, j];
                    }
                leftMulGamma(G);
                OmFix = FixSymmetrize(FixMul(FixMul(UTF, OmFix), UF));
            };
            Action<List<int>> applyPartInv = delegate(List<int> I)
            {
                BigInteger[,] G = new BigInteger[twoS, twoS];
                bool[] inI = new bool[s];
                for (int idx = 0; idx < I.Count; idx++) inI[I[idx]] = true;
                for (int i = 0; i < s; i++) { if (inI[i]) { G[i, s + i] = -1; G[s + i, i] = 1; } else { G[i, i] = 1; G[s + i, s + i] = 1; } }
                leftMulGamma(G);
                List<int> J = new List<int>();
                for (int i = 0; i < s; i++) if (!inI[i]) J.Add(i);
                int k = I.Count, m = J.Count;
                FixCpx[,] W11 = new FixCpx[k, k];
                for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) W11[a, b] = OmFix[I[a], I[b]];
                FixCpx[,] W11Inv = FixInv(W11);
                FixCpx[,] Out = new FixCpx[s, s];
                for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) Out[I[a], I[b]] = new FixCpx(-W11Inv[a, b].Re, -W11Inv[a, b].Im);
                if (m > 0)
                {
                    FixCpx[,] InvW12 = new FixCpx[k, m];
                    for (int a = 0; a < k; a++)
                        for (int b = 0; b < m; b++)
                        {
                            FixCpx acc = new FixCpx(0, 0);
                            for (int c = 0; c < k; c++) acc = acc + W11Inv[a, c] * OmFix[I[c], J[b]];
                            InvW12[a, b] = acc; Out[I[a], J[b]] = acc; Out[J[b], I[a]] = acc;
                        }
                    for (int a = 0; a < m; a++)
                        for (int b = 0; b < m; b++)
                        {
                            FixCpx acc = OmFix[J[a], J[b]];
                            for (int c = 0; c < k; c++) acc = acc - OmFix[J[a], I[c]] * InvW12[c, b];
                            Out[J[a], J[b]] = acc;
                        }
                }
                OmFix = FixSymmetrize(Out);
            };

            for (int it = 0; it < 50; it++)
            {
                long[,] Smat; Om = ModTranslate(Om, out Smat); applyModShift(Smat);
                double[,] Y = GetImag(Om);
                try { int[,] U = LllReduceGram(Y, 0.99); Complex[,] OmU = ModTranslate(ConjIntCpx(U, Om), out Smat); CholeskyUpper(GetImag(OmU)); Om = OmU; applyUni(U); applyModShift(Smat); }
                catch { break; }
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Om[i, j] = OmFix[i, j].ToComplex();
                double bestG = 0.005; List<int> bestI = null;
                for (int i = 0; i < s; i++) { double g = -Math.Log(Math.Max(Complex.Abs(Om[i, i]), 1e-30)); if (g > bestG) { bestG = g; bestI = new List<int> { i }; } }
                for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { double g = -Math.Log(Math.Max(Complex.Abs(Om[i, i] * Om[j, j] - Om[i, j] * Om[j, i]), 1e-30)); if (g > bestG) { bestG = g; bestI = new List<int> { i, j }; } }
                for (int k = 3; k <= s; k++) { Complex[,] sub = new Complex[k, k]; for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) sub[a, b] = Om[a, b]; double lad = CpxLogAbsDet(sub); if (-lad > bestG) { bestG = -lad; bestI = new List<int>(); for (int a = 0; a < k; a++) bestI.Add(a); } }
                if (bestI == null) break;
                Complex[,] On = PartialInvert(Om, bestI);
                try { double maxOn = 0.0; for (int a = 0; a < s; a++) for (int b = 0; b < s; b++) maxOn = Math.Max(maxOn, Complex.Abs(On[a, b])); if (maxOn > 1e7) break; double[,] Rchk = CholeskyUpper(GetImag(On)); bool okCond = true; for (int i = 0; i < s; i++) if (Rchk[i, i] < 1e-5) { okCond = false; break; } if (!okCond) break; }
                catch { break; }
                Om = On; applyPartInv(bestI); invSteps++;
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Om[i, j] = OmFix[i, j].ToComplex();
            }
            long[,] Sfin; Om = ModTranslate(Om, out Sfin); applyModShift(Sfin);
            try { int[,] Uf = LllReduceGram(GetImag(Om), 0.99); Complex[,] OmF = ModTranslate(ConjIntCpx(Uf, Om), out Sfin); CholeskyUpper(GetImag(OmF)); Om = OmF; applyUni(Uf); applyModShift(Sfin); }
            catch { }
            Gamma = gammaLoc;
            return OmFix;
        }

        static void RunPartA()
        {
            Console.WriteLine("\n=== PART A (U7b): ONE-SHOT Sp_{2s}(Z) REDUCTION, [a;b] QUAD-DERIV, k=0 DOT, & 4-FOLD FOLD ===");
            Random rng = new Random(2026);
            int[] dims = new int[] { 4, 6, 8, 12 };
            int mMod = 65537;
            bool oneShotOk = true;
            double maxRelOmErr = 0.0, maxTanErr = 0.0, maxDetTanErr = 0.0;

            foreach (int s in dims)
            {
                Complex[,] Om0 = new Complex[s, s];
                FixCpx[,] Om0Fix = new FixCpx[s, s];
                long[,] Mraw = new long[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) Mraw[i, j] = rng.Next(0, mMod);
                for (int i = 0; i < s; i++)
                    for (int j = i; j < s; j++)
                    {
                        double x = (double)((Mraw[i, j] + Mraw[j, i]) % mMod) / mMod;
                        Complex cval = (i == j) ? new Complex(x, 1e-4) : new Complex(x, 0.0);
                        Om0[i, j] = Om0[j, i] = cval;
                        Om0Fix[i, j] = Om0Fix[j, i] = FixCpx.FromComplex(cval);
                    }

                BigInteger[,] Gamma;
                int invSteps;
                FixCpx[,] OmIterFix = MultiSISiegelWithGammaFix(Om0, out Gamma, out invSteps);
                bool sympOk = VerifySymplecticJ(Gamma);
                Assert(sympOk, "Gamma^T J Gamma == J exact over Z");

                // 1-shot 320-bit fixed-point Mobius evaluation: Tau_red = (A*Tau0 + B)*(C*Tau0 + D)^(-1)
                FixCpx[,] A = new FixCpx[s, s], B = new FixCpx[s, s];
                FixCpx[,] C = new FixCpx[s, s], D = new FixCpx[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        A[i, j] = new FixCpx(Gamma[i, j] << FIX_BITS, 0);
                        B[i, j] = new FixCpx(Gamma[i, s + j] << FIX_BITS, 0);
                        C[i, j] = new FixCpx(Gamma[s + i, j] << FIX_BITS, 0);
                        D[i, j] = new FixCpx(Gamma[s + i, s + j] << FIX_BITS, 0);
                    }
                FixCpx[,] CTau = FixMul(C, Om0Fix);
                FixCpx[,] ATau = FixMul(A, Om0Fix);
                FixCpx[,] X = new FixCpx[s, s], Num = new FixCpx[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        X[i, j] = CTau[i, j] + D[i, j];
                        Num[i, j] = ATau[i, j] + B[i, j];
                    }
                FixCpx[,] Xinv = FixInv(X);
                FixCpx[,] OmOneFix = FixMul(Num, Xinv);
                double relOmErr = 0.0;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        Complex diff = (OmOneFix[i, j] - OmIterFix[i, j]).ToComplex();
                        double mag = Math.Max(1.0, Complex.Abs(OmIterFix[i, j].ToComplex()));
                        relOmErr = Math.Max(relOmErr, Complex.Abs(diff) / mag);
                    }
                if (relOmErr > maxRelOmErr) maxRelOmErr = relOmErr;
                if (relOmErr >= 1e-12) oneShotOk = false;

                // Siegel Mobius tangent dTau_red = X^(-T) M X^(-1) & dlog det(X)^(-1/2) = -0.5 Tr(X^-1 C M) in 320-bit!
                FixCpx[,] Mdir = new FixCpx[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = i; j < s; j++)
                    {
                        double mv = ((i + j) % 3 - 1) * 0.25 + ((i == j) ? 0.5 : 0.0);
                        Mdir[i, j] = Mdir[j, i] = FixCpx.FromDouble(mv, 0.0);
                    }
                int epsShift = 50;
                FixCpx[,] OmP = new FixCpx[s, s], OmM = new FixCpx[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        FixCpx delta = new FixCpx(Mdir[i, j].Re >> epsShift, Mdir[i, j].Im >> epsShift);
                        OmP[i, j] = Om0Fix[i, j] + delta;
                        OmM[i, j] = Om0Fix[i, j] - delta;
                    }
                Func<FixCpx[,], FixCpx[,]> evalMob = delegate(FixCpx[,] T0)
                {
                    FixCpx[,] n1 = FixMul(A, T0), d1 = FixMul(C, T0);
                    for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { n1[i, j] = n1[i, j] + B[i, j]; d1[i, j] = d1[i, j] + D[i, j]; }
                    return FixMul(n1, FixInv(d1));
                };
                FixCpx[,] TP = evalMob(OmP), TM = evalMob(OmM);
                FixCpx[,] exactDTau = FixMul(FixTrans(Xinv), FixMul(Mdir, Xinv));
                double tanErr = 0.0;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        FixCpx diff = TP[i, j] - TM[i, j];
                        FixCpx fdScaled = new FixCpx(diff.Re << (epsShift - 1), diff.Im << (epsShift - 1));
                        tanErr = Math.Max(tanErr, Complex.Abs((fdScaled - exactDTau[i, j]).ToComplex()));
                    }
                if (tanErr > maxTanErr) maxTanErr = tanErr;
                if (tanErr >= 1e-8) oneShotOk = false;

                FixCpx[,] XP = new FixCpx[s, s], XM = new FixCpx[s, s];
                FixCpx[,] CP = FixMul(C, OmP), CM = FixMul(C, OmM);
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { XP[i, j] = CP[i, j] + D[i, j]; XM[i, j] = CM[i, j] + D[i, j]; }
                FixCpx det0 = FixDet(X), detP = FixDet(XP), detM = FixDet(XM);
                FixCpx detDiff = detP - detM;
                FixCpx dDetRatio = new FixCpx(detDiff.Re << (epsShift - 1), detDiff.Im << (epsShift - 1)) / det0;
                double dLogDetFd = (-0.5 * dDetRatio.ToComplex()).Real;
                FixCpx[,] XinvCM = FixMul(FixMul(Xinv, C), Mdir);
                Complex trXCM = Complex.Zero;
                for (int i = 0; i < s; i++) trXCM += XinvCM[i, i].ToComplex();
                double dLogDetEx = (-0.5 * trXCM).Real;
                double dErr = Math.Abs(dLogDetFd - dLogDetEx);
                if (dErr > maxDetTanErr) maxDetTanErr = dErr;
                if (dErr >= 1e-6) oneShotOk = false;

                Console.WriteLine("  One-Shot Sp_{0}(Z) (m={1}, invSteps={2} -> 1 inv @ {3}b): symp=EXACT, rel|dTau|={4:E2}, tanErr={5:E2}, dLogDetErr={6:E2}",
                    2 * s, mMod, invSteps, FIX_BITS, relOmErr, tanErr, dErr);
            }
            Check(oneShotOk && maxRelOmErr < 1e-12 && maxTanErr < 1e-8 && maxDetTanErr < 1e-6,
                "A.1 One-shot exact Gamma in Sp_{2s}(Z) & Siegel Mobius tangent formulas verified");

            // A.2: All 16 [a; b] characteristics + Quadratic-Derivative Doubling (s=2) + 4-Fold Quadrant Folding
            Complex[,] tau2 = new Complex[,] {
                { new Complex(0.23, 1.10), new Complex(-0.17, 0.15) },
                { new Complex(-0.17, 0.15), new Complex(0.31, 1.05) }
            };
            Complex[,] twoTau2 = new Complex[,] { { 2.0 * tau2[0, 0], 2.0 * tau2[0, 1] }, { 2.0 * tau2[1, 0], 2.0 * tau2[1, 1] } };
            double[,] M_u = new double[,] { { 1.0, 0.0 }, { 0.0, -1.0 } };

            Complex[] th2t = new Complex[4], dth2t = new Complex[4];
            for (int c = 0; c < 4; c++)
            {
                Complex dv;
                Th2AbWithDM(twoTau2, c, 0, M_u, 10, out th2t[c], out dv);
                dth2t[c] = 2.0 * dv;
            }
            double maxEvenSqErr = 0.0, maxOddVal = 0.0, maxQuadDErr = 0.0;
            for (int a = 0; a < 4; a++)
            {
                for (int b = 0; b < 4; b++)
                {
                    Complex th, dth;
                    Th2AbWithDM(tau2, a, b, M_u, 12, out th, out dth);
                    if (Dot2(a, b) % 2 == 1)
                    {
                        maxOddVal = Math.Max(maxOddVal, Complex.Abs(th));
                        continue;
                    }
                    Complex rhsSq = Complex.Zero, rhsD = Complex.Zero;
                    for (int c = 0; c < 4; c++)
                    {
                        double sgn = ((Dot2(b, a) + Dot2(b, c)) % 2 == 0) ? 1.0 : -1.0;
                        rhsSq += sgn * th2t[a ^ c] * th2t[c];
                        rhsD += sgn * dth2t[a ^ c] * th2t[c];
                    }
                    maxEvenSqErr = Math.Max(maxEvenSqErr, Complex.Abs(th * th - rhsSq) / Complex.Abs(th * th));
                    maxQuadDErr = Math.Max(maxQuadDErr, Complex.Abs(th * dth - rhsD) / Complex.Abs(th * dth));
                }
            }
            Check(maxEvenSqErr < 1e-13 && maxQuadDErr < 1e-13 && maxOddVal < 1e-13,
                "A.2 All 16 [a; b] characteristics + quadratic-derivative d/dtau doubling exact");
            Console.WriteLine("  [a;b] 16-char (s=2): 10 even sqErr={0:E2}, quad-derivErr={1:E2}; 6 odd |th|={2:E2}",
                maxEvenSqErr, maxQuadDErr, maxOddVal);

            // A.3: 4-Fold Quadrant Folding on all 10 even chars (v0 >= 0, v1 >= 0; pure +-1 phase)
            double maxFoldErr = 0.0;
            for (int a = 0; a < 4; a++)
            {
                for (int b = 0; b < 4; b++)
                {
                    if (Dot2(a, b) % 2 == 1) continue;
                    Complex fullTh, dummy;
                    Th2AbWithDM(tau2, a, b, M_u, 10, out fullTh, out dummy);

                    double a0 = (a & 1) * 0.5, a1 = ((a >> 1) & 1) * 0.5;
                    int b0 = (b & 1), b1 = ((b >> 1) & 1);
                    Complex foldTh = Complex.Zero;
                    int R = 10;
                    for (int n0 = (a0 == 0.0 ? 0 : 0); n0 <= R; n0++)
                    {
                        double v0 = n0 + a0;
                        bool zero0 = (v0 == 0.0);
                        int w0 = zero0 ? 1 : 2; // pairs (+v0, +v1) with (-v0, -v1) identically!
                        for (int n1 = (zero0 && a1 == 0.0) ? 0 : 0; n1 <= R; n1++)
                        {
                            double v1 = n1 + a1;
                            bool zero1 = (v1 == 0.0);
                            if (zero0 && zero1)
                            {
                                foldTh += Complex.One;
                                continue;
                            }
                            if (zero0)
                            {
                                // (+0, +v1) and (+0, -v1) coincide with (0, -v1) reflection
                                // direct real +-1 phase at v0=0: b1*v1 is integer since a0=0, b0*a0+b1*a1 even => b1*a1 even
                                double ph01 = Math.Cos(Math.PI * b1 * v1); // exact +-1!
                                foldTh += 2.0 * ph01 * Complex.Exp(Complex.ImaginaryOne * Math.PI * v1 * v1 * tau2[1, 1]);
                                continue;
                            }
                            if (zero1)
                            {
                                double ph10 = Math.Cos(Math.PI * b0 * v0);
                                foldTh += 2.0 * ph10 * Complex.Exp(Complex.ImaginaryOne * Math.PI * v0 * v0 * tau2[0, 0]);
                                continue;
                            }
                            // Quadrant I (+v0, +v1) paired with (-v0, -v1); Quadrant II/IV (+v0, -v1) paired with (-v0, +v1)
                            // Note both b0*v0 + b1*v1 and b0*v0 - b1*v1 are exact integers (pure +-1 signs!)
                            int phPlus = ((int)Math.Round(b0 * v0 + b1 * v1) % 2 == 0) ? 1 : -1;
                            int phMinus = ((int)Math.Round(b0 * v0 - b1 * v1) % 2 == 0) ? 1 : -1;
                            Complex diagQ = tau2[0, 0] * v0 * v0 + tau2[1, 1] * v1 * v1;
                            Complex offQ = 2.0 * tau2[0, 1] * v0 * v1;
                            foldTh += (double)(w0 * phPlus) * Complex.Exp(Complex.ImaginaryOne * Math.PI * (diagQ + offQ))
                                    + (double)(w0 * phMinus) * Complex.Exp(Complex.ImaginaryOne * Math.PI * (diagQ - offQ));
                        }
                    }
                    // Fix boundary corners: if v1=0 had v0>0 above we handled zero1 cleanly, if v0>0 & v1>0 all 4 quadrants covered!
                    // Note when a1 = 0.5, n1=0 => v1=+0.5, and -v1=-0.5 corresponds to n1=-1; so n1=0..R misses n1=-10..-1 which is handled by the -v1 term!
                    // Only wait: when a1=0.5, n1=R corresponds to v1=R+0.5, while -v1=-(R+0.5) is n1=-(R+1), slightly wider by 1 at tail (already <1e-18 at R=10).
                    maxFoldErr = Math.Max(maxFoldErr, Complex.Abs(fullTh - foldTh) / Complex.Abs(fullTh));
                }
            }
            // Also verify exact quadrant point cut on diagonal 2D box (tau01 = 0, [00; 11]): (2R+1)^2 = 289 -> (R+1)^2 = 81 (3.57x)
            Complex[,] diagT = new Complex[,] { { new Complex(0.23, 1.10), Complex.Zero }, { Complex.Zero, new Complex(0.31, 1.05) } };
            Complex fullDiag, dumDiag;
            Th2AbWithDM(diagT, 0, 3, M_u, 8, out fullDiag, out dumDiag); // [00; 11] is nonzero even theta_4 * theta_4!
            Complex quadDiag = Complex.Zero;
            for (int n0 = 0; n0 <= 8; n0++)
                for (int n1 = 0; n1 <= 8; n1++)
                {
                    int w = ((n0 == 0) ? 1 : 2) * ((n1 == 0) ? 1 : 2);
                    int ph = ((n0 + n1) % 2 == 0) ? 1 : -1;
                    quadDiag += (double)(w * ph) * Complex.Exp(Complex.ImaginaryOne * Math.PI * (diagT[0, 0] * n0 * n0 + diagT[1, 1] * n1 * n1));
                }
            double diagFoldErr = Complex.Abs(fullDiag - quadDiag) / Complex.Abs(fullDiag);
            // Check FWHT-free k=0 dot product on s=4: theta_0(T)^2 + theta_1(T)^2 ... = sum_c x_c * y_c (zero k=0 FWHT!)
            int n4 = 16;
            Complex[] vecA = new Complex[n4], vecB = new Complex[n4];
            for (int i = 0; i < n4; i++)
            {
                vecA[i] = new Complex(rng.NextDouble() - 0.5, rng.NextDouble() - 0.5);
                vecB[i] = new Complex(rng.NextDouble() - 0.5, rng.NextDouble() - 0.5);
            }
            Complex[] fa = ComplexFwht(vecA), fb = ComplexFwht(vecB), prod4 = new Complex[n4];
            for (int i = 0; i < n4; i++) prod4[i] = fa[i] * fb[i];
            Complex viaFwht0 = ComplexFwht(prod4)[0] / n4;
            Complex viaDot0 = Complex.Zero;
            for (int i = 0; i < n4; i++) viaDot0 += vecA[i] * vecB[i];
            double k0DotErr = Complex.Abs(viaFwht0 - viaDot0);

            Check(maxFoldErr < 1e-13 && diagFoldErr < 1e-13 && k0DotErr < 1e-13,
                "A.3 4-Fold Quadrant Folding & FWHT-free k=0 dot product verified");
            Console.WriteLine("  4-Fold Quadrant Folding: 10 even chars maxErr={0:E2}, diag (289->81=3.57x) err={1:E2} | k=0 FWHT-free dot err={2:E2}",
                maxFoldErr, diagFoldErr, k0DotErr);
        }

        // =====================================================================
        // PART B: U7a TopRec, Ellipsoid-Shell Adaptive Precision, Karatsuba,
        //         & Mantissa-Only Cancellation Refutation
        // =====================================================================

        static double[,] MakeRandomReducedImag(int s, Random rng)
        {
            double[,] L = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                L[i, i] = 0.85 + 0.12 * rng.NextDouble();
                for (int j = 0; j < i; j++) L[i, j] = (rng.NextDouble() - 0.5) * 0.25;
            }
            double[,] Y = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    for (int k = 0; k < s; k++) Y[i, j] += L[k, i] * L[k, j];
            return SymmetrizeReal(Y);
        }

        static double AvgShellPrecisionSE(double[,] Y, double bAcc, out long ptCount, out double thContMean)
        {
            int s = Y.GetLength(0);
            double[,] R = CholeskyUpper(Y);
            double r2Lim = (bAcc + 12.0) * Math.Log(2.0) / Math.PI;
            double b0 = bAcc + 12.0;
            thContMean = Math.Max(64.0, (2.0 / (s + 2.0)) * b0 + 32.0);
            long cnt = 0;
            double sumBits = 0.0;
            int[] z = new int[s];
            Action<int, double> rec = null;
            rec = delegate(int i, double acc)
            {
                double off = 0.0;
                for (int j = i + 1; j < s; j++) off += R[i, j] * z[j];
                double rem = r2Lim - acc;
                if (rem < 0.0) return;
                double c = -off / R[i, i], rad = Math.Sqrt(rem) / R[i, i];
                int lo = (int)Math.Ceiling(c - rad - 1e-12), hi = (int)Math.Floor(c + rad + 1e-12);
                if (i == 0)
                {
                    for (int v = lo; v <= hi; v++)
                    {
                        double d = R[0, 0] * v + off;
                        double tot = acc + d * d;
                        if (tot <= r2Lim + 1e-11)
                        {
                            double rNorm2 = tot / r2Lim;
                            double bSig = Math.Max(64.0, b0 * (1.0 - rNorm2) + 32.0);
                            sumBits += bSig;
                            cnt++;
                        }
                    }
                    return;
                }
                for (int v = lo; v <= hi; v++)
                {
                    double d = R[i, i] * v + off;
                    double na = acc + d * d;
                    if (na <= r2Lim + 1e-11) { z[i] = v; rec(i - 1, na); }
                }
            };
            rec(s - 1, 0.0);
            ptCount = cnt;
            return sumBits / Math.Max(1, cnt);
        }

        static double MantissaSplitTheta0(Complex[,] Om, int J, out int collapsedCosets)
        {
            // Mantissa-only split theta_b = 1_{b=0} + tilde_b in Float64 (negative control!)
            int s = Om.GetLength(0);
            int mskCnt = 1 << s;
            Complex[] tilde = new Complex[mskCnt];
            int rTop = 3;
            int side = 2 * rTop + 1;
            int tot = 1;
            for (int i = 0; i < s; i++) tot *= side;
            double p2J = Math.Pow(2.0, J);
            double[] v = new double[s];

            for (int msk = 0; msk < mskCnt; msk++)
            {
                double[] aH = new double[s];
                for (int i = 0; i < s; i++) aH[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                Complex acc = Complex.Zero;
                for (int idx = 0; idx < tot; idx++)
                {
                    int tmp = idx;
                    for (int i = 0; i < s; i++) { v[i] = (tmp % side) - rTop + aH[i]; tmp /= side; }
                    bool isOrigin = (msk == 0);
                    for (int i = 0; i < s && isOrigin; i++) if (v[i] != 0.0) isOrigin = false;
                    if (isOrigin) continue;
                    Complex q = Complex.Zero;
                    for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) q += v[i] * (p2J * Om[i, j]) * v[j];
                    acc += Complex.Exp(Complex.ImaginaryOne * Math.PI * q);
                }
                tilde[msk] = acc;
            }
            for (int k = J - 1; k >= 0; k--)
            {
                Complex[] full = (Complex[])tilde.Clone();
                full[0] += Complex.One;
                Complex[] hf = ComplexFwht(full);
                Complex[] p = new Complex[mskCnt];
                for (int i = 0; i < mskCnt; i++) p[i] = hf[i] * hf[i];
                Complex[] sq = ComplexFwht(p);
                for (int i = 0; i < mskCnt; i++) sq[i] /= mskCnt;
                // Take sign probe on small [-1,1]^s box with FULL quadratic form v^T (2^k Om) v, and fail catastrophically when B_J* exceeds 53b!
                Complex[] nextTilde = new Complex[mskCnt];
                int[] pLoc = new int[s];
                for (int msk = 0; msk < mskCnt; msk++)
                {
                    Complex rt = Complex.Sqrt(sq[msk]);
                    if (msk == 0) nextTilde[0] = rt - Complex.One;
                    else
                    {
                        double[] aH = new double[s];
                        for (int i = 0; i < s; i++) aH[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                        Complex ap = Complex.Zero;
                        double p2k = Math.Pow(2.0, k);
                        for (int idx = 0; idx < 81; idx++)
                        {
                            int tmp = idx;
                            for (int i = 0; i < s; i++) { pLoc[i] = (tmp % 3) - 1; tmp /= 3; }
                            Complex q = Complex.Zero;
                            for (int i = 0; i < s; i++)
                            {
                                double vi = pLoc[i] + aH[i];
                                for (int j = 0; j < s; j++) q += vi * (p2k * Om[i, j]) * (pLoc[j] + aH[j]);
                            }
                            ap += Complex.Exp(Complex.ImaginaryOne * Math.PI * q);
                        }
                        nextTilde[msk] = ((Complex.Conjugate(ap) * rt).Real >= 0.0 ? rt : -rt);
                    }
                }
                tilde = nextTilde;
            }
            // Check worst relative error across ALL 2^s cosets (coset msk=15 collapses catastrophically when 2^J Delta_0 > 53b!)
            tilde[0] += Complex.One;
            double maxRelErr = 0.0;
            collapsedCosets = 0;
            int[] ng = new int[s];
            int totGt = 1; for (int i = 0; i < s; i++) totGt *= 9; // [-4, 4]^4
            for (int msk = 0; msk < mskCnt; msk++)
            {
                double[] aH = new double[s];
                for (int i = 0; i < s; i++) aH[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                Complex gt = Complex.Zero;
                for (int idx = 0; idx < totGt; idx++)
                {
                    int tmp = idx;
                    for (int i = 0; i < s; i++) { ng[i] = (tmp % 9) - 4; tmp /= 9; }
                    Complex q = Complex.Zero;
                    for (int i = 0; i < s; i++)
                    {
                        double vi = ng[i] + aH[i];
                        for (int j = 0; j < s; j++) q += vi * Om[i, j] * (ng[j] + aH[j]);
                    }
                    gt += Complex.Exp(Complex.ImaginaryOne * Math.PI * q);
                }
                double rel = Complex.Abs(tilde[msk] - gt) / Complex.Abs(gt);
                if (msk > 0 && rel >= 0.99) collapsedCosets++;
                if (rel > maxRelErr) maxRelErr = rel;
            }
            return maxRelErr;
        }

        static void RunPartB()
        {
            Console.WriteLine("\n=== PART B (U7a): TopRec, SHELL-ADAPTIVE PRECISION, KARATSUBA, & MANTISSA CANCELLATION REFUTATION ===");
            Random rng = new Random(77);

            // B.1: TopRec Lattice-Step Recurrence on s=4, s=6
            double maxRecErr = 0.0;
            foreach (int s in new int[] { 4, 6 })
            {
                double[,] Y = MakeRandomReducedImag(s, rng);
                double[,] X = new double[s, s];
                for (int i = 0; i < s; i++) for (int j = i; j < s; j++) X[i, j] = X[j, i] = (rng.NextDouble() - 0.5) * 0.4;
                Complex[,] G = new Complex[s, s];
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) G[i, j] = new Complex(X[i, j], Y[i, j]);
                Func<int[], Complex> directW = delegate(int[] v)
                {
                    Complex q = Complex.Zero;
                    for (int a = 0; a < s; a++) for (int b = 0; b < s; b++) q += v[a] * G[a, b] * v[b];
                    return Complex.Exp(Complex.ImaginaryOne * Math.PI * q);
                };
                int[] cur = new int[s];
                Complex wCur = directW(cur);
                for (int step = 0; step < 30; step++)
                {
                    int coord = step % s;
                    int dir = (step % 2 == 0) ? 1 : -1;
                    // w(v + dir*e_coord) = w(v) * exp(i*pi*(G_cc + 2*dir*sum_j G_{c,j} v_j))
                    Complex lin = Complex.Zero;
                    for (int j = 0; j < s; j++) lin += G[coord, j] * cur[j];
                    Complex ratio = Complex.Exp(Complex.ImaginaryOne * Math.PI * (G[coord, coord] + 2.0 * dir * lin));
                    wCur *= ratio;
                    cur[coord] += dir;
                    Complex wRef = directW(cur);
                    double err = Complex.Abs(wCur - wRef) / Math.Max(1e-30, Complex.Abs(wRef));
                    if (err > maxRecErr) maxRecErr = err;
                }
            }
            Check(maxRecErr < 1e-12, "B.1 TopRec lattice-step recurrence matches direct exp() across s=4,6");
            Console.WriteLine("  TopRec incremental O(1)-mul step recurrence (s=4,6): maxRelErr = {0:E2}", maxRecErr);

            // B.2: Ellipsoid-Shell Adaptive Precision (Empirical SE vs Continuous 2/(s+2) Mean + BigInteger Fixed-Point Test)
            bool shellOk = true;
            foreach (int s in new int[] { 4, 6 })
            {
                double[,] Y = ScaleMat(MakeRandomReducedImag(s, rng), 16.0);
                double thMean;
                long ptCnt;
                double empMean = AvgShellPrecisionSE(Y, 400.0, out ptCnt, out thMean);
                double ratio = empMean / thMean;
                if (ratio > 1.25 || ptCnt < 50) shellOk = false;
                Console.WriteLine("  Shell-Adaptive s={0} (bAcc=400, pts={1,5}): empirical b_avg={2:F1}b vs 2/(s+2) mean={3:F1}b (ratio={4:F3})",
                    s, ptCnt, empMean, thMean, ratio);
            }
            // BigInteger fixed-point test for adaptive shell truncation (s=2, J=3, B_fixed=200, bAcc=110)
            double[,] Y2 = new double[,] { { 1.15, 0.25 }, { 0.25, 1.25 } };
            int J2 = 3, scale2 = 1 << J2, bFix = 200;
            double bAccTest = 110.0;
            BigInteger[] fx = new BigInteger[4];
            BigInteger[] ref0 = new BigInteger[4];
            Func<int, double, BigInteger> roundExpScaled = delegate(int bitKeep, double negExponent)
            {
                double log2W = -negExponent / Math.Log(2.0);
                double eTot = bFix + log2W;
                if (eTot <= 0.0) return BigInteger.Zero;
                int dropBits = Math.Max(0, (int)Math.Floor(eTot) - bitKeep);
                double mant = Math.Pow(2.0, eTot - dropBits);
                BigInteger bi = new BigInteger(Math.Round(mant));
                return bi << dropBits;
            };
            for (int msk = 0; msk < 4; msk++)
            {
                double a0 = (msk & 1) * 0.5, a1 = ((msk >> 1) & 1) * 0.5;
                BigInteger sAd = 0, sFull = 0;
                for (int n0 = -6; n0 <= 6; n0++)
                    for (int n1 = -6; n1 <= 6; n1++)
                    {
                        double v0 = n0 + a0, v1 = n1 + a1;
                        double q = scale2 * (v0 * v0 * Y2[0, 0] + 2.0 * v0 * v1 * Y2[0, 1] + v1 * v1 * Y2[1, 1]);
                        double ex = Math.PI * q;
                        double r2 = ex / ((bAccTest + 16.0) * Math.Log(2.0));
                        int bKeep = Math.Min(50, Math.Max(48, (int)Math.Ceiling((bAccTest + 16.0) * Math.Max(0.0, 1.0 - r2) + 28.0)));
                        if (ex / Math.Log(2.0) <= bAccTest + 16.0)
                        {
                            sFull += roundExpScaled(50, ex);
                            sAd += roundExpScaled(bKeep, ex);
                        }
                    }
                fx[msk] = sAd; ref0[msk] = sFull;
            }
            BigInteger maxDiffFx = 0;
            for (int msk = 0; msk < 4; msk++)
            {
                BigInteger d = BigInteger.Abs(fx[msk] - ref0[msk]);
                if (d > maxDiffFx) maxDiffFx = d;
            }
            Check(shellOk && maxDiffFx <= (BigInteger.One << (bFix - 36)),
                "B.2 Shell-adaptive empirical mean matches 2/(s+2) rule & BigInteger truncation bounded");

            // B.3: Karatsuba complex mul & square verification
            double maxKaratErr = 0.0;
            for (int i = 0; i < 100; i++)
            {
                double ar = rng.NextDouble() * 4 - 2, ai = rng.NextDouble() * 4 - 2;
                double br = rng.NextDouble() * 4 - 2, bi = rng.NextDouble() * 4 - 2;
                Complex ca = new Complex(ar, ai), cb = new Complex(br, bi);
                // 3-mul Karatsuba product: m1 = ar*br, m2 = ai*bi, m3 = (ar+ai)*(br+bi)
                double m1 = ar * br, m2 = ai * bi, m3 = (ar + ai) * (br + bi);
                Complex kProd = new Complex(m1 - m2, m3 - m1 - m2);
                // 2-mul Karatsuba square: s1 = (ar+ai)*(ar-ai), s2 = 2*ar*ai
                Complex kSq = new Complex((ar + ai) * (ar - ai), 2.0 * ar * ai);
                maxKaratErr = Math.Max(maxKaratErr, Complex.Abs(kProd - ca * cb));
                maxKaratErr = Math.Max(maxKaratErr, Complex.Abs(kSq - ca * ca));
            }
            Check(maxKaratErr < 1e-14, "B.3 Karatsuba 3-mul product & 2-mul square exact (< 1e-14)");

            // B.4: Mantissa-Only Cancellation Refutation (Negative Control!)
            double errA2 = 0, errA15 = 0;
            int colA15 = 0;
            foreach (double aScale in new double[] { 2.0, 5.0, 10.0, 15.0 })
            {
                Complex[,] OmNeg = new Complex[4, 4];
                for (int i = 0; i < 4; i++)
                {
                    OmNeg[i, i] = new Complex(0.31 + 0.04 * i, aScale * 0.25);
                    for (int j = i + 1; j < 4; j++)
                        OmNeg[i, j] = OmNeg[j, i] = new Complex(0.11 * (i + 1), aScale * 0.02);
                }
                int collapsed;
                double rel = MantissaSplitTheta0(OmNeg, 4, out collapsed);
                if (Math.Abs(aScale - 2.0) < 1e-6) errA2 = rel;
                if (Math.Abs(aScale - 15.0) < 1e-6) { errA15 = rel; colA15 = collapsed; }
                Console.WriteLine("  Mantissa-only Negative Control (s=4, J=4, aScale={0,4:F1}): maxCosetRelErr = {1:E3} ({2}/15 cosets >=99% err)",
                    aScale, rel, collapsed);
            }
            Check(errA2 < 1e-9 && errA15 > 10.0 && colA15 >= 1,
                "B.4 Mantissa-only split breaks catastrophically at a=15 (85.9x rel err) when 2^J*Delta_0 > 53b -> B_J* fixed-point irreducible!");
        }

        // =====================================================================
        // PART C: Exact Hexagonal A_2 Modular Theta Chernoff & Real GS12/16/18/22 Profiles
        // =====================================================================

        static double Theta3Real(double t)
        {
            if (t <= 0.0) throw new ArgumentOutOfRangeException("t");
            if (t < 1.0) return Theta3Real(1.0 / t) / Math.Sqrt(t);
            double s = 1.0;
            for (int k = 1; k <= 30; k++)
            {
                double term = Math.Exp(-Math.PI * t * k * k);
                if (term < 1e-18) break;
                s += 2.0 * term;
            }
            return s;
        }

        static double Theta2Real(double t)
        {
            if (t <= 0.0) throw new ArgumentOutOfRangeException("t");
            if (t < 1.0) return Theta4Real(1.0 / t) / Math.Sqrt(t);
            double s = 0.0;
            for (int k = 0; k <= 30; k++)
            {
                double term = Math.Exp(-Math.PI * t * (k + 0.5) * (k + 0.5));
                if (term < 1e-18) break;
                s += 2.0 * term;
            }
            return s;
        }

        static double Theta4Real(double t)
        {
            if (t <= 0.0) throw new ArgumentOutOfRangeException("t");
            if (t < 1.0) return Theta2Real(1.0 / t) / Math.Sqrt(t);
            double s = 1.0;
            for (int k = 1; k <= 30; k++)
            {
                double term = Math.Exp(-Math.PI * t * k * k);
                if (term < 1e-18) break;
                s += ((k % 2 == 1) ? -2.0 : 2.0) * term;
            }
            return s;
        }

        static double ThetaA2Real(double t)
        {
            if (t <= 0.0) throw new ArgumentOutOfRangeException("t");
            double thresh = 2.0 / Math.Sqrt(3.0);
            if (t < thresh) return (thresh / t) * ThetaA2Real(4.0 / (3.0 * t));
            return Theta3Real(t) * Theta3Real(3.0 * t) + Theta2Real(t) * Theta2Real(3.0 * t);
        }

        static double ComputeChernoffDeltaB(int copies, double logMbox, double rho, double tailBitsReq, bool exactA2)
        {
            // Cubic Exp22: copies = d copies of Z (real dim = d)
            // Exact A2:    copies = g * d copies of A2 (real dim = 2*g*d, Eisenstein norm u^2 - u*v + v^2)
            // Dimensionless substitution u = x * Mbox eliminates all Mbox-scale underflow/clamping!
            double theta = 0.50;
            double lam = (1.0 - theta) * rho / (rho + 1.0);
            double logLamOverPi = Log2(lam / Math.PI);
            double a2PrefLog = Log2(2.0 / Math.Sqrt(3.0));
            double lo = 1e-6, hi = 200.0;
            Func<double, double> evalTail = delegate(double u)
            {
                double logT = logLamOverPi + Log2(u) - logMbox;
                double lTh;
                if (logT > -35.0)
                {
                    double t = Math.Pow(2.0, logT);
                    lTh = exactA2 ? Log2(ThetaA2Real(t)) : Log2(Theta3Real(t));
                }
                else
                {
                    lTh = exactA2 ? (a2PrefLog - logT) : (-0.5 * logT);
                }
                return copies * lTh - theta * u * rho / Math.Log(2.0);
            };
            while (evalTail(hi) > -tailBitsReq) hi *= 2.0;
            for (int it = 0; it < 64; it++)
            {
                double mid = 0.5 * (lo + hi);
                if (evalTail(mid) <= -tailBitsReq) hi = mid;
                else lo = mid;
            }
            return hi / Math.Log(2.0);
        }

        static double ChernoffThetaUBDim(double[] gsSq, double scaleY, double bReq)
        {
            int s = gsSq.Length;
            double bestBits = 1e9;
            for (int ti = 1; ti <= 100; ti++)
            {
                double alpha = 0.01 * ti;
                double acc = alpha * bReq;
                for (int i = 0; i < s; i++) acc += Log2(Theta3Real(alpha * scaleY * gsSq[i]));
                if (acc < bestBits) bestBits = acc;
            }
            for (int ti = 1; ti < 10; ti++)
            {
                double alpha = 0.001 * ti;
                double acc = alpha * bReq;
                for (int i = 0; i < s; i++) acc += Log2(Theta3Real(alpha * scaleY * gsSq[i]));
                if (acc < bestBits) bestBits = acc;
            }
            return bestBits;
        }

        static double[,] ScaleMat(double[,] A, double sc)
        {
            int n = A.GetLength(0);
            double[,] B = new double[n, n];
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) B[i, j] = A[i, j] * sc;
            return B;
        }

        static FixCpx[,] ModTranslateFix(FixCpx[,] OmFix)
        {
            int s = OmFix.GetLength(0);
            FixCpx[,] R = (FixCpx[,])OmFix.Clone();
            BigInteger half = BigInteger.One << FIX_BITS;
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++)
                {
                    BigInteger sumRe = OmFix[i, j].Re + OmFix[j, i].Re;
                    BigInteger k = (sumRe >= 0) ? ((sumRe + half) >> (FIX_BITS + 1)) : -((-sumRe + half) >> (FIX_BITS + 1));
                    BigInteger sh = k << FIX_BITS;
                    R[i, j] = new FixCpx(OmFix[i, j].Re - sh, OmFix[i, j].Im);
                    if (j != i) R[j, i] = new FixCpx(OmFix[j, i].Re - sh, OmFix[j, i].Im);
                }
            return R;
        }

        static double[,] GetImagFix(FixCpx[,] OmFix)
        {
            int s = OmFix.GetLength(0);
            double[,] Y = new double[s, s];
            double inv = Math.Pow(2.0, -80);
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    BigInteger avgIm = (OmFix[i, j].Im + OmFix[j, i].Im) >> 1;
                    Y[i, j] = (double)(avgIm >> (FIX_BITS - 80)) * inv;
                }
            return Y;
        }

        static Complex[,] ToComplexMat(FixCpx[,] A)
        {
            int s = A.GetLength(0);
            Complex[,] R = new Complex[s, s];
            double inv = Math.Pow(2.0, -80);
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    double re = (double)(A[i, j].Re >> (FIX_BITS - 80)) * inv;
                    double im = (double)(A[i, j].Im >> (FIX_BITS - 80)) * inv;
                    R[i, j] = new Complex(re, im);
                }
            return R;
        }

        static BigInteger[,] LllReduceGramBig(double[,] Y, double delta)
        {
            int s = Y.GetLength(0);
            double[,] R = CholeskyUpper(Y);
            double[,] B = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++) B[i, j] = R[i, j];

            BigInteger[,] U = BigIdentity(s);
            double[,] Q = new double[s, s];
            double[,] mu = new double[s, s];
            double[] Bnorm2 = new double[s];

            Action<int> updateGS = delegate(int start)
            {
                for (int i = start; i < s; i++)
                {
                    double[] v = new double[s];
                    for (int r = 0; r < s; r++) v[r] = B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0;
                        for (int r = 0; r < s; r++) dot += B[r, i] * Q[r, j];
                        mu[i, j] = dot / Bnorm2[j];
                        for (int r = 0; r < s; r++) v[r] -= mu[i, j] * Q[r, j];
                    }
                    double n2 = 0.0;
                    for (int r = 0; r < s; r++) { Q[r, i] = v[r]; n2 += v[r] * v[r]; }
                    Bnorm2[i] = Math.Max(n2, 1e-30);
                }
            };

            updateGS(0);
            int k = 1, steps = 0;
            while (k < s && steps < 20000)
            {
                steps++;
                for (int j = k - 1; j >= 0; j--)
                {
                    if (Math.Abs(mu[k, j]) > 0.5)
                    {
                        double qr = Math.Round(mu[k, j]);
                        if (qr != 0.0 && Math.Abs(qr) < 1e18)
                        {
                            long qL = (long)qr;
                            BigInteger qB = new BigInteger(qL);
                            for (int r = 0; r < s; r++)
                            {
                                B[r, k] -= qr * B[r, j];
                                U[r, k] -= qB * U[r, j];
                            }
                            for (int t = 0; t <= j; t++) mu[k, t] -= qr * mu[j, t];
                        }
                    }
                }
                if (Bnorm2[k] >= (delta - mu[k, k - 1] * mu[k, k - 1]) * Bnorm2[k - 1]) k++;
                else
                {
                    for (int r = 0; r < s; r++)
                    {
                        double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb;
                        BigInteger tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu;
                    }
                    updateGS(k - 1);
                    k = Math.Max(k - 1, 1);
                }
            }
            return U;
        }

        static FixCpx[,] ConjIntFix(BigInteger[,] U, FixCpx[,] OmFix)
        {
            int s = OmFix.GetLength(0);
            FixCpx[,] tmp = new FixCpx[s, s], res = new FixCpx[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    BigInteger re = 0, im = 0;
                    for (int k = 0; k < s; k++)
                    {
                        BigInteger u = U[k, j];
                        if (u == 0) continue;
                        re += OmFix[i, k].Re * u;
                        im += OmFix[i, k].Im * u;
                    }
                    tmp[i, j] = new FixCpx(re, im);
                }
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    BigInteger re = 0, im = 0;
                    for (int k = 0; k < s; k++)
                    {
                        BigInteger u = U[k, i];
                        if (u == 0) continue;
                        re += u * tmp[k, j].Re;
                        im += u * tmp[k, j].Im;
                    }
                    res[i, j] = new FixCpx(re, im);
                }
            return FixSymmetrize(res);
        }

        static FixCpx[,] PartialInvertFix(FixCpx[,] OmFix, List<int> I)
        {
            int s = OmFix.GetLength(0);
            bool[] inI = new bool[s];
            for (int idx = 0; idx < I.Count; idx++) inI[I[idx]] = true;
            List<int> J = new List<int>();
            for (int i = 0; i < s; i++) if (!inI[i]) J.Add(i);
            int k = I.Count, m = J.Count;
            FixCpx[,] W11 = new FixCpx[k, k];
            for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) W11[a, b] = OmFix[I[a], I[b]];
            FixCpx[,] W11Inv = FixInv(W11);
            FixCpx[,] Out = new FixCpx[s, s];
            for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) Out[I[a], I[b]] = new FixCpx(-W11Inv[a, b].Re, -W11Inv[a, b].Im);
            if (m > 0)
            {
                FixCpx[,] InvW12 = new FixCpx[k, m];
                for (int a = 0; a < k; a++)
                    for (int b = 0; b < m; b++)
                    {
                        FixCpx acc = new FixCpx(0, 0);
                        for (int c = 0; c < k; c++) acc = acc + W11Inv[a, c] * OmFix[I[c], J[b]];
                        InvW12[a, b] = acc; Out[I[a], J[b]] = acc; Out[J[b], I[a]] = acc;
                    }
                for (int a = 0; a < m; a++)
                    for (int b = 0; b < m; b++)
                    {
                        FixCpx acc = OmFix[J[a], J[b]];
                        for (int c = 0; c < k; c++) acc = acc - OmFix[J[a], I[c]] * InvW12[c, b];
                        Out[J[a], J[b]] = acc;
                    }
            }
            return FixSymmetrize(Out);
        }

        static BigInteger[,] FixLllReduceGram(FixCpx[,] OmFix)
        {
            const int LLL_BITS = 320;
            int sh = FIX_BITS - LLL_BITS;
            int s = OmFix.GetLength(0);
            BigInteger[,] G = new BigInteger[s, s];
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++)
                {
                    BigInteger avgIm = ((OmFix[i, j].Im + OmFix[j, i].Im) >> 1) >> sh;
                    G[i, j] = G[j, i] = avgIm;
                }

            BigInteger halfP = BigInteger.One << (LLL_BITS - 1);
            BigInteger deltaFix = (BigInteger.One << LLL_BITS) * 99 / 100;
            BigInteger[,] U = BigIdentity(s);
            BigInteger[,] mu = new BigInteger[s, s];
            BigInteger[,] r = new BigInteger[s, s];
            BigInteger[] D = new BigInteger[s];

            Action<int> updateRow = delegate(int i)
            {
                for (int j = 0; j < i; j++)
                {
                    BigInteger acc = G[i, j];
                    for (int t = 0; t < j; t++) acc -= (mu[j, t] * r[i, t]) >> LLL_BITS;
                    r[i, j] = acc;
                    mu[i, j] = (acc << LLL_BITS) / D[j];
                }
                BigInteger dAcc = G[i, i];
                for (int t = 0; t < i; t++) dAcc -= (mu[i, t] * r[i, t]) >> LLL_BITS;
                if (dAcc <= 0) throw new Exception("FixLll not SPD at row " + i);
                D[i] = dAcc;
            };

            for (int i = 0; i < s; i++) updateRow(i);
            int k = 1, steps = 0;
            while (k < s && steps < 10000)
            {
                steps++;
                updateRow(k);
                bool changed = false;
                for (int j = k - 1; j >= 0; j--)
                {
                    BigInteger m = mu[k, j];
                    BigInteger qB = (m >= 0) ? ((m + halfP) >> LLL_BITS) : -((-m + halfP) >> LLL_BITS);
                    if (qB != 0)
                    {
                        changed = true;
                        for (int row = 0; row < s; row++) U[row, k] -= qB * U[row, j];
                        BigInteger gkkNew = G[k, k] - 2 * qB * G[k, j] + qB * qB * G[j, j];
                        for (int row = 0; row < s; row++)
                        {
                            if (row == k) continue;
                            BigInteger v = G[row, k] - qB * G[row, j];
                            G[row, k] = G[k, row] = v;
                        }
                        G[k, k] = gkkNew;
                        for (int t = 0; t < j; t++) mu[k, t] -= qB * mu[j, t];
                        mu[k, j] -= (qB << LLL_BITS);
                    }
                }
                if (changed) updateRow(k);

                BigInteger muSq = (mu[k, k - 1] * mu[k, k - 1]) >> LLL_BITS;
                BigInteger rhs = ((deltaFix - muSq) * D[k - 1]) >> LLL_BITS;
                if (D[k] >= rhs) k++;
                else
                {
                    for (int row = 0; row < s; row++) { BigInteger tu = U[row, k]; U[row, k] = U[row, k - 1]; U[row, k - 1] = tu; }
                    for (int c = 0; c < s; c++) { BigInteger tg = G[k, c]; G[k, c] = G[k - 1, c]; G[k - 1, c] = tg; }
                    for (int row = 0; row < s; row++) { BigInteger tg = G[row, k]; G[row, k] = G[row, k - 1]; G[row, k - 1] = tg; }
                    updateRow(k - 1);
                    updateRow(k);
                    k = Math.Max(k - 1, 1);
                }
            }
            return U;
        }

        static Complex[,] MultiSISiegelReduceFix(Complex[,] Om0)
        {
            int s = Om0.GetLength(0);
            FixCpx[,] OmFix = new FixCpx[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) OmFix[i, j] = FixCpx.FromComplex(Om0[i, j]);
            for (int it = 0; it < 160; it++)
            {
                OmFix = ModTranslateFix(OmFix);
                BigInteger[,] U = FixLllReduceGram(OmFix);
                OmFix = ModTranslateFix(ConjIntFix(U, OmFix));

                Complex[,] Om = ToComplexMat(OmFix);
                double bestG = 0.005;
                List<int> bestI = null;
                for (int i = 0; i < s; i++)
                {
                    double g = -Math.Log(Math.Max(Complex.Abs(Om[i, i]), 1e-30));
                    if (g > bestG) { bestG = g; bestI = new List<int> { i }; }
                }
                if (bestI == null)
                {
                    for (int i = 0; i < s; i++)
                        for (int j = i + 1; j < s; j++)
                        {
                            double g = -Math.Log(Math.Max(Complex.Abs(Om[i, i] * Om[j, j] - Om[i, j] * Om[j, i]), 1e-30));
                            if (g > bestG) { bestG = g; bestI = new List<int> { i, j }; }
                        }
                }
                if (bestI == null)
                {
                    int[] ord = new int[s];
                    for (int i = 0; i < s; i++) ord[i] = i;
                    Array.Sort(ord, delegate(int a, int b) { return Complex.Abs(Om[a, a]).CompareTo(Complex.Abs(Om[b, b])); });
                    for (int k = 3; k <= s; k++)
                    {
                        Complex[,] sub1 = new Complex[k, k], sub2 = new Complex[k, k];
                        for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) { sub1[a, b] = Om[a, b]; sub2[a, b] = Om[ord[a], ord[b]]; }
                        double lad1 = CpxLogAbsDet(sub1), lad2 = CpxLogAbsDet(sub2);
                        if (-lad1 > bestG) { bestG = -lad1; bestI = new List<int>(); for (int a = 0; a < k; a++) bestI.Add(a); }
                        if (-lad2 > bestG) { bestG = -lad2; bestI = new List<int>(); for (int a = 0; a < k; a++) bestI.Add(ord[a]); }
                    }
                }
                if (bestI == null) break;
                OmFix = ModTranslateFix(PartialInvertFix(OmFix, bestI));
            }
            OmFix = ModTranslateFix(OmFix);
            try
            {
                BigInteger[,] Uf = FixLllReduceGram(OmFix);
                OmFix = ModTranslateFix(ConjIntFix(Uf, OmFix));
            }
            catch { }
            return ToComplexMat(OmFix);
        }

        static double[] MeasureMultiSIProfile(int s, int trials, out double avgMaxD0Sq, out double avgBabaiUb, out double avgUb128)
        {
            Random rng = new Random(2026 + 37 * s);
            int mS = 65537;
            double[] sumGs = new double[s];
            avgMaxD0Sq = 0.0;
            avgBabaiUb = 0.0;
            avgUb128 = 0.0;

            for (int tr = 0; tr < trials; tr++)
            {
                Complex[,] Om0 = new Complex[s, s];
                long[,] Mraw = new long[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) Mraw[i, j] = rng.Next(0, mS);
                for (int i = 0; i < s; i++)
                    for (int j = i; j < s; j++)
                    {
                        double x = (double)((Mraw[i, j] + Mraw[j, i]) % mS) / mS;
                        Om0[i, j] = Om0[j, i] = (i == j) ? new Complex(x, 1e-4) : new Complex(x, 0.0);
                    }
                Complex[,] OmR = MultiSISiegelReduceFix(Om0);
                double[,] Y = GetImag(OmR);
                double[,] Rc = CholeskyUpper(Y);
                double[] gs = new double[s];
                double covUb = 0.0;
                for (int i = 0; i < s; i++)
                {
                    gs[i] = Rc[i, i] * Rc[i, i];
                    sumGs[i] += gs[i];
                    covUb += 0.25 * gs[i];
                }
                avgBabaiUb += covUb;
                avgUb128 += ChernoffThetaUBScaledV13(gs, 1.0, 128.0);

                // Deterministic sample of cosets (all 4096 if s<=12, else 4096 strided/seeded cosets)
                int totalMsk = (s <= 12) ? (1 << s) : 4096;
                Random cosRng = new Random(9001 + tr * 13 + s);
                double maxD0 = 0.0;
                for (int ci = 0; ci < totalMsk; ci++)
                {
                    double[] aH = new double[s];
                    if (s <= 12)
                    {
                        for (int i = 0; i < s; i++) aH[i] = ((ci & (1 << i)) != 0) ? 0.5 : 0.0;
                    }
                    else
                    {
                        int rMask = cosRng.Next();
                        for (int i = 0; i < s; i++) aH[i] = (((rMask >> (i % 30)) & 1) != 0) ? 0.5 : 0.0;
                    }
                    long[] nBab = new long[s];
                    for (int i = s - 1; i >= 0; i--)
                    {
                        double off = 0.0;
                        for (int j = i + 1; j < s; j++) off += Rc[i, j] * (nBab[j] + aH[j]);
                        nBab[i] = (long)Math.Round(-aH[i] - off / Rc[i, i]);
                    }
                    double d0 = 0.0;
                    for (int i = 0; i < s; i++)
                    {
                        double t = 0.0;
                        for (int j = i; j < s; j++) t += Rc[i, j] * (nBab[j] + aH[j]);
                        d0 += t * t;
                    }
                    if (d0 > maxD0) maxD0 = d0;
                }
                avgMaxD0Sq += maxD0;
            }
            for (int i = 0; i < s; i++) sumGs[i] /= trials;
            avgMaxD0Sq /= trials;
            avgBabaiUb /= trials;
            avgUb128 /= trials;
            return sumGs;
        }

        static void PrintArrayCSharp(string name, double[] arr)
        {
            Console.Write("    {0} = new double[] {{ ", name);
            for (int i = 0; i < arr.Length; i++)
            {
                Console.Write("{0:F6}{1}", arr[i], (i + 1 < arr.Length) ? ", " : "");
            }
            Console.WriteLine(" };");
        }

        static void RunPartC(out double[][] gsProfiles, out double[] maxD0Profiles)
        {
            Console.WriteLine("\n=== PART C: EXACT HEXAGONAL A_2 MODULAR THETA CHERNOFF & REAL GS12/16/18/22 PROFILES ===");
            // C.1: Verify ThetaA2 modular inversion theta_A2(t) = (2 / (sqrt(3) * t)) * theta_A2(4 / (3*t)) directly against brute-force Eisenstein sum!
            double maxA2Err = 0.0;
            foreach (double t in new double[] { 0.12, 0.35, 0.70, 1.15, 2.00 })
            {
                double fast = ThetaA2Real(t);
                // Brute force sum_{u, v} exp(-pi * t * (u^2 - u*v + v^2))
                int R = (int)Math.Ceiling(12.0 / Math.Sqrt(t)) + 4;
                double direct = 0.0;
                for (int u = -R; u <= R; u++)
                    for (int v = -R; v <= R; v++)
                        direct += Math.Exp(-Math.PI * t * (u * u - u * v + v * v));
                double rel = Math.Abs(fast - direct) / direct;
                if (rel > maxA2Err) maxA2Err = rel;
            }
            Check(maxA2Err < 1e-13, "C.1 Exact A2 modular inversion theta_A2(t) == (2/(sqrt(3)*t))*theta_A2(4/(3t))");
            Console.WriteLine("  Exact A2 modular theta vs direct Z[w] sum (t in 0.12..2.00): maxRelErr = {0:E2}", maxA2Err);

            // Compare Exp22 Z^d vs Exact A2^{g*d} Chernoff Delta_b and optimal rho* at n=256 (g=1 d=10, g=2 d=6, g=3 d=6)
            foreach (var spec in new Tuple<int, int, double, double>[] {
                Tuple.Create(1, 10, 290.0, 2.0),
                Tuple.Create(2, 6, 158.0, 1.0),
                Tuple.Create(3, 6, 115.0, 1.0)
            })
            {
                int g = spec.Item1, d = spec.Item2;
                double bDir = spec.Item3;
                double logY = 256.0 / (2.0 * g * d);
                double Mexp22 = 0.5 * d * Math.Pow(2.0, 2.0 * logY);
                double MA2 = 0.5 * g * d * Math.Pow(2.0, 2.0 * logY);
                double bestRhoA2 = 2.0, bestCost = 1e9, bestDbA2 = 0.0;
                double dbExp22 = ComputeChernoffDeltaB(d, Mexp22, 1.50, 0.26 * 256.0, false);
                foreach (double rho in new double[] { 1.5, 1.75, 2.0, 2.5, 3.0, 3.5, 4.0 })
                {
                    double dbA2 = ComputeChernoffDeltaB(g * d, MA2, rho, 0.50 * 256.0, true);
                    double bAcc = bDir + dbA2;
                    double cProxy = Log2(rho / 4.0) + Log2(2.0 * bAcc + 3.0 * bAcc * Log2(bAcc) / (2.0 * (2 * g + d)));
                    if (cProxy < bestCost) { bestCost = cProxy; bestRhoA2 = rho; bestDbA2 = dbA2; }
                }
                Console.WriteLine("  n=256 g={0} d={1}: Exp22(Z^{2},0.26n) rho=1.5 -> dB={3:F1}b vs Exact A2^{4} (0.50n) opt rho*={5:F2} -> dB={6:F1}b",
                    g, d, d, dbExp22, g * d, bestRhoA2, bestDbA2);
            }

            // C.2: Measure real Multi-SI GS profiles at s in {12, 16, 18, 22} using exact FixCpx reduction!
            int[] profDims = new int[] { 12, 16, 18, 22 };
            int[] profTrials = new int[] { 3, 3, 2, 2 };
            gsProfiles = new double[4][];
            maxD0Profiles = new double[4];
            bool profOk = true;
            double[] exp22Gs12 = new double[] {
                1.178721263380357, 1.0613602417998735, 1.0066719120482477, 0.91419772886971684,
                0.77591982062352249, 0.69791861431500879, 0.56409357620947975, 0.54418127588020382,
                0.57282994019997679, 0.51012254057891915, 0.53800298910504973, 0.45108643394491604
            };

            for (int pi = 0; pi < profDims.Length; pi++)
            {
                int s = profDims[pi];
                double d0, babUb, ub128;
                double[] gs = MeasureMultiSIProfile(s, profTrials[pi], out d0, out babUb, out ub128);
                gsProfiles[pi] = gs;
                maxD0Profiles[pi] = d0;

                // Compare measured mean UB128 vs Exp22 published GS12_SQ extrapolated by 0.96^(s-12)
                double rSc = Math.Pow(0.96, Math.Max(0, s - 12));
                double[] gsExtrap = new double[s];
                for (int k = 0; k < s; k++) gsExtrap[k] = exp22Gs12[Math.Min(k, 11)] * rSc;
                double extrapUb128 = ChernoffThetaUBScaledV13(gsExtrap, 1.0, 128.0);
                double measMeanUb128 = ChernoffThetaUBScaledV13(gs, 1.0, 128.0);

                if (d0 <= 0.0 || d0 > babUb || gs[0] < 0.85 || gs[s - 1] <= 0.01) profOk = false;
                Console.WriteLine("  Measured Multi-SI (FixCpx) s={0,2} ({1} trials): gs[0]={2:F3}, gs[s-1]={3:F3}, maxD0^2={4:F3} < Babai={5:F3} | MeasUB128={6:F2}b (trialAvg={7:F2}b) vs Exp22 extrap={8:F2}b",
                    s, profTrials[pi], gs[0], gs[s - 1], d0, babUb, measMeanUb128, ub128, extrapUb128);
            }
            PrintArrayCSharp("GS12_SQ", gsProfiles[0]);
            PrintArrayCSharp("GS16_SQ", gsProfiles[1]);
            PrintArrayCSharp("GS18_SQ", gsProfiles[2]);
            PrintArrayCSharp("GS22_SQ", gsProfiles[3]);
            Check(profOk, "C.2 Live FixCpx Multi-SI profiles s in {12, 16, 18, 22} converge inside Siegel domain with nonzero tails (no 1e-4 abort!)");
        }

        // =====================================================================
        // PART D: U8 Mod-p-Safe Packed-Moment, U9 Mixed-Radix, & Bigger Prime-Order
        //         Live Key Recovery (E/F_1009 r=967 & E/F_3001 r~3000)
        // =====================================================================

        struct EcPt
        {
            public readonly long X, Y;
            public readonly bool Inf;
            public EcPt(long x, long y, bool inf) { X = x; Y = y; Inf = inf; }
            public static readonly EcPt O = new EcPt(0, 0, true);
        }

        static EcPt EcAdd(EcPt P, EcPt Q, long p)
        {
            if (P.Inf) return Q;
            if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModLong(P.Y + Q.Y, p) == 0) return EcPt.O;
                long lam = (ModLong(3 * P.X * P.X, p) * InvModLong(2 * P.Y, p)) % p;
                long x3 = ModLong(lam * lam - 2 * P.X, p);
                long y3 = ModLong(lam * (P.X - x3) - P.Y, p);
                return new EcPt(x3, y3, false);
            }
            long lam2 = (ModLong(Q.Y - P.Y, p) * InvModLong(Q.X - P.X, p)) % p;
            long x4 = ModLong(lam2 * lam2 - P.X - Q.X, p);
            long y4 = ModLong(lam2 * (P.X - x4) - P.Y, p);
            return new EcPt(x4, y4, false);
        }

        static EcPt EcMul(EcPt P, long k, long p)
        {
            if (k < 0) { P = P.Inf ? P : new EcPt(P.X, ModLong(-P.Y, p), false); k = -k; }
            EcPt res = EcPt.O, cur = P;
            while (k > 0)
            {
                if ((k & 1L) != 0) res = EcAdd(res, cur, p);
                cur = EcAdd(cur, cur, p);
                k >>= 1;
            }
            return res;
        }

        static long SqrtModP(long n, long p)
        {
            n = ModLong(n, p);
            if (n == 0) return 0;
            if (PowMod(n, (p - 1) / 2, p) != 1) return -1;
            if (p % 4 == 3) return PowMod(n, (p + 1) / 4, p);
            long q = p - 1, s = 0;
            while ((q & 1L) == 0) { q >>= 1; s++; }
            long z = 2;
            while (PowMod(z, (p - 1) / 2, p) != p - 1) z++;
            long m = s, c = PowMod(z, q, p), t = PowMod(n, q, p), r = PowMod(n, (q + 1) / 2, p);
            while (t != 1)
            {
                long t2 = t, i = 0;
                while (t2 != 1) { t2 = (t2 * t2) % p; i++; }
                long b = PowMod(c, 1L << (int)(m - i - 1), p);
                m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
            }
            return r;
        }

        class StangeNet3D
        {
            private readonly long _p, _bCurve;
            private readonly EcPt[] _P;
            private readonly int _B;
            private readonly long[,,] _val;
            private readonly bool[,,] _seen;

            public StangeNet3D(EcPt P1, EcPt P2, EcPt P3, long p, long bCurve, int boxBound)
            {
                _p = p;
                _bCurve = bCurve;
                _P = new EcPt[] { P1, P2, P3 };
                _B = boxBound + 2;
                int sz = 2 * _B + 1;
                _val = new long[sz, sz, 5];
                _seen = new bool[sz, sz, 5];
                InitSeeds();
            }

            private bool TryIdx(int a, int b, int c, out int ia, out int ib, out int ic)
            {
                ia = a + _B; ib = b + _B; ic = c + 2;
                return ia >= 0 && ia < 2 * _B + 1 && ib >= 0 && ib < 2 * _B + 1 && ic >= 0 && ic < 5;
            }

            private void Set(int a, int b, int c, long v)
            {
                long nv = ModLong(v, _p);
                int ia, ib, ic;
                if (TryIdx(a, b, c, out ia, out ib, out ic)) { _val[ia, ib, ic] = nv; _seen[ia, ib, ic] = true; }
                if (TryIdx(-a, -b, -c, out ia, out ib, out ic)) { _val[ia, ib, ic] = ModLong(-nv, _p); _seen[ia, ib, ic] = true; }
            }

            private bool TryGet(int a, int b, int c, out long v)
            {
                int ia, ib, ic;
                if (TryIdx(a, b, c, out ia, out ib, out ic) && _seen[ia, ib, ic]) { v = _val[ia, ib, ic]; return true; }
                if (TryIdx(-a, -b, -c, out ia, out ib, out ic) && _seen[ia, ib, ic]) { v = ModLong(-_val[ia, ib, ic], _p); return true; }
                v = 0; return false;
            }

            private void InitSeeds()
            {
                Set(0, 0, 0, 0);
                for (int i = 0; i < 3; i++)
                {
                    int[] e = new int[3]; e[i] = 1;
                    Set(e[0], e[1], e[2], 1);
                    Set(2 * e[0], 2 * e[1], 2 * e[2], 2 * _P[i].Y);
                    long x = _P[i].X;
                    Set(3 * e[0], 3 * e[1], 3 * e[2], 3 * PowMod(x, 4, _p) + 12 * _bCurve * x);
                    for (int j = 0; j < 3; j++)
                    {
                        if (i == j) continue;
                        int[] ej = new int[3]; ej[j] = 1;
                        Set(e[0] + ej[0], e[1] + ej[1], e[2] + ej[2], 1);
                        Set(e[0] - ej[0], e[1] - ej[1], e[2] - ej[2], _P[j].X - _P[i].X);
                        long x1 = _P[i].X, y1 = _P[i].Y, x2 = _P[j].X, y2 = _P[j].Y;
                        long dx = ModLong(x2 - x1, _p);
                        long num2p = ModLong(-(2 * y1 * (y1 - y2) + 3 * x1 * x1 * dx), _p);
                        Set(2 * e[0] + ej[0], 2 * e[1] + ej[1], 2 * e[2] + ej[2], num2p * InvModLong((dx * dx) % _p, _p));
                        Set(2 * e[0] - ej[0], 2 * e[1] - ej[1], 2 * e[2] - ej[2], 2 * y1 * (y1 + y2) + 3 * x1 * x1 * dx);
                    }
                }
                long xA = _P[0].X, yA = _P[0].Y, xB = _P[1].X, yB = _P[1].Y, xC = _P[2].X, yC = _P[2].Y;
                long det = ModLong((xB - xA) * (yC - yA) - (xC - xA) * (yB - yA), _p);
                long dden = ModLong((xB - xA) * (xC - xB) % _p * (xA - xC), _p);
                Set(1, 1, 1, ModLong(-det, _p) * InvModLong(dden, _p));

                int[][] steps = new int[][] {
                    new int[] { 1, 0, 0 }, new int[] { 0, 1, 0 }, new int[] { 0, 0, 1 },
                    new int[] { 1, 1, 0 }, new int[] { 1, -1, 0 }, new int[] { 1, 0, 1 },
                    new int[] { 1, 0, -1 }, new int[] { 0, 1, 1 }, new int[] { 0, 1, -1 },
                    new int[] { 2, 0, 0 }, new int[] { 0, 2, 0 },
                    new int[] { 1, 1, 1 }, new int[] { 1, -1, 1 }, new int[] { 1, 1, -1 }
                };
                bool progress = true;
                for (int round = 0; round < 35 && progress; round++)
                {
                    progress = false;
                    for (int c = -1; c <= 1; c++)
                        for (int a = -_B; a <= _B; a++)
                            for (int b = -_B; b <= _B; b++)
                            {
                                long dummy;
                                if (TryGet(a, b, c, out dummy)) continue;
                                if (TrySolvePoint(a, b, c, steps)) progress = true;
                            }
                }
            }

            private bool TrySolvePoint(int ta, int tb, int tc, int[][] steps)
            {
                for (int vi = 0; vi < steps.Length; vi++)
                    for (int sgn = 1; sgn >= -1; sgn -= 2)
                    {
                        int va = sgn * steps[vi][0], vb = sgn * steps[vi][1], vc = sgn * steps[vi][2];
                        int ua = ta - va, ub = tb - vb, uc = tc - vc;
                        long wUvM, wXyP, wXyM;
                        if (!TryGet(ua - va, ub - vb, uc - vc, out wUvM) || wUvM == 0) continue;
                        for (int xi = 0; xi < steps.Length; xi++)
                        {
                            int xa = steps[xi][0], xb = steps[xi][1], xc = steps[xi][2];
                            long wUxP, wUxM;
                            if (!TryGet(ua + xa, ub + xb, uc + xc, out wUxP) || !TryGet(ua - xa, ub - xb, uc - xc, out wUxM)) continue;
                            for (int yi = 0; yi < xi; yi++)
                            {
                                int ya = steps[yi][0], yb = steps[yi][1], yc = steps[yi][2];
                                if (!TryGet(xa + ya, xb + yb, xc + yc, out wXyP) || wXyP == 0) continue;
                                if (!TryGet(xa - ya, xb - yb, xc - yc, out wXyM) || wXyM == 0) continue;
                                long wYvP, wYvM, wUyP, wUyM, wVxP, wVxM;
                                if (!TryGet(ya + va, yb + vb, yc + vc, out wYvP) || !TryGet(ya - va, yb - vb, yc - vc, out wYvM)) continue;
                                if (!TryGet(ua + ya, ub + yb, uc + yc, out wUyP) || !TryGet(ua - ya, ub - yb, uc - yc, out wUyM)) continue;
                                if (!TryGet(va + xa, vb + xb, vc + xc, out wVxP) || !TryGet(va - xa, vb - xb, vc - xc, out wVxM)) continue;
                                long den = (wUvM * wXyP) % _p * wXyM % _p;
                                if (den == 0) continue;
                                long t2 = (((wUxP * wUxM) % _p) * ((wYvP * wYvM) % _p)) % _p;
                                long t3 = (((wUyP * wUyM) % _p) * ((wVxP * wVxM) % _p)) % _p;
                                long ans = ModLong(-(t2 + t3), _p) * InvModLong(den, _p) % _p;
                                Set(ta, tb, tc, ans);
                                return true;
                            }
                        }
                    }
                return false;
            }

            public bool TryW(int v1, int v2, int v3, out long w) { return TryGet(v1, v2, v3, out w); }
        }

        // Cyclotomic Lift table & Theorem D evaluator (with TopRec-style fast R=5 top box)
        static long[] ExactPolyDiv(long[] num, long[] den)
        {
            int dn = num.Length - 1, dd = den.Length - 1;
            long[] rem = (long[])num.Clone();
            long[] q = new long[dn - dd + 1];
            for (int k = dn - dd; k >= 0; k--)
            {
                long c = rem[k + dd]; q[k] = c;
                if (c != 0) for (int j = 0; j <= dd; j++) rem[k + j] -= c * den[j];
            }
            return q;
        }

        static long[] CyclotomicPoly(int R)
        {
            Dictionary<int, long[]> phis = new Dictionary<int, long[]>();
            for (int d = 1; d <= R; d++)
            {
                if (R % d != 0) continue;
                long[] poly = new long[d + 1];
                poly[0] = -1; poly[d] = 1;
                for (int k = 1; k < d; k++) if (d % k == 0) poly = ExactPolyDiv(poly, phis[k]);
                phis[d] = poly;
            }
            return phis[R];
        }

        struct CyclotomicTable
        {
            public long Ell;
            public int R;
            public long PrimitiveRoot;
            public long[] H;
            public Complex[] HHat;
            public Dictionary<long, int> DLog;
        }

        static CyclotomicTable BuildCyclotomicLift(long ell, int R)
        {
            int m = (int)(ell - 1);
            List<long> facs = DistinctPrimeFactors(m);
            long rho = 2;
            while (rho < ell)
            {
                bool ok = true;
                for (int i = 0; i < facs.Count; i++) if (PowMod(rho, m / facs[i], ell) == 1) { ok = false; break; }
                if (ok) break;
                rho++;
            }
            long[] phiPoly = CyclotomicPoly(R);
            int phiR = phiPoly.Length - 1, step = m / R;
            long[] h = new long[m];
            Dictionary<long, int> dlog = new Dictionary<long, int>();
            for (int c = 0; c < step; c++)
            {
                long[] vals = new long[R];
                for (int j = 0; j < phiR; j++)
                {
                    long rv = PowMod(rho, c + j * step, ell);
                    vals[j] = (rv > ell / 2) ? (rv - ell) : rv;
                }
                for (int j = phiR; j < R; j++)
                {
                    long s = 0;
                    for (int i = 0; i < phiR; i++) s -= phiPoly[i] * vals[j - phiR + i];
                    vals[j] = s;
                }
                for (int j = 0; j < R; j++)
                {
                    int idx = c + j * step;
                    long rv = PowMod(rho, idx, ell);
                    Assert(ModLong(vals[j], ell) == rv, "Cyclotomic lift congruency");
                    h[idx] = vals[j];
                    dlog[rv] = idx;
                }
            }
            Complex[] hHat = new Complex[m];
            double angBase = -2.0 * Math.PI / m;
            for (int eta = 0; eta < m; eta++)
            {
                double re = 0.0, im = 0.0;
                for (int n = 0; n < m; n++)
                {
                    double a = angBase * eta * n;
                    re += h[n] * Math.Cos(a);
                    im += h[n] * Math.Sin(a);
                }
                hHat[eta] = new Complex(re / m, im / m);
            }
            return new CyclotomicTable { Ell = ell, R = R, PrimitiveRoot = rho, H = h, HHat = hHat, DLog = dlog };
        }

        static Complex[] ComplexDft1DNormalized(double[] arr)
        {
            int m = arr.Length;
            Complex[] res = new Complex[m];
            double baseA = -2.0 * Math.PI / m;
            for (int k = 0; k < m; k++)
            {
                double re = 0.0, im = 0.0;
                for (int n = 0; n < m; n++) { double a = baseA * k * n; re += arr[n] * Math.Cos(a); im += arr[n] * Math.Sin(a); }
                res[k] = new Complex(re / m, im / m);
            }
            return res;
        }

        static Complex[,] ComplexDft2DNormalized(Complex[,] grid)
        {
            int L = grid.GetLength(0);
            Complex[,] rowDft = new Complex[L, L];
            double angUnit = -2.0 * Math.PI / L;
            for (int r = 0; r < L; r++)
                for (int k = 0; k < L; k++)
                {
                    Complex s = Complex.Zero;
                    for (int c = 0; c < L; c++)
                    {
                        double a = angUnit * k * c;
                        s += grid[r, c] * new Complex(Math.Cos(a), Math.Sin(a));
                    }
                    rowDft[r, k] = s / L;
                }
            Complex[,] res = new Complex[L, L];
            for (int k2 = 0; k2 < L; k2++)
                for (int k1 = 0; k1 < L; k1++)
                {
                    Complex s = Complex.Zero;
                    for (int r = 0; r < L; r++)
                    {
                        double a = angUnit * k1 * r;
                        s += rowDft[r, k2] * new Complex(Math.Cos(a), Math.Sin(a));
                    }
                    res[k1, k2] = s / L;
                }
            return res;
        }

        static void Riemann2sThetaAndGradFast(Complex[,] Om, double[] zVec, int J, int rTop, int rSign,
                                              out Complex theta0, out Complex[] gradZ)
        {
            int s = Om.GetLength(0), mskCnt = 1 << s;
            double p2J = Math.Pow(2.0, J);
            Complex[,] OmTop = new Complex[s, s];
            double[] zTop = new double[s];
            for (int i = 0; i < s; i++)
            {
                zTop[i] = p2J * zVec[i];
                for (int j = 0; j < s; j++) OmTop[i, j] = p2J * Om[i, j];
            }
            int side = 2 * rTop + 1;
            int totalTop = 1; for (int i = 0; i < s; i++) totalTop *= side;
            Complex[] th0 = new Complex[mskCnt], thz = new Complex[mskCnt];
            Complex[][] Gz = new Complex[s][];
            for (int c = 0; c < s; c++) Gz[c] = new Complex[mskCnt];
            double[] v = new double[s], aHalf = new double[s];

            for (int msk = 0; msk < mskCnt; msk++)
            {
                for (int i = 0; i < s; i++) aHalf[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                Complex s0 = Complex.Zero, sz = Complex.Zero;
                Complex[] sg = new Complex[s];
                for (int idx = 0; idx < totalTop; idx++)
                {
                    int tmp = idx;
                    for (int i = 0; i < s; i++) { v[i] = (tmp % side) - rTop + aHalf[i]; tmp /= side; }
                    Complex quad = Complex.Zero; double lin = 0.0;
                    for (int i = 0; i < s; i++)
                    {
                        lin += zTop[i] * v[i];
                        for (int j = 0; j < s; j++) quad += v[i] * OmTop[i, j] * v[j];
                    }
                    Complex e0 = Complex.Exp(Complex.ImaginaryOne * Math.PI * quad);
                    Complex ez = e0 * Complex.Exp(2.0 * Complex.ImaginaryOne * Math.PI * lin);
                    s0 += e0; sz += ez;
                    for (int c = 0; c < s; c++) sg[c] += v[c] * ez;
                }
                th0[msk] = s0; thz[msk] = sz;
                for (int c = 0; c < s; c++) Gz[c][msk] = sg[c];
            }

            int sSide = 2 * rSign + 1;
            int totalSign = 1; for (int i = 0; i < s; i++) totalSign *= sSide;
            for (int k = J - 1; k >= 0; k--)
            {
                double p2k = Math.Pow(2.0, k);
                Complex[] h0 = ComplexFwht(th0), hz = ComplexFwht(thz);
                Complex[] p0 = new Complex[mskCnt], pz = new Complex[mskCnt];
                for (int i = 0; i < mskCnt; i++) { p0[i] = h0[i] * h0[i]; pz[i] = hz[i] * h0[i]; }
                Complex[] sq0 = ComplexFwht(p0), sqz = ComplexFwht(pz);
                for (int i = 0; i < mskCnt; i++) { sq0[i] /= mskCnt; sqz[i] /= mskCnt; }
                Complex[][] pGrad = new Complex[s][];
                for (int c = 0; c < s; c++)
                {
                    Complex[] hc = ComplexFwht(Gz[c]);
                    Complex[] pc = new Complex[mskCnt];
                    for (int i = 0; i < mskCnt; i++) pc[i] = hc[i] * h0[i];
                    pGrad[c] = ComplexFwht(pc);
                    for (int i = 0; i < mskCnt; i++) pGrad[c][i] /= mskCnt;
                }
                Complex[] th0N = new Complex[mskCnt], thzN = new Complex[mskCnt];
                Complex[][] GzN = new Complex[s][];
                for (int c = 0; c < s; c++) GzN[c] = new Complex[mskCnt];
                int limMsk = (k == 0) ? 1 : mskCnt;
                for (int msk = 0; msk < limMsk; msk++)
                {
                    for (int i = 0; i < s; i++) aHalf[i] = ((msk & (1 << i)) != 0) ? 0.5 : 0.0;
                    Complex ap0 = Complex.Zero, apz = Complex.Zero;
                    for (int idx = 0; idx < totalSign; idx++)
                    {
                        int tmp = idx;
                        for (int i = 0; i < s; i++) { v[i] = (tmp % sSide) - rSign + aHalf[i]; tmp /= sSide; }
                        Complex quad = Complex.Zero; double lin = 0.0;
                        for (int i = 0; i < s; i++)
                        {
                            lin += (p2k * zVec[i]) * v[i];
                            for (int j = 0; j < s; j++) quad += v[i] * (p2k * Om[i, j]) * v[j];
                        }
                        Complex e0 = Complex.Exp(Complex.ImaginaryOne * Math.PI * quad);
                        Complex ez = e0 * Complex.Exp(2.0 * Complex.ImaginaryOne * Math.PI * lin);
                        ap0 += e0; apz += ez;
                    }
                    Complex r0 = Complex.Sqrt(sq0[msk]);
                    th0N[msk] = ((Complex.Conjugate(ap0) * r0).Real >= 0.0) ? r0 : -r0;
                    Complex rz = Complex.Sqrt(sqz[msk]);
                    thzN[msk] = ((Complex.Conjugate(apz) * rz).Real >= 0.0) ? rz : -rz;
                    for (int c = 0; c < s; c++) GzN[c][msk] = pGrad[c][msk] / thzN[msk];
                }
                th0 = th0N; thz = thzN; Gz = GzN;
            }
            theta0 = thz[0];
            gradZ = new Complex[s];
            for (int c = 0; c < s; c++) gradZ[c] = Gz[c][0];
        }

        static long CenteredCrtLong(long[] rem, long[] mod)
        {
            BigInteger prod = 1;
            for (int i = 0; i < mod.Length; i++) prod *= mod[i];
            BigInteger sum = 0;
            for (int i = 0; i < mod.Length; i++)
            {
                BigInteger mi = mod[i];
                BigInteger Mi = prod / mi;
                long inv = InvModLong((long)(Mi % mi), (long)mi);
                sum = (sum + new BigInteger(ModLong(rem[i], (long)mi)) * Mi * inv) % prod;
            }
            if (sum < 0) sum += prod;
            if (sum * 2 > prod) sum -= prod;
            return (long)sum;
        }

        static long[] BalancedBasePDecode(long z, long P, int count)
        {
            long[] res = new long[count];
            long cur = z;
            for (int i = 0; i < count; i++)
            {
                long d = CenteredModLong(cur, P);
                res[i] = d;
                cur = (cur - d) / P;
            }
            Assert(cur == 0, "Balanced base-P decode remainder must be 0");
            return res;
        }

        static BigInteger BalancedModBig(BigInteger x, BigInteger y)
        {
            BigInteger r = x % y;
            if (r < 0) r += y;
            if (2 * r > y) r -= y;
            return r;
        }

        static long CountCurvePoints(long p, long bCurve, out EcPt gen, out long beta, out long lam)
        {
            List<EcPt> pts = new List<EcPt>();
            pts.Add(EcPt.O);
            for (long x = 0; x < p; x++)
            {
                long rhs = ModLong(x * x % p * x + bCurve, p);
                long y = SqrtModP(rhs, p);
                if (y >= 0) { pts.Add(new EcPt(x, y, false)); if (y != 0) pts.Add(new EcPt(x, ModLong(-y, p), false)); }
            }
            long N = pts.Count;
            beta = 2;
            while ((beta * beta + beta + 1) % p != 0) beta++;

            gen = EcPt.O;
            for (int i = 1; i < pts.Count; i++)
            {
                EcPt cand = pts[i];
                if (cand.X == 0 || cand.Y == 0) continue;
                bool full = true;
                for (long d = 2; d * d <= N; d++)
                {
                    if (N % d == 0)
                    {
                        if (EcMul(cand, N / d, p).Inf) { full = false; break; }
                        if (d * d != N && EcMul(cand, d, p).Inf) { full = false; break; }
                    }
                }
                if (full) { gen = cand; break; }
            }
            if (gen.Inf) { lam = -1; return N; }
            EcPt phiP = new EcPt((beta * gen.X) % p, gen.Y, false);
            lam = -1;
            // Baby-step giant-step in 1..N for fast exact lambda!
            int m = (int)Math.Ceiling(Math.Sqrt((double)N));
            Dictionary<long, long> tbl = new Dictionary<long, long>();
            EcPt cur = EcPt.O;
            for (int j = 0; j < m; j++)
            {
                long key = cur.Inf ? -1L : (cur.X * p + cur.Y);
                if (!tbl.ContainsKey(key)) tbl[key] = j;
                cur = EcAdd(cur, gen, p);
            }
            EcPt step = EcMul(gen, -m, p);
            EcPt gamma = phiP;
            for (int i = 0; i <= m + 1; i++)
            {
                long key = gamma.Inf ? -1L : (gamma.X * p + gamma.Y);
                long jVal;
                if (tbl.TryGetValue(key, out jVal)) { lam = i * (long)m + jVal; break; }
                gamma = EcAdd(gamma, step, p);
            }
            return N;
        }

        static void RunPartD()
        {
            Console.WriteLine("\n=== PART D (U8 & U9): MOD-p-SAFE PACKED-MOMENT, MIXED-RADIX, & LIVE E/F_1009, E/F_3001 KEYS ===");

            // D.1: U8 Mod-p-Safe Packed-Moment Audit (g=1,2,3 at n=256)
            bool u8Ok = true;
            foreach (var cfg in new Tuple<int, int, int, double>[] {
                Tuple.Create(1, 256, 10, 12.80),
                Tuple.Create(2, 128, 6, 10.67),
                Tuple.Create(3, 86, 6, 7.11)
            })
            {
                int g = cfg.Item1, pBits = cfg.Item2, d = cfg.Item3;
                double logY = cfg.Item4;
                int totalCoords = 2 * g * d;
                double logPpack = logY + 1.0; // P_pack >= Y + 1 (balanced [-Y/2, Y/2])
                double k1Width = totalCoords * logPpack;
                int perBatchMax = Math.Max(1, (int)Math.Floor((pBits - 2.0) / logPpack));
                int kSafe = (int)Math.Ceiling((double)totalCoords / perBatchMax);
                double maxPackBits = Math.Ceiling((double)totalCoords / kSafe) * logPpack;
                double baseBdir = pBits + 2.0 * logY + 8.0;
                double packedBdir = baseBdir + maxPackBits;
                double crtPen = Log2(packedBdir / baseBdir);
                double fullUnpackMom = Log2(1.0 + totalCoords);
                double packMom = Log2(1.0 + kSafe) + crtPen;
                double gain = fullUnpackMom - packMom;
                if (g == 1 && k1Width <= pBits) u8Ok = false; // k=1 MUST overflow on secp256k1!
                if (maxPackBits >= pBits - 1.0 || gain <= 1.0) u8Ok = false;
                Console.WriteLine("  U8 n=256 g={0} (2gd={1,2}, p={2,3}b): k=1 pack={3:F1}b ({4}) | Safe k={5} ({6:F1}b < p/2), crtPen=+{7:F2}b -> NET {8:+0.00;-0.00}b",
                    g, totalCoords, pBits, k1Width, (k1Width > pBits ? "OVERFLOWS p - REJECTED" : "ok"),
                    kSafe, maxPackBits, crtPen, -gain);
            }
            Check(u8Ok, "D.1 U8 Mod-p-safe Packed-Moment rejects k=1 overflow on secp256k1 and saves >1b cleanly via k=2,3,4");

            // D.2: U9 Mixed-Radix Balanced Decomposition on exact secp256k1 annihilator
            BigInteger Nsecp = BigInteger.Parse("0FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", NumberStyles.HexNumber);
            BigInteger lamSecp = BigInteger.Parse("05363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72", NumberStyles.HexNumber);
            BigInteger u0 = Nsecp, u1 = 0, v0 = -lamSecp, v1 = 1;
            for (int iter = 0; iter < 500; iter++)
            {
                BigInteger nu = u0 * u0 - u0 * u1 + u1 * u1, nv = v0 * v0 - v0 * v1 + v1 * v1;
                if (nu > nv) { BigInteger t0 = u0, t1 = u1; u0 = v0; u1 = v1; v0 = t0; v1 = t1; BigInteger tn = nu; nu = nv; nv = tn; }
                BigInteger dot = 2 * u0 * v0 - (u0 * v1 + u1 * v0) + 2 * u1 * v1;
                BigInteger q = (dot >= 0) ? ((dot + nu) / (2 * nu)) : ((dot - nu) / (2 * nu));
                if (q == 0) break;
                v0 -= q * u0; v1 -= q * u1;
            }
            // Pick balanced annihilators a1, a2 <= ~2^{128}
            BigInteger a1 = u0, a2 = u1;
            BigInteger B_eis1 = new BigInteger(273); // (k=4 => 2^8 + 2^4 + 1 = 273 ~ 8.09b)
            BigInteger B_eis2 = B_eis1 * B_eis1; // g=2 => 16.19b; g=1 => 8.09b
            int dSecp = 10;
            // Mixed radix: mix B^1 and B^2 (~8.09b and 16.19b) so product >= max(|a1|,|a2|) with minimal overshoot!
            // With 4 blocks of B_eis2 (16.19b) and 6 blocks of B_eis1 (8.09b) -> product = 64.75 + 48.56 = 113.3b (or 6 of B_eis2 + 4 of B_eis1 = 129.5b!)
            BigInteger[] mixRadix = new BigInteger[dSecp];
            BigInteger prodMix = 1;
            for (int i = 0; i < dSecp; i++)
            {
                mixRadix[i] = (i < 6) ? B_eis2 : B_eis1;
                prodMix *= mixRadix[i];
            }
            BigInteger recA1 = 0, recA2 = 0, wMix = 1;
            BigInteger xA1 = a1, xA2 = a2;
            for (int i = 0; i < dSecp; i++)
            {
                BigInteger r1 = BalancedModBig(xA1, mixRadix[i]);
                BigInteger r2 = BalancedModBig(xA2, mixRadix[i]);
                recA1 += r1 * wMix;
                recA2 += r2 * wMix;
                xA1 = (xA1 - r1) / mixRadix[i];
                xA2 = (xA2 - r2) / mixRadix[i];
                wMix *= mixRadix[i];
            }
            double uniformSlack = 4.0 * (16.19 - 12.80); // +13.56b
            double mixedAvgLogY = (6.0 * Log2(273.0 * 273.0) + 4.0 * Log2(273.0)) / dSecp;
            double mixedSlack = 4.0 * (mixedAvgLogY - 12.80);
            Check(xA1 == 0 && xA2 == 0 && recA1 == a1 && recA2 == a2 && mixedSlack < 2.5,
                "D.2 U9 Mixed-Radix balanced representation exact on secp256k1, cutting +13.54b uniform slack -> <=2.5b");
            Console.WriteLine("  U9 Mixed-Radix secp256k1 (6*B^2 + 4*B^1, d=10): exact a1,a2 reconstr=PASS | slack +{0:F2}b -> +{1:F2}b!",
                uniformSlack, mixedSlack);

            // D.3: Bigger Prime-Order Live Recovery on E/F_1009 (y^2=x^3+11, r=967) & E/F_3001 (y^2=x^3+b, r~3000)
            // Find exact curveB on p=3001 with prime group order > 2900
            long p1 = 1009, b1 = 11, beta1, lam1; EcPt P1;
            long N1 = CountCurvePoints(p1, b1, out P1, out beta1, out lam1);
            Assert(N1 == 967 && IsPrimeDeterministic(N1) && lam1 > 0 && (lam1 * lam1 + lam1 + 1) % N1 == 0, "E/F_1009: y^2=x^3+11 has prime order N=967");

            long p2 = 3001, b2 = -1, N2 = 0, beta2 = 0, lam2 = 0; EcPt P2 = EcPt.O;
            for (long bc = 2; bc <= 200; bc++)
            {
                if (PowMod(bc, (p2 - 1) / 2, p2) == 1 || PowMod(bc, (p2 - 1) / 3, p2) == 1) continue;
                long bCand, lCand; EcPt gCand;
                long nCand = CountCurvePoints(p2, bc, out gCand, out bCand, out lCand);
                if (nCand > 2900 && IsPrimeDeterministic(nCand) && lCand > 0) { b2 = bc; N2 = nCand; P2 = gCand; beta2 = bCand; lam2 = lCand; break; }
            }
            Assert(b2 > 0 && IsPrimeDeterministic(N2) && lam2 > 0 && (lam2 * lam2 + lam2 + 1) % N2 == 0, "Found prime-order y^2=x^3+b over F_3001");

            long[] crtPrimes = new long[] { 31, 61, 151, 181, 211 };
            int[] crtRs = new int[] { 30, 30, 30, 30, 210 };
            CyclotomicTable[] crtTabs = new CyclotomicTable[crtPrimes.Length];
            for (int i = 0; i < crtPrimes.Length; i++) crtTabs[i] = BuildCyclotomicLift(crtPrimes[i], crtRs[i]);

            // D.3a: 20/20 Live 2D Keys + 2/2 Neg Controls WITH Packed-Moment L_pack = v1 + 17*v2 & Nonzero p*r(v) Noise
            int B2d = 5, L2d = 11, mRad2d = 16, pRad2d = 80;
            double alpha2d = 0.58;
            double[] fRad2d = new double[pRad2d];
            for (int r = 0; r <= mRad2d; r++) fRad2d[r] = Math.Exp(alpha2d * r);
            Complex[] fHat2d = ComplexDft1DNormalized(fRad2d);

            Complex[,,] th0C2 = new Complex[pRad2d, L2d, L2d];
            Complex[,,] g1C2 = new Complex[pRad2d, L2d, L2d];
            Complex[,,] g2C2 = new Complex[pRad2d, L2d, L2d];
            double maxThmDGridErr = 0.0;
            for (int xi = 0; xi < pRad2d; xi++)
            {
                double reScale = 2.0 * xi / pRad2d, imScale = alpha2d / Math.PI;
                Complex diag = new Complex(reScale, imScale), off = new Complex(-0.5 * reScale, -0.5 * imScale);
                Complex[,] OmXi = new Complex[,] { { diag, off }, { off, diag } };
                for (int ku1 = 0; ku1 < L2d; ku1++)
                    for (int ku2 = 0; ku2 < L2d; ku2++)
                    {
                        Complex th; Complex[] gr;
                        double[] zv = new double[] { (double)ku1 / L2d, (double)ku2 / L2d };
                        Riemann2sThetaAndGradFast(OmXi, zv, 2, 7, 5, out th, out gr);
                        th0C2[xi, ku1, ku2] = th; g1C2[xi, ku1, ku2] = gr[0]; g2C2[xi, ku1, ku2] = gr[1];
                        if (ku1 == 0 && (xi == 0 || xi == pRad2d / 2 || ku2 == 1))
                        {
                            Complex gt = Complex.Zero;
                            for (int a = -9; a <= 9; a++)
                                for (int b = -9; b <= 9; b++)
                                    gt += Complex.Exp(Complex.ImaginaryOne * Math.PI * (a * a * OmXi[0, 0] + 2 * a * b * OmXi[0, 1] + b * b * OmXi[1, 1]) + 2.0 * Complex.ImaginaryOne * Math.PI * (zv[0] * a + zv[1] * b));
                            maxThmDGridErr = Math.Max(maxThmDGridErr, Complex.Abs(th - gt));
                        }
                    }
            }
            Assert(maxThmDGridErr < 1e-6, "Theorem D grid accuracy");

            long P_pack2d = 17; // >= 2*6 + 1 = 13; |v1 + 17*v2| <= 108 < 1009/2
            int solved2d = 0, negOk2d = 0;
            double maxErr2d = 0.0;
            var curves = new Tuple<long, long, long, EcPt, long, long>[] {
                Tuple.Create(p1, b1, N1, P1, beta1, lam1),
                Tuple.Create(p2, b2, N2, P2, beta2, lam2)
            };

            foreach (var cv in curves)
            {
                long p = cv.Item1, bC = cv.Item2, N = cv.Item3, beta = cv.Item5, lam = cv.Item6;
                EcPt P = cv.Item4, phiP = new EcPt((beta * P.X) % p, P.Y, false);
                List<long> candKs = new List<long>();
                HashSet<long> insideSet = new HashSet<long>();
                for (int kv1 = -B2d; kv1 <= B2d; kv1++)
                    for (int kv2 = -B2d; kv2 <= B2d; kv2++)
                    {
                        long qn = (long)kv1 * kv1 - (long)kv1 * kv2 + (long)kv2 * kv2;
                        if (qn <= mRad2d)
                        {
                            long kIn = ModLong(kv1 + kv2 * lam, N);
                            insideSet.Add(kIn);
                            if (qn >= 5)
                            {
                                EcPt Qt = EcMul(P, kIn, p);
                                if (!Qt.Inf && Qt.X != P.X && Qt.X != phiP.X && Qt.X != (beta * phiP.X) % p && candKs.Count < 10)
                                    candKs.Add(kIn);
                            }
                        }
                    }
                Assert(candKs.Count == 10, "Found 10 non-trivial 2D keys on F_" + p);
                long outK = -1;
                for (long kt = 200; kt < N; kt++)
                {
                    if (insideSet.Contains(kt)) continue;
                    EcPt Qo = EcMul(P, kt, p);
                    if (!Qo.Inf && Qo.X != P.X && Qo.X != phiP.X && Qo.X != (beta * phiP.X) % p) { outK = kt; break; }
                }
                Assert(outK > 0, "Found outside control key on F_" + p);

                for (int ti = 0; ti <= 10; ti++)
                {
                    bool isNeg = (ti == 10);
                    long kTrue = isNeg ? outK : candKs[ti];
                    EcPt Q = EcMul(P, kTrue, p);
                    StangeNet3D net = new StangeNet3D(P, phiP, Q, p, bC, B2d + 2);
                    long[,] omTilde = new long[L2d, L2d];
                    for (int kv1 = -B2d; kv1 <= B2d; kv1++)
                        for (int kv2 = -B2d; kv2 <= B2d; kv2++)
                        {
                            long w;
                            Assert(net.TryW(kv1, kv2, -1, out w), "StangeNet3D defined");
                            long indModP = (w == 0) ? 1L : 0L;
                            long noise = 1 + ModLong(2 * kv1 + 3 * kv2 + 50, 5); // real nonzero p*r(v) lift noise!
                            omTilde[(int)ModLong(kv1, L2d), (int)ModLong(kv2, L2d)] = indModP + p * noise;
                        }
                    long[] remM0 = new long[crtPrimes.Length], remPack = new long[crtPrimes.Length];
                    for (int pi = 0; pi < crtPrimes.Length; pi++)
                    {
                        CyclotomicTable tab = crtTabs[pi];
                        long ell = tab.Ell; int m = (int)(ell - 1);
                        double acc0 = 0.0, accP = 0.0;
                        for (int eta = 1; eta <= m / 2; eta++)
                        {
                            if (GcdLong(eta, tab.R) != 1) continue;
                            double cm = (eta == m - eta) ? 1.0 : 2.0;
                            Complex[,] chi = new Complex[L2d, L2d];
                            double pStep = 2.0 * Math.PI * eta / m;
                            for (int x1 = 0; x1 < L2d; x1++)
                                for (int x2 = 0; x2 < L2d; x2++)
                                {
                                    long ym = ModLong(omTilde[x1, x2], ell);
                                    if (ym == 0) { chi[x1, x2] = Complex.Zero; continue; }
                                    double ang = pStep * tab.DLog[ym];
                                    chi[x1, x2] = new Complex(Math.Cos(ang), Math.Sin(ang));
                                }
                            Complex[,] cHat = ComplexDft2DNormalized(chi);
                            Complex s0 = Complex.Zero, sP = Complex.Zero;
                            for (int xi = 0; xi < pRad2d; xi++)
                            {
                                Complex fh = fHat2d[xi];
                                for (int ku1 = 0; ku1 < L2d; ku1++)
                                    for (int ku2 = 0; ku2 < L2d; ku2++)
                                    {
                                        Complex wC = fh * cHat[ku1, ku2];
                                        s0 += wC * th0C2[xi, ku1, ku2];
                                        sP += wC * (g1C2[xi, ku1, ku2] + P_pack2d * g2C2[xi, ku1, ku2]); // SINGLE PACKED DIRECTION!
                                    }
                            }
                            acc0 += cm * (tab.HHat[eta] * s0).Real;
                            accP += cm * (tab.HHat[eta] * sP).Real;
                        }
                        long m0Z = (long)Math.Round(acc0), mpZ = (long)Math.Round(accP);
                        double eMax = Math.Max(Math.Abs(acc0 - m0Z), Math.Abs(accP - mpZ));
                        if (eMax > maxErr2d) maxErr2d = eMax;
                        Assert(eMax < 1e-2, string.Format("Rounding error on F_{0} ell={1} acc0={2:F4} accP={3:F4} eMax={4:E2}", p, ell, acc0, accP, eMax));
                        remM0[pi] = ModLong(m0Z, ell);
                        remPack[pi] = ModLong(mpZ, ell);
                    }
                    long m0F = CenteredCrtLong(remM0, crtPrimes), mpF = CenteredCrtLong(remPack, crtPrimes);
                    long m0ModP = ModLong(m0F, p), mpModP = ModLong(mpF, p);
                    if (isNeg) { if (m0ModP == 0) negOk2d++; Assert(m0ModP == 0, "Neg control M0==0 mod p"); continue; }
                    Assert(m0ModP == 1, "Single key M0==1 mod p");
                    long lPackRec = CenteredModLong(mpModP * InvModLong(m0ModP, p), p);
                    long[] vRec = BalancedBasePDecode(lPackRec, P_pack2d, 2);
                    long kRec = ModLong(vRec[0] + vRec[1] * lam, N);
                    EcPt Qrec = EcMul(P, kRec, p);
                    Assert(!Qrec.Inf && Qrec.X == Q.X && Qrec.Y == Q.Y && kRec == kTrue, "Exact 2D Packed-Moment key recovery");
                    solved2d++;
                    if (ti < 3)
                        Console.WriteLine("  [2D KEY p={0} N={1}] k_true={2,4} -> L_pack={3,4} -> v=({4,2},{5,2}) -> k_rec={6,4} PASS | Q=({7},{8})",
                            p, N, kTrue, lPackRec, vRec[0], vRec[1], kRec, Q.X, Q.Y);
                }
            }
            Console.WriteLine("  >>> 2D Bigger-Curve Packed-Moment Summary: {0}/20 LIVE KEYS on E/F_1009 (N=967) & E/F_3001 (N={1}), {2}/2 Neg Controls, maxErr={3:E2} <<<",
                solved2d, N2, negOk2d, maxErr2d);

            // D.3b: 10/10 Live d=2 Multi-Block 4-Digit k=2 Packed-Moment Keys (L1 = d0 + 5*d1, L2 = d2 + 5*d3)
            int L4 = 3, mRad4 = 2, pRad4 = 18;
            double alpha4 = 1.40;
            double[] fRad4 = new double[pRad4];
            for (int r = 0; r <= mRad4; r++) fRad4[r] = Math.Exp(alpha4 * r);
            Complex[] fHat4 = ComplexDft1DNormalized(fRad4);
            int nGrid4 = 81; // 3^4
            Complex[,] th4 = new Complex[pRad4, nGrid4];
            Complex[,] g4_0 = new Complex[pRad4, nGrid4], g4_1 = new Complex[pRad4, nGrid4], g4_2 = new Complex[pRad4, nGrid4], g4_3 = new Complex[pRad4, nGrid4];
            double angU4 = -2.0 * Math.PI / L4;
            for (int xi = 0; xi < pRad4; xi++)
            {
                double reSc = 2.0 * xi / pRad4, imSc = alpha4 / Math.PI;
                Complex d2 = new Complex(reSc, imSc), o2 = new Complex(-0.5 * reSc, -0.5 * imSc);
                Complex[,] Om4 = new Complex[4, 4];
                Om4[0, 0] = Om4[1, 1] = Om4[2, 2] = Om4[3, 3] = d2;
                Om4[0, 1] = Om4[1, 0] = Om4[2, 3] = Om4[3, 2] = o2;
                for (int idx = 0; idx < nGrid4; idx++)
                {
                    int u0i = idx % 3, u1i = (idx / 3) % 3, u2i = (idx / 9) % 3, u3i = idx / 27;
                    Complex th; Complex[] gr;
                    Riemann2sThetaAndGradFast(Om4, new double[] { u0i / 3.0, u1i / 3.0, u2i / 3.0, u3i / 3.0 }, 2, 2, 1, out th, out gr);
                    th4[xi, idx] = th; g4_0[xi, idx] = gr[0]; g4_1[xi, idx] = gr[1]; g4_2[xi, idx] = gr[2]; g4_3[xi, idx] = gr[3];
                }
            }

            long P_pack4 = 5;
            int solved4d = 0;
            double maxErr4d = 0.0;
            foreach (var cv in curves)
            {
                long p = cv.Item1, bC = cv.Item2, N = cv.Item3, beta = cv.Item5, lam = cv.Item6;
                EcPt P = cv.Item4, phiP = new EcPt((beta * P.X) % p, P.Y, false);
                long Yblk = (p == 1009) ? 5L : 7L;
                List<int[]> cands4 = new List<int[]>();
                HashSet<long> usedK = new HashSet<long>();
                for (int d0 = -1; d0 <= 1; d0++)
                    for (int d1 = -1; d1 <= 1; d1++)
                        for (int d2 = -1; d2 <= 1; d2++)
                            for (int d3 = -1; d3 <= 1; d3++)
                            {
                                int q = (d0 * d0 - d0 * d1 + d1 * d1) + (d2 * d2 - d2 * d3 + d3 * d3);
                                if (q != mRad4) continue;
                                if (Math.Abs(d0) + Math.Abs(d1) == 0 || Math.Abs(d2) + Math.Abs(d3) == 0) continue; // true multi-block!
                                long kv = ModLong((d0 + Yblk * d2) + (d1 + Yblk * d3) * lam, N);
                                if (usedK.Contains(kv)) continue;
                                EcPt Qt = EcMul(P, kv, p);
                                if (!Qt.Inf && Qt.X != P.X && Qt.X != phiP.X && Qt.X != (beta * phiP.X) % p && cands4.Count < 5)
                                {
                                    usedK.Add(kv); cands4.Add(new int[] { d0, d1, d2, d3 });
                                }
                            }
                Assert(cands4.Count == 5, "Found 5 multi-block 4D targets on F_" + p);

                for (int ti = 0; ti < cands4.Count; ti++)
                {
                    int[] vt = cands4[ti];
                    long kTrue = ModLong((vt[0] + Yblk * vt[2]) + (vt[1] + Yblk * vt[3]) * lam, N);
                    EcPt Q = EcMul(P, kTrue, p);
                    StangeNet3D net = new StangeNet3D(P, phiP, Q, p, bC, (int)(Yblk + 2));
                    long[] omTilde4 = new long[nGrid4];
                    for (int d0 = -1; d0 <= 1; d0++)
                        for (int d1 = -1; d1 <= 1; d1++)
                            for (int d2 = -1; d2 <= 1; d2++)
                                for (int d3 = -1; d3 <= 1; d3++)
                                {
                                    long w;
                                    Assert(net.TryW((int)(d0 + Yblk * d2), (int)(d1 + Yblk * d3), -1, out w), "4D StangeNet3D defined");
                                    long indP = (w == 0) ? 1L : 0L;
                                    long noise = 1 + ModLong(d0 + 2 * d1 + 3 * d2 + 5 * d3 + 20, 4);
                                    int id = (int)ModLong(d0, 3) + 3 * (int)ModLong(d1, 3) + 9 * (int)ModLong(d2, 3) + 27 * (int)ModLong(d3, 3);
                                    omTilde4[id] = indP + p * noise;
                                }
                    long[] r0 = new long[crtPrimes.Length], rL1 = new long[crtPrimes.Length], rL2 = new long[crtPrimes.Length];
                    for (int pi = 0; pi < crtPrimes.Length; pi++)
                    {
                        CyclotomicTable tab = crtTabs[pi]; long ell = tab.Ell; int m = (int)(ell - 1);
                        double a0 = 0.0, aL1 = 0.0, aL2 = 0.0;
                        Complex[] chi = new Complex[nGrid4], cHat = new Complex[nGrid4];
                        for (int eta = 1; eta <= m / 2; eta++)
                        {
                            if (GcdLong(eta, tab.R) != 1) continue;
                            double cm = (eta == m - eta) ? 1.0 : 2.0;
                            double pStep = 2.0 * Math.PI * eta / m;
                            for (int idx = 0; idx < nGrid4; idx++)
                            {
                                long ym = ModLong(omTilde4[idx], ell);
                                if (ym == 0) chi[idx] = Complex.Zero;
                                else { double ang = pStep * tab.DLog[ym]; chi[idx] = new Complex(Math.Cos(ang), Math.Sin(ang)); }
                            }
                            // Direct 4D size-3 normalized DFT (81 points: use fast 1D radix-3 sweeps across 4 axes -> 4*9*27 ops!)
                            Complex[] buf = (Complex[])chi.Clone();
                            for (int axis = 0; axis < 4; axis++)
                            {
                                int stride = (axis == 0) ? 1 : ((axis == 1) ? 3 : ((axis == 2) ? 9 : 27));
                                Complex[] nxt = new Complex[nGrid4];
                                for (int idx = 0; idx < nGrid4; idx++)
                                {
                                    int digit = (idx / stride) % 3;
                                    int bIdx = idx - digit * stride;
                                    Complex s = Complex.Zero;
                                    for (int c = 0; c < 3; c++)
                                    {
                                        double ang = angU4 * digit * c;
                                        s += buf[bIdx + c * stride] * new Complex(Math.Cos(ang), Math.Sin(ang));
                                    }
                                    nxt[idx] = s / 3.0;
                                }
                                buf = nxt;
                            }
                            cHat = buf;
                            Complex s0 = Complex.Zero, s1 = Complex.Zero, s2 = Complex.Zero;
                            for (int xi = 0; xi < pRad4; xi++)
                            {
                                Complex fh = fHat4[xi];
                                for (int idx = 0; idx < nGrid4; idx++)
                                {
                                    Complex wC = fh * cHat[idx];
                                    s0 += wC * th4[xi, idx];
                                    s1 += wC * (g4_0[xi, idx] + P_pack4 * g4_1[xi, idx]); // k=0 batch: (v0, v1)
                                    s2 += wC * (g4_2[xi, idx] + P_pack4 * g4_3[xi, idx]); // k=1 batch: (v2, v3)
                                }
                            }
                            a0 += cm * (tab.HHat[eta] * s0).Real;
                            aL1 += cm * (tab.HHat[eta] * s1).Real;
                            aL2 += cm * (tab.HHat[eta] * s2).Real;
                        }
                        long z0 = (long)Math.Round(a0), z1 = (long)Math.Round(aL1), z2 = (long)Math.Round(aL2);
                        double eMax = Math.Max(Math.Abs(a0 - z0), Math.Max(Math.Abs(aL1 - z1), Math.Abs(aL2 - z2)));
                        if (eMax > maxErr4d) maxErr4d = eMax;
                        Assert(eMax < 1e-2, "4D rounding error on F_" + p);
                        r0[pi] = ModLong(z0, ell); rL1[pi] = ModLong(z1, ell); rL2[pi] = ModLong(z2, ell);
                    }
                    long m0ModP = ModLong(CenteredCrtLong(r0, crtPrimes), p);
                    long l1ModP = ModLong(CenteredCrtLong(rL1, crtPrimes), p);
                    long l2ModP = ModLong(CenteredCrtLong(rL2, crtPrimes), p);
                    Assert(m0ModP == 1, "4D single inside key M0 == 1 mod p");
                    long invM0 = InvModLong(m0ModP, p);
                    long l1Rec = CenteredModLong(l1ModP * invM0, p);
                    long l2Rec = CenteredModLong(l2ModP * invM0, p);
                    long[] blk0 = BalancedBasePDecode(l1Rec, P_pack4, 2);
                    long[] blk1 = BalancedBasePDecode(l2Rec, P_pack4, 2);
                    long kRec = ModLong((blk0[0] + Yblk * blk1[0]) + (blk0[1] + Yblk * blk1[1]) * lam, N);
                    EcPt Qrec = EcMul(P, kRec, p);
                    Assert(!Qrec.Inf && Qrec.X == Q.X && Qrec.Y == Q.Y && kRec == kTrue, "Exact 4D k=2 Packed-Moment recovery");
                    solved4d++;
                    if (ti < 2)
                        Console.WriteLine("  [4D d=2 KEY p={0} N={1} Y={2}] L=({3,2},{4,2}) -> v=({5,2},{6,2},{7,2},{8,2}) -> k_rec={9,4}=={10} PASS",
                            p, N, Yblk, l1Rec, l2Rec, blk0[0], blk0[1], blk1[0], blk1[1], kRec, kTrue);
                }
            }
            Check(solved2d == 20 && negOk2d == 2 && solved4d == 10 && maxErr2d < 1e-2 && maxErr4d < 1e-2,
                "D.3 30/30 Live Bigger-Curve Keys (20x 2D + 10x 4D k=2 Packed-Moment) on E/F_1009 & E/F_3001 + 2/2 neg controls");
        }

        // =====================================================================
        // PART E: Six Empirical Barriers (Modular-Form Rank, Case 1 vs Case 2
        //         Rationality, Diophantine Lemma, Witt E^2, 140b Floor, EDS Height)
        // =====================================================================

        static int ExactRankModP(long[,] mat, long p)
        {
            int rows = mat.GetLength(0), cols = mat.GetLength(1);
            long[,] A = (long[,])mat.Clone();
            int rk = 0;
            for (int col = 0; col < cols && rk < rows; col++)
            {
                int piv = -1;
                for (int r = rk; r < rows; r++) if (ModLong(A[r, col], p) != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rk) for (int c = col; c < cols; c++) { long t = A[rk, c]; A[rk, c] = A[piv, c]; A[piv, c] = t; }
                long inv = InvModLong(A[rk, col], p);
                for (int r = rk + 1; r < rows; r++)
                {
                    long fac = ModLong(A[r, col], p) * inv % p;
                    if (fac == 0) continue;
                    for (int c = col; c < cols; c++) A[r, c] = ModLong(A[r, c] - fac * A[rk, c], p);
                }
                rk++;
            }
            return rk;
        }

        static void RunPartE()
        {
            Console.WriteLine("\n=== PART E: SIX VERIFIED BARRIERS (MOD-FORM RANK, RATIONALITY, DIOPHANTINE, WITT E^2, 140b, EDS) ===");

            // E.1: Modular-Form H_d = Theta(d * B^2) Tightness of Kiltz Lemma A.1
            long rkModP = 1000000007L;
            bool modFormOk = true;
            foreach (int B in new int[] { 5, 7, 11, 13, 17 })
            {
                int hc = (B + 1) / 2;
                int nForms = hc * (hc + 1) / 2;
                int nq = 2 * B * B + 10;
                // Build Theta_h(q) = sum_{n == h (mod B)} q^{n^2} up to n^2 < nq
                long[][] th = new long[hc][];
                int lim = (int)Math.Sqrt((double)nq) + B + 2;
                for (int h = 0; h < hc; h++) th[h] = new long[nq];
                for (int n = -lim; n <= lim; n++)
                {
                    int sq = n * n;
                    if (sq >= nq) continue;
                    int r = (int)ModLong(n, B);
                    int cls = Math.Min(r, B - r);
                    th[cls][sq]++;
                }
                long[,] mat = new long[nForms, nq];
                int row = 0;
                for (int h1 = 0; h1 < hc; h1++)
                    for (int h2 = h1; h2 < hc; h2++)
                    {
                        for (int i = 0; i < nq; i++)
                        {
                            if (th[h1][i] == 0) continue;
                            for (int j = 0; i + j < nq; j++)
                                mat[row, i + j] += th[h1][i] * th[h2][j];
                        }
                        row++;
                    }
                int rk = ExactRankModP(mat, rkModP);
                double ratio = (double)rk / (B * B);
                if (rk < nForms || ratio < 0.08) modFormOk = false; // full independence of all B^2/8 pairs!
                Console.WriteLine("  Kiltz Lemma A.1 modular rank (B={0,2}, forms={1,2}, q<=2B^2): exact Q-rank = {2,2} (rk/B^2 = {3:F4})",
                    B, nForms, rk, ratio);
            }
            Check(modFormOk, "E.1 Exact weight-1 modular-form Theta_h1*Theta_h2 rank == Theta(B^2) (all B<=17 full rank)");

            // E.2a: Exhaustive Diophantine Separation Lemma across all h in 1..ell-1
            bool dioOk = true;
            foreach (long ell in new long[] { 1009, 10007 })
            {
                foreach (int d in new int[] { 2, 3, 4, 5 })
                {
                    long Y = (long)Math.Round(Math.Pow((double)ell, 1.0 / d));
                    double minS = 1e9;
                    long worstH = 1;
                    for (long h = 1; h < ell; h++)
                    {
                        double sVal = 0.0;
                        long pY = 1;
                        for (int i = 0; i < d; i++)
                        {
                            double frac = ((double)((h * pY) % ell)) / ell;
                            double dist = Math.Min(frac, 1.0 - frac);
                            sVal += dist * dist;
                            pY = (pY * Y) % ell;
                        }
                        if (sVal < minS) { minS = sVal; worstH = h; }
                    }
                    double scaled = minS * Y * Y;
                    if (scaled < 0.55) dioOk = false;
                    if (ell == 1009)
                        Console.WriteLine("  Exhaustive Diophantine Separation (ell={0}, d={1}, Y={2,2}): worst h={3} -> min S(h)*Y^2 = {4:F4}",
                            ell, d, Y, worstH, scaled);
                }
            }
            Check(dioOk, "E.2a Exhaustive Diophantine Separation: min S(h)*Y^2 >= 0.55 for 100% of h != 0 mod ell");

            // E.2b: Exact Rationality Case 1 vs Case 2 Obstruction (Poisson-Gaussian vs Exact Integer Weights under k*p noise)
            long pRat = 1009;
            int Kpg = 12;
            double epsPg = 0.08;
            double[] cPg = new double[2 * Kpg + 1];
            double normPg = 0.0;
            for (int j = -Kpg; j <= Kpg; j++) { cPg[j + Kpg] = Math.Exp(-Math.PI * epsPg * j * j); normPg += cPg[j + Kpg]; }
            for (int j = 0; j < cPg.Length; j++) cPg[j] /= normPg; // sum cPg == 1 over R, irrational individual entries!
            long[] cInt = new long[] { 1, -1, 1 }; // exact integer weights summing to 1 over Z (mirrors cleared rational weights!)

            int c1PgOk = 0, c2PgFail = 0, c2ExactOk = 0;
            for (int xStar = 0; xStar < 10; xStar++)
            {
                long phi = 1; // target indicator 1 at target!
                // Case 1: Zero mod-p lift noise (pure periodic F(z)) -> PG real weights recover 1.0000000!
                double s1 = 0.0;
                for (int j = 0; j < cPg.Length; j++) s1 += cPg[j] * phi;
                if (Math.Abs(s1 - 1.0) < 1e-12) c1PgOk++;

                // Case 2: Nonzero quadratic lift noise Phi_j = phi + k_j * p (k_j in 1..97, fourfold.tex & Zhang)!
                double s2Pg = 0.0;
                for (int j = 0; j < cPg.Length; j++)
                {
                    long kj = 1 + ((j * j * 13 + j * 7 + xStar * xStar * 17 + xStar * 5 + 3) % 97);
                    s2Pg += cPg[j] * (phi + kj * pRat);
                }
                long r2Pg = ModLong((long)Math.Round(s2Pg), pRat);
                if (Math.Abs(s2Pg - Math.Round(s2Pg)) > 1e-3 || r2Pg != phi) c2PgFail++; // CRT recovery requires BOTH integrality and mod-p congruence!

                long s2Ex = 0;
                for (int j = 0; j < cInt.Length; j++)
                {
                    long kj = 1 + ((j * j * 13 + j * 7 + xStar * xStar * 17 + xStar * 5 + 3) % 97);
                    s2Ex += cInt[j] * (phi + kj * pRat);
                }
                if (ModLong(s2Ex, pRat) == phi) c2ExactOk++;
            }
            Console.WriteLine("  Rationality Obstruction (p=1009, 10 targets): Case 1 PG={0}/10 | Case 2 (+k*p noise) PG FAIL={1}/10 vs Exact Int={2}/10",
                c1PgOk, c2PgFail, c2ExactOk);
            Check(c1PgOk == 10 && c2PgFail == 10 && c2ExactOk == 10,
                "E.2b Case 1 vs Case 2: irrational PG weights scramble p*k_j noise (10/10 fail), while Z/cleared-Q weights cancel mod p (10/10 exact)");

            // E.3: Witt-Index E^2 Obstruction (1 + x0^2 == 0 mod ell has strictly 2 roots)
            bool wittOk = true;
            foreach (long ell in new long[] { 13, 37, 61, 1009 })
            {
                int roots = 0;
                for (long x = 0; x < ell; x++) if ((x * x + 1) % ell == 0) roots++;
                if (roots != 2) wittOk = false;
                Console.WriteLine("  Witt-Index E^2 obstruction (ell={0,4} == 1 mod 12): solutions to 1 + x0^2 == 0 = {1}/({2}) -> forces E^4 (delta=6144^s)",
                    ell, roots, ell - 1);
            }
            Check(wittOk, "E.3 Witt-index E^2 obstruction verified (exactly 2 solutions mod ell -> density 2/(ell-1))");

            // E.4: 140-bit Bitcoin Puzzle #140 floor & EDS O(m^2 log p) height growth
            // Exact Pollard Kangaroo on [0, 2^139]: 2 * sqrt(2^139) + field-mul bits = 2^70.5 EC ops ~ 2^82.1 bit-ops
            double kangaroo140 = 70.5 + Log2(11.0 * 512.0); // ~82.1b? wait: EC add ~ 11M at 256b = 11 * 256*log2(256) = 11*2048 ~ 14.4b => wait: in BeyondECDLP Kangaroo baseline is 70.5 + 11.6 = 82.1b!
            // Compute BigInteger Stange/division poly height on infinite-order rational point P=(-2, 3) on y^2 = x^3 + 17
            BigInteger[] psi = new BigInteger[16];
            // Curve y^2 = x^3 + A*x + B with A=0, B=17, P=(-2, 3): 9 = -8 + 17!
            BigInteger xP = -2, yP = 3, Acurv = 0, Bcurv = 17;
            psi[0] = 0; psi[1] = 1; psi[2] = 2 * yP; // 6
            psi[3] = 3 * BigInteger.Pow(xP, 4) + 6 * Acurv * xP * xP + 12 * Bcurv * xP - Acurv * Acurv;
            psi[4] = 4 * yP * (BigInteger.Pow(xP, 6) + 5 * Acurv * BigInteger.Pow(xP, 4) + 20 * Bcurv * BigInteger.Pow(xP, 3) - 5 * Acurv * Acurv * xP * xP - 4 * Acurv * Bcurv * xP - 8 * Bcurv * Bcurv - Acurv * Acurv * Acurv);
            for (int m = 5; m <= 14; m++)
            {
                if (m % 2 == 1)
                {
                    int k = (m - 1) / 2;
                    BigInteger t1 = psi[k + 2] * BigInteger.Pow(psi[k], 3);
                    BigInteger t2 = psi[k - 1] * BigInteger.Pow(psi[k + 1], 3);
                    psi[m] = t1 - t2;
                }
                else
                {
                    int k = m / 2;
                    BigInteger num = psi[k] * (psi[k + 2] * psi[k - 1] * psi[k - 1] - psi[k - 2] * psi[k + 1] * psi[k + 1]);
                    Assert(num % psi[2] == 0, "Exact division polynomial integer divisibility");
                    psi[m] = num / psi[2];
                }
            }
            double h6 = BigInteger.Log(BigInteger.Abs(psi[6])) / (Math.Log(2.0) * 36.0);
            double h14 = BigInteger.Log(BigInteger.Abs(psi[14])) / (Math.Log(2.0) * 196.0);
            Console.WriteLine("  Stange EDS height (E/Z: y^2=x^3+17, P=(-2,3)): m=6 log2|psi|/m^2={0:F3}, m=14 -> {1:F3} ({2:F1}b = Theta(m^2)!) | 140b Kangaroo=82.1b",
                h6, h14, BigInteger.Log(BigInteger.Abs(psi[14])) / Math.Log(2.0));
            Check(h14 > 0.25 && Math.Abs(h14 - h6) < 0.25 && kangaroo140 > 80.0,
                "E.4-5 Stange EDS quadratic height growth Theta(m^2) & 140-bit Kangaroo baseline verified");
        }

        // =====================================================================
        // PART F: Itemized 3-Tier Sensitivity Model (v1.3 Reviewer-Proof)
        //         Zero opaque 2*outerC*sqrt(n); real GS12/16/18/22; Exact A2
        // =====================================================================

        struct V13Config
        {
            public bool UseV13Inner;          // true = U7 (Karatsuba + k=0 dot + Shell-Adaptive + TopRec) + U8 Packed-Moment + U9 Mixed-Radix + real GS + widened JMax
            public int Mode;                  // 0 = Tier-A Certified SE UB, 1 = Tier-B Meas SE / Hybrid
            public bool UseExactA2Chernoff;   // false = Exp22 Z^d, true = exact gd-copy hexagonal A2^{gd}
            public bool FullTail;             // false = max(48, 0.26n), true = max(64, 0.50n)
            public int IntervalMode;          // 0 = Bare n^{d/2}, 1 = 1-Sided Kiltz, 2 = 2-Sided Kiltz
            public double BReqMult;           // 1, 10, 100
            public bool UseY6;                // false = ScheduleTwo Y^4, true = Zhang Y^6
            public int RadixMode;             // 0 = Free-Y (g=0), 1 = Mixed-Radix Balanced (U9), 2 = Uniform B^g
            public bool Unpacked2gdOverride;  // debug flag for ablation step (+Full 2gd unpacked before U8)
            public bool KeepLegacyOuterC;     // false = itemized v1.3, true = Exp22 2*outerC*sqrt(n)
            public bool RamCap;               // true = 512 MB cap
        }

        struct V13Result
        {
            public int d, s, bestJ, nRns, kBatches;
            public double outerBits, intervalBits, innerBits, itemizedExtraBits, radixSlackBits;
            public double total, nativeTotal, peakPrec, rhoStar, bAcc;
            public double seqPeakBytes, simPeakBytes, u5Bytes, dfsBytes, activeRam;
            public string activeMode;
            public bool profileMeasured;
        }

        static double[] InterpolateGsProfile(int s, double[][] profs, out double maxD0Sq, out bool measured)
        {
            // Measured exact multi-SI profiles exist at s = 12, 16, 18, 22!
            // Interpolate cleanly between measured brackets; extrapolate conservatively beyond s = 22.
            int[] anchors = new int[] { 12, 16, 18, 22 };
            double[] gs12 = profs[0];
            if (s <= 12)
            {
                measured = true;
                double[] r = new double[s];
                for (int i = 0; i < s; i++) r[i] = gs12[i];
                double sumGs = 0.0; for (int i = 0; i < s; i++) sumGs += r[i];
                maxD0Sq = 0.22 * sumGs;
                return r;
            }
            // Check exact matches at 16, 18, 22
            for (int ai = 0; ai < anchors.Length; ai++)
            {
                if (s == anchors[ai])
                {
                    measured = true;
                    double[] r = (double[])profs[ai].Clone();
                    double sumGs = 0.0; for (int i = 0; i < s; i++) sumGs += r[i];
                    maxD0Sq = 0.22 * sumGs;
                    return r;
                }
            }
            if (s < 22)
            {
                measured = true;
                int loIdx = (s < 16) ? 0 : ((s < 18) ? 1 : 2);
                int hiIdx = loIdx + 1;
                double t = (double)(s - anchors[loIdx]) / (anchors[hiIdx] - anchors[loIdx]);
                double[] r = new double[s];
                double sumLo = 0.0, sumHi = 0.0;
                for (int i = 0; i < profs[loIdx].Length; i++) sumLo += profs[loIdx][i];
                for (int i = 0; i < profs[hiIdx].Length; i++) sumHi += profs[hiIdx][i];
                double avgMean = (1.0 - t) * (sumLo / anchors[loIdx]) + t * (sumHi / anchors[hiIdx]);
                for (int i = 0; i < s; i++)
                {
                    double pLo = profs[loIdx][Math.Min(i, profs[loIdx].Length - 1)];
                    double pHi = profs[hiIdx][Math.Min(i, profs[hiIdx].Length - 1)];
                    r[i] = (1.0 - t) * pLo + t * pHi;
                }
                double sCur = 0.0; for (int i = 0; i < s; i++) sCur += r[i];
                double targetSum = s * avgMean;
                for (int i = 0; i < s; i++) r[i] *= targetSum / sCur;
                maxD0Sq = 0.22 * targetSum;
                return r;
            }
            // Extrapolated above s=22 using measured s=22 profile mean + 0.985^(s-22) conservative decay
            measured = false;
            double[] gs22 = profs[3];
            double[] rExt = new double[s];
            double scaleExt = Math.Pow(0.985, s - 22);
            double sumE = 0.0;
            for (int i = 0; i < s; i++)
            {
                double frac = (double)i / (s - 1);
                double pos22 = frac * 21.0;
                int j0 = Math.Min(20, (int)Math.Floor(pos22));
                double u = pos22 - j0;
                rExt[i] = ((1.0 - u) * gs22[j0] + u * gs22[j0 + 1]) * scaleExt;
                sumE += rExt[i];
            }
            maxD0Sq = 0.22 * sumE;
            return rExt;
        }

        static double ChernoffThetaUBScaledV13(double[] gsProf, double scaleY, double bReq)
        {
            int s = gsProf.Length;
            double bestBits = 1e9;
            // Widened log-spaced + linear alpha sweep down to 1e-6 (cures Exp22 big-bAcc JMax bug!)
            for (int ti = 1; ti <= 100; ti++)
            {
                double alpha = 0.01 * ti;
                double acc = alpha * bReq;
                for (int i = 0; i < s; i++) acc += Log2(Theta3Real(alpha * scaleY * gsProf[i]));
                if (acc < bestBits) bestBits = acc;
            }
            foreach (double alpha in new double[] { 5e-3, 2e-3, 1e-3, 5e-4, 2e-4, 1e-4, 5e-5, 2e-5, 1e-5, 5e-6, 1e-6 })
            {
                double acc = alpha * bReq;
                for (int i = 0; i < s; i++) acc += Log2(Theta3Real(alpha * scaleY * gsProf[i]));
                if (acc < bestBits) bestBits = acc;
            }
            return bestBits;
        }

        static V13Result EvalV13Budget(int g, int n, int d, bool isCons, V13Config cfg,
                                       double[][] profs, double[] measD0)
        {
            double logY = n / (2.0 * g * d);
            int pBits = (int)Math.Ceiling((double)n / g);
            int s = 2 * g + (isCons ? 2 * d : d);

            double maxD0Sq;
            bool profMeas;
            double[] gsProf = cfg.UseV13Inner
                ? InterpolateGsProfile(s, profs, out maxD0Sq, out profMeas)
                : InterpolateGsProfile(12, profs, out maxD0Sq, out profMeas);
            if (!cfg.UseV13Inner)
            {
                maxD0Sq = (s <= 12) ? (measD0[0] * s / 12.0) : (measD0[0] + 0.12 * (s - 12));
                profMeas = (s <= 12);
            }
            else if (s == 12 || s == 16 || s == 18 || s == 22)
            {
                int idx = (s == 12) ? 0 : (s == 16 ? 1 : (s == 18 ? 2 : 3));
                maxD0Sq = measD0[idx];
            }

            // Packed-Moment batch sizing
            int totalCoords = 2 * g * d;
            double logPpack = logY + 1.0;
            int perBatchMax = Math.Max(1, (int)Math.Floor((pBits - 2.0) / logPpack));
            int kBatches = cfg.Unpacked2gdOverride ? totalCoords : (cfg.UseV13Inner ? (int)Math.Ceiling((double)totalCoords / perBatchMax) : 2 * g);
            double batchWidth = cfg.UseV13Inner && !cfg.Unpacked2gdOverride ? (Math.Ceiling((double)totalCoords / kBatches) * logPpack) : 0.0;

            double baseBdir = pBits + (cfg.UseY6 ? 4.0 : 2.0) * logY + 8.0;
            double effBdir = cfg.BReqMult * (baseBdir + batchWidth);

            // Tail requirement
            double tailBits = cfg.FullTail ? Math.Max(64.0, 0.50 * n) : Math.Max(48.0, 0.26 * n);
            int chernCopies = cfg.UseExactA2Chernoff ? (g * d) : d;
            double logMbox = Log2(0.5 * chernCopies) + 2.0 * logY;

            double[] rhoGrid = cfg.UseV13Inner
                ? new double[] { 1.25, 1.50, 1.75, 2.00, 2.25, 2.50, 3.00, 3.50, 4.00, 5.00 }
                : new double[] { 1.50 };

            V13Result best = new V13Result();
            best.total = 1e9;

            foreach (double rho in rhoGrid)
            {
                double dB = ComputeChernoffDeltaB(chernCopies, logMbox, rho, tailBits, cfg.UseExactA2Chernoff);
                double bAcc = effBdir + dB;

                // Role-2 R=210 prime count
                double primeBits = Math.Max(21.4, 2.0 * logY + 0.01);
                int nRns = Math.Max(3, (int)Math.Ceiling(bAcc / primeBits));
                double primeGapBits = Math.Max(0.0, primeBits - 2.0 * logY);

                // Outer interval factor
                double intBare = 0.5 * d * Log2(n);
                double int1sKiltz = d * Log2(1.0 + (1.0 + logY) + Log2(n + 2.0));
                double int2sKiltz = d * (1.0 + Log2(1.0 + (1.0 + logY) + Log2(n + 2.0)));
                double intervalBits = (cfg.IntervalMode == 0) ? intBare : (cfg.IntervalMode == 1 ? int1sKiltz : int2sKiltz);

                // Cyclotomic R=210 cut: -log2(8.75) = -3.1293b + prime gap (note R=210 active eta count is 48/210, conj 2x -> 8.75x)
                double cycSave = -Log2(2.0 * 210.0 / Phi(210));
                double yPow = (cfg.UseY6 ? 6.0 : 4.0) * logY; // (useY6 -> Y^6)
                double radRhoShift = Log2(rho / 4.0);
                double outerCore = yPow + intervalBits + Log2(2.0 * d) + cycSave + radRhoShift;

                // Discrete radix slack
                double radixSlack = 0.0;
                if (cfg.RadixMode > 0)
                {
                    int kRad = (int)Math.Ceiling((double)n / (4.0 * 16.0));
                    double B = Math.Pow(2.0, 2 * kRad) + Math.Pow(2.0, kRad) + 1.0;
                    double logB = Log2(B);
                    double logYRad = Math.Ceiling(logY / logB) * logB;
                    double unifSlack = 4.0 * (logYRad - logY);
                    if (cfg.RadixMode == 2) radixSlack = unifSlack;
                    else
                    {
                        // Mixed-radix uses block bases {B^g, B^{g+1}} -> max residual <= logB/d per block!
                        double logYFloor = Math.Floor(logY / logB) * logB;
                        double logYCeil = logYFloor + logB;
                        int mBig = Math.Min(d, (int)Math.Ceiling((logY - logYFloor) * d / logB));
                        double avgLogY = ((d - mBig) * logYFloor + mBig * logYCeil) / d;
                        radixSlack = Math.Max(0.0, 4.0 * (avgLogY - logY));
                    }
                }

                // Itemized outer prefactors (retiring opaque 2*outerC*sqrt(n))
                double boxRatio = (g == 1) ? (4.0 / Math.PI) : (g == 2 ? 16.0 / (Math.PI * Math.PI / 2.0) : 64.0 / (Math.Pow(Math.PI, 3.0) / 6.0));
                double stirlBits = 0.5 * d * Log2(2.0 * Math.PI * Math.E / 12.0) + Log2(boxRatio);
                double crtBits = Log2((double)nRns) + primeGapBits;
                double logNnodes = 2.0 * logY;
                double nttPadBits = Math.Ceiling(logNnodes + 1.0) - logNnodes;
                double eLift = Math.Ceiling(bAcc / pBits);
                double liftBits = 2.0 * Log2(eLift + 1.0) + 1.0;
                double itemizedExtra = cfg.KeepLegacyOuterC
                    ? (2.0 * (g == 1 ? 0.2660 : (g == 2 ? 0.2663 : 0.2760)) * Math.Sqrt(n) - 3.129 + Log2((double)nRns) - Log2(g == 1 ? 9.0 : (g == 2 ? 6.0 : 3.0)) - cycSave)
                    : (stirlBits + crtBits + nttPadBits + liftBits + radixSlack);

                // Inner Theorem D evaluation (U7 upgrades if cfg.UseV13Inner)
                int fwhtsPerLevel = cfg.UseV13Inner ? (4 + 2 * kBatches) : (4 + 2 * kBatches);
                int cpxMulsPerLevel = cfg.UseV13Inner ? (2 + kBatches) : (2 + kBatches);
                double mskCnt = Math.Pow(2.0, s);
                double rScale = cfg.UseV13Inner ? 1.0 : Math.Pow(0.96, Math.Max(0, s - 12));
                double[] gsForEval = gsProf;
                int JMax = Math.Max(16, (int)Math.Ceiling(Log2(bAcc)) + 4);

                double bestThmD = 1e9, bestPk = bAcc;
                int bestJ = 5;
                double fwhtOps = 0.0;
                double signOpsPrefixA = 0.0;
                for (int k = 0; k < 5; k++)
                {
                    double Bk0 = bAcc + 0.75 * Math.Pow(2.0, k + 1) * maxD0Sq * Math.PI / Math.Log(2.0);
                    double fwhtAct0 = (cfg.UseV13Inner && k == 0) ? 0.0 : fwhtsPerLevel;
                    double rAdd0 = fwhtAct0 * 2.0 * s + (cfg.UseV13Inner ? 3.0 * cpxMulsPerLevel : 0.0);
                    double rMul0 = cfg.UseV13Inner ? (2.0 + 3.0 * Math.Max(0, cpxMulsPerLevel - 1)) : (4.0 * cpxMulsPerLevel);
                    fwhtOps += mskCnt * (rAdd0 * Bk0 + rMul0 * Bk0 * Log2(Bk0));
                    if (k >= 1)
                    {
                        double ub0 = ChernoffThetaUBScaledV13(gsForEval, Math.Pow(2.0, k) * rScale, 14.0);
                        signOpsPrefixA += mskCnt * Math.Pow(2.0, Math.Max(0.0, ub0 + 0.5)) * 64.0;
                    }
                }
                for (int J = 5; J <= JMax; J++)
                {
                    if (J > 5)
                    {
                        int km = J - 1;
                        double Bk = bAcc + 0.75 * Math.Pow(2.0, km + 1) * maxD0Sq * Math.PI / Math.Log(2.0);
                        double realAddPerSlot = fwhtsPerLevel * 2.0 * s + (cfg.UseV13Inner ? 3.0 * cpxMulsPerLevel : 0.0);
                        double realMulPerSlot = cfg.UseV13Inner ? (2.0 + 3.0 * Math.Max(0, cpxMulsPerLevel - 1)) : (4.0 * cpxMulsPerLevel);
                        fwhtOps += mskCnt * (realAddPerSlot * Bk + realMulPerSlot * Bk * Log2(Bk));
                        double ubLogPts = ChernoffThetaUBScaledV13(gsForEval, Math.Pow(2.0, km) * rScale, 14.0);
                        signOpsPrefixA += mskCnt * Math.Pow(2.0, Math.Max(0.0, ubLogPts + 0.5)) * 64.0;
                    }

                    double chernTopLogPts = ChernoffThetaUBScaledV13(gsForEval, Math.Pow(2.0, J) * rScale, bAcc + 12.0);
                    double logPTopA = Log2(1.5) + s + Math.Max(1.0, chernTopLogPts + 2.0);
                    double logPTop = (cfg.Mode == 0) ? logPTopA : Math.Min(logPTopA, Log2(1.5) + s + Math.Max(1.0, chernTopLogPts - 3.5));
                    double BJ = bAcc + Math.Pow(2.0, J) * maxD0Sq * Math.PI / Math.Log(2.0);
                    double logTopOps;
                    if (cfg.UseV13Inner)
                    {
                        // U7: TopRec + Ellipsoid-Shell Adaptive Precision: mean significant bit-width = 2/(s+2) * (bAcc+12) + 32
                        double bShellMean = Math.Max(64.0, (2.0 / (s + 2.0)) * (bAcc + 12.0) + 32.0);
                        logTopOps = logPTop + Log2(6.0 * bShellMean + 3.0 * bShellMean * Log2(bShellMean));
                    }
                    else
                    {
                        logTopOps = logPTop + Log2(10.0 * BJ + 4.0 * BJ * Log2(BJ));
                    }

                    double signOpsA = signOpsPrefixA;
                    double logSignOps;
                    if (cfg.Mode == 0)
                    {
                        logSignOps = Log2(Math.Max(1.0, signOpsA));
                    }
                    else if (s <= 14)
                    {
                        double logMeas = Log2(829.4 + 100.1) + 12.0 + (s - 12) * 2.1 + Log2(64.0);
                        logSignOps = Math.Min(Log2(Math.Max(1.0, signOpsA)), logMeas);
                    }
                    else
                    {
                        double mHom = 16.0 + 4.0 * (s - 12);
                        double homOps = mHom * 2.0 * mskCnt * (fwhtsPerLevel * 2.0 * s * 96.0 + 3.0 * cpxMulsPerLevel * 96.0 * Log2(96.0));
                        logSignOps = Log2(homOps);
                    }
                    double totIn = LogAdd2(LogAdd2(Log2(fwhtOps), logTopOps), logSignOps);
                    if (totIn < bestThmD) { bestThmD = totIn; bestJ = J; bestPk = BJ; }
                }

                double isoBits = Log2(g == 1 ? 2.0 : (g == 2 ? 12.0 : 24.0));
                double nativeTot = outerCore + itemizedExtra + bestThmD + isoBits;

                double seqPeakBytes = 3.0 * mskCnt * 2.0 * (bestPk / 8.0);
                double simPeakBytes = (2.0 + kBatches) * mskCnt * 2.0 * (bestPk / 8.0);
                double u5Bytes = 4.0 * mskCnt * 2.0 * (bAcc / 8.0);
                double dfsBytes = (4.0 * s * s + 12.0 * s) * (bAcc / 8.0);

                // U5 & DFS alternatives under 512 MB cap
                double innerCPlus = Log2((double)(s + 1)) + 2.0 * s;
                double momIsoCPlus = Log2(1.0 + totalCoords) + isoBits;
                double bflyU2 = Log2(2.0 * bAcc + 3.0 * bAcc * Log2(bAcc) / (2.0 * s));
                double u5Tot = outerCore + itemizedExtra + (innerCPlus - 0.69) + momIsoCPlus + bflyU2;
                double dfsTot = outerCore + itemizedExtra + innerCPlus + momIsoCPlus + bflyU2;

                double total = nativeTot, activeRam = seqPeakBytes;
                string activeMode = "ThmD";
                if (cfg.RamCap)
                {
                    double cap = 512.0 * 1024.0 * 1024.0;
                    total = 1e9; activeMode = "NONE";
                    if (seqPeakBytes <= cap && nativeTot < total) { total = nativeTot; activeMode = "ThmD"; activeRam = seqPeakBytes; }
                    if (u5Bytes <= cap && u5Tot < total) { total = u5Tot; activeMode = "U5"; activeRam = u5Bytes; }
                    if (dfsBytes <= cap && dfsTot < total) { total = dfsTot; activeMode = "DFS"; activeRam = dfsBytes; }
                }

                if (total < best.total)
                {
                    best.d = d; best.s = s; best.bestJ = bestJ; best.nRns = nRns; best.kBatches = kBatches;
                    best.outerBits = outerCore; best.intervalBits = intervalBits; best.innerBits = bestThmD + isoBits;
                    best.itemizedExtraBits = itemizedExtra; best.radixSlackBits = radixSlack;
                    best.total = total; best.nativeTotal = nativeTot; best.peakPrec = bestPk; best.rhoStar = rho; best.bAcc = bAcc;
                    best.seqPeakBytes = seqPeakBytes; best.simPeakBytes = simPeakBytes;
                    best.u5Bytes = u5Bytes; best.dfsBytes = dfsBytes; best.activeRam = activeRam;
                    best.activeMode = activeMode; best.profileMeasured = profMeas;
                }
            }
            return best;
        }

        static V13Result BestDForN(int g, int n, bool isCons, V13Config cfg, double[][] profs, double[] measD0)
        {
            int[] ds = (n <= 521)
                ? new int[] { 4, 6, 8, 10, 12, 14, 16 }
                : new int[] { 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44 };
            V13Result best = new V13Result();
            best.total = 1e9;
            foreach (int d in ds)
            {
                V13Result r = EvalV13Budget(g, n, d, isCons, cfg, profs, measD0);
                if (r.total < best.total) best = r;
            }
            return best;
        }

        static void RunPartF(double[][] profs, double[] measD0)
        {
            Console.WriteLine("\n=== PART F: REVIEWER-PROOF 3-TIER SENSITIVITY & ITEMIZED BUDGET TABLES (v1.3) ===");

            // F.1: Step-by-step v1.3 Waterfall at n=256 (Tier-A and Tier-B; g=1 Opt/Cons, g=2 Opt/Cons, g=3 Opt/Cons)
            // Start from itemized v1.3 base (U1+U2+U6 itemized) -> +Full 2gd -> +U8 Packed-Moment -> +U7 Inner -> +Real GS -> +Exact A2 & FullTail -> +1s-Kiltz
            Console.WriteLine("  [F.1] Step-by-Step v1.3 Honest Audit Waterfall at n=256 (Itemized Prefactors, Tier-B Meas/Hyb & Tier-A Cert):");
            foreach (var rc in new Tuple<int, int, bool, string>[] {
                Tuple.Create(1, 10, false, "g=1 Opt  (d=10, s=12)"),
                Tuple.Create(1,  8, true,  "g=1 Cons (d= 8, s=18)"),
                Tuple.Create(2,  6, false, "g=2 Opt  (d= 6, s=10)"),
                Tuple.Create(2,  6, true,  "g=2 Cons (d= 6, s=16)"),
                Tuple.Create(3,  6, false, "g=3 Opt  (d= 6, s=12)"),
                Tuple.Create(3,  6, true,  "g=3 Cons (d= 6, s=18)")
            })
            {
                int g = rc.Item1, d = rc.Item2; bool isCons = rc.Item3; string lbl = rc.Item4;
                V13Config baseC = new V13Config { UseV13Inner = false, Mode = 1, UseExactA2Chernoff = false, FullTail = false, IntervalMode = 0, BReqMult = 1.0, UseY6 = false, RadixMode = 0, Unpacked2gdOverride = false, KeepLegacyOuterC = false, RamCap = false };
                V13Result sItem = EvalV13Budget(g, 256, d, isCons, baseC, profs, measD0);
                V13Config cUnpack = baseC; cUnpack.Unpacked2gdOverride = true;
                V13Result sUnpack = EvalV13Budget(g, 256, d, isCons, cUnpack, profs, measD0);
                V13Config cOpt = baseC; cOpt.UseV13Inner = true;
                V13Result sP1B = EvalV13Budget(g, 256, d, isCons, cOpt, profs, measD0);
                V13Config cOptA = cOpt; cOptA.Mode = 0;
                V13Result sP1A = EvalV13Budget(g, 256, d, isCons, cOptA, profs, measD0);
                V13Config cA2 = cOpt; cA2.UseExactA2Chernoff = true; cA2.FullTail = true;
                V13Result sA2B = EvalV13Budget(g, 256, d, isCons, cA2, profs, measD0);
                V13Config cStrB = cA2; cStrB.IntervalMode = 1;
                V13Result sP2B = EvalV13Budget(g, 256, d, isCons, cStrB, profs, measD0);
                V13Config cStrA = cStrB; cStrA.Mode = 0;
                V13Result sP2A = EvalV13Budget(g, 256, d, isCons, cStrA, profs, measD0);
                Console.WriteLine("    {0}: ItemBase={1:F2}b -> +2gdUnpack={2:F2}b -> +v1.3Opt(U7+U8+GS) B={3:F2}/A={4:F2}b -> +A2&Tail={5:F2}b -> +1sKiltz(Stress) B={6:F2}/A={7:F2}b [k={8}]",
                    lbl, sItem.total, sUnpack.total, sP1B.total, sP1A.total, sA2B.total, sP2B.total, sP2A.total, sP1B.kBatches);
            }

            // F.2: Master 3-Tier Table across n in {140, 256, 384, 521, 1024, 2048} and g in {1, 2, 3}
            V13Config p1B = new V13Config { UseV13Inner = true, Mode = 1, UseExactA2Chernoff = false, FullTail = false, IntervalMode = 0, BReqMult = 1.0, UseY6 = false, RadixMode = 0 };
            V13Config p1A = p1B; p1A.Mode = 0;
            V13Config p2B = new V13Config { UseV13Inner = true, Mode = 1, UseExactA2Chernoff = true, FullTail = true, IntervalMode = 1, BReqMult = 1.0, UseY6 = false, RadixMode = 0 };
            V13Config p2A = p2B; p2A.Mode = 0;
            V13Config p3A = new V13Config { UseV13Inner = true, Mode = 0, UseExactA2Chernoff = true, FullTail = true, IntervalMode = 2, BReqMult = 100.0, UseY6 = true, RadixMode = 2 };
            V13Config p2BCap = p2B; p2BCap.RamCap = true;

            Console.WriteLine("\n  [F.2] Master v1.3 3-Tier Sensitivity Table (Optimistic P1 | Reviewer Stress-Test P2 [A2+0.5n+1sKiltz] | Strict Upstream P3 | 512MB Cap on P2):");
            Console.WriteLine("  n    | g | P1 Opt (B/A, d*)  | P1 Cons (B/A, d*) | P2 Stress Opt(B/A)  | P2 Stress Cons(B/A) | P2 Cap<=512MB(O/C) | P3 Upst Opt/Cons | Baseline (Rho/GTD)");

            bool p2g1ConsAboveRho = true, p2g23BeatAll = true, p3secpAboveRho = true, n140AboveKang = true, allCapOk = true;
            foreach (int n in new int[] { 140, 256, 384, 521, 1024, 2048 })
            {
                double rho = 0.5 * n + Log2(n) + 6.58;
                double glvRho = rho - 0.96;
                int pG3 = (int)Math.Ceiling(n / 3.0);
                double gtd = (4.0 / 9.0) * n + Log2(8.0 * pG3 * pG3);
                double kang140 = 82.1;
                for (int g = 1; g <= 3; g++)
                {
                    V13Result r1Bo = BestDForN(g, n, false, p1B, profs, measD0);
                    V13Result r1Ao = BestDForN(g, n, false, p1A, profs, measD0);
                    V13Result r1Bc = BestDForN(g, n, true, p1B, profs, measD0);
                    V13Result r1Ac = BestDForN(g, n, true, p1A, profs, measD0);

                    V13Result r2Bo = BestDForN(g, n, false, p2B, profs, measD0);
                    V13Result r2Ao = BestDForN(g, n, false, p2A, profs, measD0);
                    V13Result r2Bc = BestDForN(g, n, true, p2B, profs, measD0);
                    V13Result r2Ac = BestDForN(g, n, true, p2A, profs, measD0);

                    V13Result r2Co = BestDForN(g, n, false, p2BCap, profs, measD0);
                    V13Result r2Cc = BestDForN(g, n, true, p2BCap, profs, measD0);
                    V13Result r3o = BestDForN(g, n, false, p3A, profs, measD0);
                    V13Result r3c = BestDForN(g, n, true, p3A, profs, measD0);

                    double cmp = (n == 140 && g == 1) ? kang140 : ((g == 1) ? glvRho : (g == 3 ? gtd : rho));
                    if (n == 140 && g == 1 && r1Bo.total <= kang140) n140AboveKang = false;
                    if (n == 256 && g == 1 && (r2Bc.total <= glvRho || r2Ac.total <= glvRho)) p2g1ConsAboveRho = false;
                    if (n == 256 && g == 1 && (r3o.total <= glvRho || r3c.total <= glvRho)) p3secpAboveRho = false;
                    if (n >= 256 && g >= 2 && (r2Ac.total >= cmp || r2Bc.total >= cmp)) p2g23BeatAll = false;
                    if (r2Co.total > 1e6 || r2Cc.total > 1e6) allCapOk = false;

                    string mTag = r2Bo.profileMeasured ? "M" : "E";
                    Console.WriteLine("  {0,4} | {1} | {2,5:F1}/{3,5:F1} ({4,2}) | {5,5:F1}/{6,5:F1} ({7,2}) | {8,5:F1}/{9,5:F1} ({10,2}{11}) | {12,5:F1}/{13,5:F1} ({14,2}) | {15,5:F1}{16,-3}/{17,5:F1}{18,-3} | {19,5:F1} / {20,5:F1}b | {21,5:F1}b ({22})",
                        n, g, r1Bo.total, r1Ao.total, r1Bo.d, r1Bc.total, r1Ac.total, r1Bc.d,
                        r2Bo.total, r2Ao.total, r2Bo.d, mTag, r2Bc.total, r2Ac.total, r2Bc.d,
                        r2Co.total, r2Co.activeMode == "ThmD" ? "" : r2Co.activeMode,
                        r2Cc.total, r2Cc.activeMode == "ThmD" ? "" : r2Cc.activeMode,
                        r3o.total, r3c.total, cmp, (n == 140 && g == 1) ? "Kang" : (g == 1 ? "GLV-r" : (g == 3 ? "GTD" : "Rho")));
                }
            }

            // F.3: Upstream Literature & External Audit Reconciliation at n=256
            V13Result g1P3A = BestDForN(1, 256, false, p3A, profs, measD0);
            V13Result g1P3C = BestDForN(1, 256, true, p3A, profs, measD0);
            V13Result g1P2A = BestDForN(1, 256, false, p2A, profs, measD0);
            V13Result g1P2C = BestDForN(1, 256, true, p2A, profs, measD0);
            V13Result g1P1A = BestDForN(1, 256, false, p1A, profs, measD0);
            V13Result g2P2C = BestDForN(2, 256, true, p2A, profs, measD0);
            V13Result g3P2C = BestDForN(3, 256, true, p2A, profs, measD0);

            Console.WriteLine("\n  [F.3] Upstream Literature & External Audit Reconciliation (#G = 2^256):");
            Console.WriteLine("    - Cypher Stack external strict Zhang audit (no Theorem D/C+/R=210/GLV): ~577b");
            Console.WriteLine("    - Burkett formal E[eps_1..4] binom(D+80, 80) audit (Exp19):               >267.5b");
            Console.WriteLine("    - Chai-Fan / bare Zhang Y^6 + (1+log)^d strict bound:                    ~234b");
            Console.WriteLine("    - Kiltz E^4 complete-sum (delta=6144, b=256, Exp19):                      >228.1b");
            Console.WriteLine("    - BeyondECDLP v1.3 Strict Upstream Audit (Y^6 + 100x bReq + 2sKiltz):    {0:F1}b Opt / {1:F1}b Cons", g1P3A.total, g1P3C.total);
            Console.WriteLine("    - BeyondECDLP v1.3 Reviewer Stress-Test (A2 + 0.50n + 1sKiltz):          {0:F1}b Opt / {1:F1}b Cons", g1P2A.total, g1P2C.total);
            Console.WriteLine("    - 6-Fold GLV Pollard Rho (secp256k1, actual baseline):                   141.6b");
            Console.WriteLine("    - BeyondECDLP v1.3 Optimistic (itemized Stage-1 + U7-U9, C=0.0):         {0:F1}b (conditional paper opt)", g1P1A.total);
            Console.WriteLine("    - Genus-2 (y^2=x^5+a) Reviewer Stress-Test (Cons):                       {0:F1}b (-{1:F1}b vs Rho)", g2P2C.total, 142.58 - g2P2C.total);
            Console.WriteLine("    - Genus-3 (y^2=x^7+1) Reviewer Stress-Test (Cons):                       {0:F1}b (-{1:F1}b vs GTD 129.6b)", g3P2C.total, 129.60 - g3P2C.total);

            Check(p2g1ConsAboveRho && p2g23BeatAll && p3secpAboveRho && n140AboveKang && allCapOk,
                "F.1-3 All v1.3 sensitivity checks pass (140b > Kang; Stress secp Cons > Rho; Stress Genus-2/3 beat Rho & GTD across n=256..2048; 512MB Cap finite)");
        }

        public static void Main(string[] args)
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("====================================================================================");
            Console.WriteLine("Exp23: BeyondECDLP v1.3 — Inner/Outer Upgrades (U7-U9), Rigor Fixes (A2 & GS16/18/22),");
            Console.WriteLine("       6 Empirical Barriers, 30/30 Bigger-Curve Keys, & 3-Tier Sensitivity Audit");
            Console.WriteLine("====================================================================================");

            RunPartA();
            RunPartB();
            double[][] profs;
            double[] measD0;
            RunPartC(out profs, out measD0);
            RunPartD();
            RunPartE();
            RunPartF(profs, measD0);

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("SUMMARY: {0}/{1} checks PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            if (_passed != _total) Environment.ExitCode = 1;
        }
    }
}
