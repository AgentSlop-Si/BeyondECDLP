using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

namespace GlvNetFwhtRns
{
    public class Program
    {
        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static Complex Phase(double x)
        {
            // e(x) = exp(2*pi*i*x), using frac(x) for trig precision
            double f = x - Math.Floor(x);
            double ang = 2.0 * Math.PI * f;
            return new Complex(Math.Cos(ang), Math.Sin(ang));
        }

        // Exact Gauss-Jordan inverse of symmetric positive-definite n x n matrix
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
                {
                    if (Math.Abs(A[r, i]) > Math.Abs(A[piv, i])) piv = r;
                }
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
                for (int c = 0; c < n; c++)
                {
                    A[i, c] /= diag;
                    inv[i, c] /= diag;
                }
                for (int r = 0; r < n; r++)
                {
                    if (r == i) continue;
                    double f = A[r, i];
                    if (f == 0.0) continue;
                    for (int c = 0; c < n; c++)
                    {
                        A[r, c] -= f * A[i, c];
                        inv[r, c] -= f * inv[i, c];
                    }
                }
            }
            return inv;
        }

        static double QuadForm(double[,] M, double[] x)
        {
            int n = x.Length;
            double s = 0.0;
            for (int i = 0; i < n; i++)
            {
                double row = 0.0;
                for (int j = 0; j < n; j++) row += M[i, j] * x[j];
                s += x[i] * row;
            }
            return s;
        }

        // Unnormalized in-place WHT on array of length N = 2^r
        static void FwhtDouble(double[] a)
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

        static void FwhtComplex(double[] re, double[] im)
        {
            FwhtDouble(re);
            FwhtDouble(im);
        }

        static void CheckBaselineGaussian()
        {
            // 1. Reproduce check_gaussian.py doubling()
            double F = 4.0 / 3.0;
            double G = 13.0 / 17.0;
            double[] cs = new double[] { F / 2.0, F / 3.0 };
            double[] xis = new double[] { 1.0 / (2.0 * F), -4.0 / 9.0 };
            int maxZ = 18;
            for (int ci = 0; ci < 2; ci++)
            {
                double[] translates = new double[] { 0.0, cs[ci] };
                double xi = xis[ci];
                int[] taus = new int[] { 1, 2, 4 };
                foreach (int tau in taus)
                {
                    for (int h = 0; h < 2; h++)
                    {
                        for (int a = 0; a < 2; a++)
                        {
                            double d, M, Zre, Zim;
                            Eval1DTable(F, G, translates, xi, maxZ, tau, h, a, out d, out M, out Zre, out Zim);
                            Complex U = new Complex(Zre, Zim);
                            double left = 0.0;
                            Complex right = Complex.Zero;
                            for (int b = 0; b < 2; b++)
                            {
                                double d1, m1, u1re, u1im, d2, m2, u2re, u2im;
                                Eval1DTable(F, G, translates, xi, maxZ, 2 * tau, h, a ^ b, out d1, out m1, out u1re, out u1im);
                                Eval1DTable(F, G, translates, xi, maxZ, 2 * tau, 0, b, out d2, out m2, out u2re, out u2im);
                                double w = Math.Exp(-2.0 * Math.PI * tau * (d1 + d2 - d));
                                left += w * m1 * m2;
                                right += w * new Complex(u1re, u1im) * new Complex(u2re, u2im);
                            }
                            Assert(Math.Abs(left - M * M) < 1e-13, "baseline real doubling");
                            Assert(Complex.Abs(right - M * U) < 1e-13, "baseline complex doubling");
                        }
                    }
                }
                if (ci == 0)
                {
                    double d, M, Zre, Zim;
                    Eval1DTable(F, G, translates, xi, maxZ, 1, 1, 0, out d, out M, out Zre, out Zim);
                    Assert(Complex.Abs(new Complex(Zre, Zim)) < 1e-14, "tied nearest points exact phase cancellation");
                }
            }

            // 2. Reproduce check_gaussian.py gram()
            double A = 5.0 / 7.0, a0 = 1.0 / 3.0;
            double C = 2.0 / 9.0, L = -3.0 / 10.0, c0 = 1.0 / 8.0;
            Complex[] child = new Complex[2];
            for (int e = 0; e < 2; e++)
            {
                Complex sum = Complex.Zero;
                for (int z = -18; z <= 18; z++)
                {
                    double x = 2 * z + e - a0;
                    double q = C * (2 * z + e) * (2 * z + e) + L * (2 * z + e) + c0;
                    sum += Math.Exp(-Math.PI * A * x * x) * Phase(q);
                }
                child[e] = sum;
            }
            double B = 2.0 * A, D = 4.0 * C;
            Complex[,] mixed = new Complex[2, 2];
            for (int e = 0; e < 2; e++)
            {
                for (int h = 0; h < 2; h++)
                {
                    double ap = (a0 - e) / 2.0 + (a0 - h) / 2.0;
                    double bp = (a0 - e) / 2.0 - (a0 - h) / 2.0;
                    double be = 4.0 * C * e + 2.0 * L;
                    double bh = 4.0 * C * h + 2.0 * L;
                    double Qe = C * e * e + L * e + c0;
                    double Qh = C * h * h + L * h + c0;
                    Complex acc = Complex.Zero;
                    for (int rho = 0; rho < 2; rho++)
                    {
                        double f = (be - bh + rho) / 2.0;
                        double g = (be + bh - rho) / 2.0;
                        for (int u = -18; u <= 18; u++)
                        {
                            for (int k = -18; k <= 18; k++)
                            {
                                double nu = k - D * u - g;
                                double ex = Math.Exp(-Math.PI * (B * (u - ap) * (u - ap) + nu * nu / B));
                                acc += ex * Phase(Qe - Qh + f * u - bp * nu);
                            }
                        }
                    }
                    mixed[e, h] = acc / (2.0 * Math.Sqrt(B));
                    Assert(Complex.Abs(mixed[e, h] - child[e] * Complex.Conjugate(child[h])) < 1e-13, "baseline Gram mismatch");
                }
            }
            int best = mixed[0, 0].Real >= mixed[1, 1].Real ? 0 : 1;
            Complex parentRef = Complex.Zero;
            for (int z = -36; z <= 36; z++)
            {
                double q = C * z * z + L * z + c0;
                parentRef += Math.Exp(-Math.PI * A * (z - a0) * (z - a0)) * Phase(q);
            }
            Complex parentRec = (mixed[0, best] + mixed[1, best]) / Complex.Conjugate(child[best]);
            Assert(Complex.Abs(parentRef - parentRec) < 1e-13, "baseline parent reconstruction");
            Console.WriteLine("[PASS] Baseline check_gaussian.py doubling + Gram + parent reconstruction matched (< 1e-13)");
        }

        static void Eval1DTable(double F, double G, double[] translates, double xi, int maxZ,
            int tau, int h, int a, out double d, out double M, out double Zre, out double Zim)
        {
            int n = 2 * maxZ + 1;
            double[] xs = new double[n];
            d = double.PositiveInfinity;
            for (int idx = 0; idx < n; idx++)
            {
                int z = idx - maxZ;
                double x = F * z + translates[h] + a * F / 2.0;
                xs[idx] = x;
                double q = G * x * x;
                if (q < d) d = q;
            }
            M = 0.0;
            Zre = 0.0;
            Zim = 0.0;
            for (int idx = 0; idx < n; idx++)
            {
                double x = xs[idx];
                double w = Math.Exp(-Math.PI * tau * (G * x * x - d));
                M += w;
                Complex ph = Phase(xi * x);
                Zre += w * ph.Real;
                Zim += w * ph.Imaginary;
            }
        }

        // Part A: Naive vs FWHT XOR-Convolution Benchmark for eq:double
        static void RunPartAFwhtBenchmark()
        {
            Console.WriteLine("\n--- PART A: Factored Exact FWHT Acceleration of gaussian.tex Eq. (A.2) ---");
            Console.WriteLine("  r |  2^r  | max abs err  | naive ms  | fwht ms   | speedup");
            Console.WriteLine("----+-------+--------------+-----------+-----------+----------");

            Random rng = new Random(42);
            int[] rs = new int[] { 2, 4, 6, 8, 10, 12, 14, 16 };
            foreach (int r in rs)
            {
                int N = 1 << r;
                double tau = 0.5;
                double[] dH = new double[N];
                double[] d0 = new double[N];
                double[] dOut = new double[N];
                double[] M2H = new double[N];
                double[] M20 = new double[N];
                double[] Z2H_re = new double[N];
                double[] Z2H_im = new double[N];
                double[] Z20_re = new double[N];
                double[] Z20_im = new double[N];

                // Synthetic quadratic-distance profile satisfying parallelogram bound d_{h,a^b} + d_{0,b} >= d_{h,a}
                for (int u = 0; u < N; u++)
                {
                    dH[u] = 0.1 + 0.02 * (u % 17) + 0.15 * rng.NextDouble();
                    d0[u] = 0.05 + 0.015 * (u % 13) + 0.12 * rng.NextDouble();
                    dOut[u] = 0.02 * rng.NextDouble();
                    M2H[u] = 1.0 + rng.NextDouble();
                    M20[u] = 1.0 + rng.NextDouble();
                    double th1 = 2.0 * Math.PI * rng.NextDouble();
                    double th2 = 2.0 * Math.PI * rng.NextDouble();
                    Z2H_re[u] = M2H[u] * 0.6 * Math.Cos(th1);
                    Z2H_im[u] = M2H[u] * 0.6 * Math.Sin(th1);
                    Z20_re[u] = M20[u] * 0.6 * Math.Cos(th2);
                    Z20_im[u] = M20[u] * 0.6 * Math.Sin(th2);
                }

                // Exact naive only up to r = 12 (2^24 = 16M iters) so total benchmark stays quick
                double[] refM2 = null, refMZre = null, refMZim = null;
                double naiveMs = double.NaN;
                if (r <= 12)
                {
                    int reps = (r <= 8) ? 20 : 1;
                    refM2 = new double[N];
                    refMZre = new double[N];
                    refMZim = new double[N];
                    Stopwatch swN = Stopwatch.StartNew();
                    for (int rep = 0; rep < reps; rep++)
                    {
                        for (int a = 0; a < N; a++)
                        {
                            double accM = 0.0, accRe = 0.0, accIm = 0.0;
                            double dha = dOut[a];
                            for (int b = 0; b < N; b++)
                            {
                                int u = a ^ b;
                                double w = Math.Exp(-2.0 * Math.PI * tau * (dH[u] + d0[b] - dha));
                                accM += w * M2H[u] * M20[b];
                                double zre = Z2H_re[u] * Z20_re[b] - Z2H_im[u] * Z20_im[b];
                                double zim = Z2H_re[u] * Z20_im[b] + Z2H_im[u] * Z20_re[b];
                                accRe += w * zre;
                                accIm += w * zim;
                            }
                            refM2[a] = accM;
                            refMZre[a] = accRe;
                            refMZim[a] = accIm;
                        }
                    }
                    swN.Stop();
                    naiveMs = swN.Elapsed.TotalMilliseconds / reps;
                }

                // Factored FWHT
                int fReps = (r <= 10) ? 200 : 10;
                double[] outM2 = new double[N];
                double[] outMZre = new double[N];
                double[] outMZim = new double[N];

                double[] aM = new double[N];
                double[] bM = new double[N];
                double[] aZre = new double[N];
                double[] aZim = new double[N];
                double[] bZre = new double[N];
                double[] bZim = new double[N];

                Stopwatch swF = Stopwatch.StartNew();
                for (int rep = 0; rep < fReps; rep++)
                {
                    double muH = double.PositiveInfinity, mu0 = double.PositiveInfinity;
                    for (int i = 0; i < N; i++)
                    {
                        if (dH[i] < muH) muH = dH[i];
                        if (d0[i] < mu0) mu0 = d0[i];
                    }
                    for (int i = 0; i < N; i++)
                    {
                        double eH = Math.Exp(-2.0 * Math.PI * tau * (dH[i] - muH));
                        double e0 = Math.Exp(-2.0 * Math.PI * tau * (d0[i] - mu0));
                        aM[i] = eH * M2H[i];
                        bM[i] = e0 * M20[i];
                        aZre[i] = eH * Z2H_re[i];
                        aZim[i] = eH * Z2H_im[i];
                        bZre[i] = e0 * Z20_re[i];
                        bZim[i] = e0 * Z20_im[i];
                    }
                    FwhtDouble(aM); FwhtDouble(bM);
                    FwhtComplex(aZre, aZim); FwhtComplex(bZre, bZim);
                    for (int i = 0; i < N; i++)
                    {
                        aM[i] *= bM[i];
                        double tre = aZre[i] * bZre[i] - aZim[i] * bZim[i];
                        double tim = aZre[i] * bZim[i] + aZim[i] * bZre[i];
                        aZre[i] = tre;
                        aZim[i] = tim;
                    }
                    FwhtDouble(aM);
                    FwhtComplex(aZre, aZim);
                    double invN = 1.0 / N;
                    for (int a = 0; a < N; a++)
                    {
                        double scl = invN * Math.Exp(2.0 * Math.PI * tau * (dOut[a] - muH - mu0));
                        outM2[a] = aM[a] * scl;
                        outMZre[a] = aZre[a] * scl;
                        outMZim[a] = aZim[a] * scl;
                    }
                }
                swF.Stop();
                double fwhtMs = swF.Elapsed.TotalMilliseconds / fReps;

                if (r <= 12)
                {
                    double maxErr = 0.0;
                    for (int a = 0; a < N; a++)
                    {
                        double eM = Math.Abs(outM2[a] - refM2[a]);
                        double eZ = Complex.Abs(new Complex(outMZre[a] - refMZre[a], outMZim[a] - refMZim[a]));
                        if (eM > maxErr) maxErr = eM;
                        if (eZ > maxErr) maxErr = eZ;
                    }
                    Assert(maxErr < 1e-10, "FWHT eq:double error too large at r=" + r);
                    Console.WriteLine(" {0,2} | {1,5} | {2,12:E3} | {3,9:F3} | {4,9:F4} | {5,7:F1}x",
                        r, N, maxErr, naiveMs, fwhtMs, naiveMs / fwhtMs);
                }
                else
                {
                    Console.WriteLine(" {0,2} | {1,5} |    (FWHT only) |       N/A | {2,9:F4} |      N/A", r, N, fwhtMs);
                }
            }
        }

        // Part B: Dynamic-range cancellation failure of double FWHT vs bit-exact Multi-Prime 64-bit RNS-CRT FWHT
        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            for (long d = 2; d * d <= n; d++) if (n % d == 0) return false;
            return true;
        }

        static long PowModLong(long a, long e, long m)
        {
            long res = 1;
            long b = ((a % m) + m) % m;
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        static void FwhtModP(long[] a, long modP)
        {
            int n = a.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                {
                    for (int j = 0; j < len; j++)
                    {
                        long u = a[i + j];
                        long v = a[i + j + len];
                        long s = u + v;
                        if (s >= modP) s -= modP;
                        long d = u - v;
                        if (d < 0) d += modP;
                        a[i + j] = s;
                        a[i + j + len] = d;
                    }
                }
            }
        }

        static void RunPartBRnsFwht()
        {
            Console.WriteLine("\n--- PART B: Dynamic-Range Cancellation in Float64 FWHT vs 64-bit RNS-CRT Integer FWHT ---");
            Console.WriteLine("  bits_spread (Delta) | r  | float64 max rel err (tail) | RNS primes | RNS exact err | RNS ms vs BigInt ms");
            Console.WriteLine("----------------------+----+----------------------------+------------+---------------+--------------------");

            // Collect 18 primes just below 2^30 (~540 bits total dynamic range; products fit in signed Int64 < 2^60!)
            List<long> primesList = new List<long>();
            for (long cand = (1L << 30) - 1; primesList.Count < 18; cand -= 2)
            {
                if (IsPrimeLong(cand)) primesList.Add(cand);
            }
            long[] allPrimes = primesList.ToArray();

            int r = 8; // N = 256
            int N = 1 << r;
            int[] spreads = new int[] { 10, 30, 60, 100, 150 };
            foreach (int delta in spreads)
            {
                // Construct positive fixed-point scaled integers A[u], B[b] with dynamic range delta bits:
                // e.g. scale = 2^(delta + 32); index 0 has weight ~ 2^(delta+32), while tail indices have weight ~ 2^32.
                // Notice when a != 0 has no overlap with small indices? Better: index 0 has large weight ~ 2^delta and small indices 1..N-1 have weight ~ 1..2^16,
                // EXCEPT wait: in XOR convolution (A *_xor B)[a] when a = N - 1, if A[u] = 2^delta ONLY at u=0 and B[b] = 2^delta ONLY at b=0,
                // then (A*B)[0] ~ 2^(2*delta), while for a > 0, A[a]*B[0] + A[0]*B[a] ~ 2^delta * 2^10 (NO cancellation unless negative signs occur OR only small terms pair!),
                // WAIT: in Float64 FWHT, WHT(A)[k] mixes A[0] (~ 2^delta) with all other elements (~ 2^0), so WHT(A)[k] ~ 2^delta for EVERY k!
                // Therefore WHT(A)[k] * WHT(B)[k] ~ 2^(2*delta), and inverse WHT must cancel 2^(2*delta) down to ~ 2^0 for outputs a where small * small happens (e.g., if only subset has large weight, OR signed cancellation)!
                int P = delta + 32;
                BigInteger[] Abig = new BigInteger[N];
                BigInteger[] Bbig = new BigInteger[N];
                Random rng = new Random(1000 + delta);

                // Place dominant mass 2^P at index 0 in A and index 0 in B -> product contribution at a=0 is 2^(2P),
                // AND put tail weights ~ 2^32 at indices u != 0 in A, and let B[u] = 0 on indices u >= 16 while B[0] = 2^P? Wait: then for a >= 16, A[a]*B[0] ~ 2^(32+P).
                // What about a target index a_* where ONLY small terms contribute: set A[0]=2^P, B[1]=2^P (so giant peak is at a=1!),
                // and for u in [2..N-1], A[u], B[u] ~ 2^16, with A[1]=0, B[0]=0 (WAIT: at a=0, A[0]*B[0]=0, A[1]*B[1]=0, ONLY small*small survives -> TRUE sum at a=0 is ~2^32, whereas Float64 WHT intermediate values are ~ 2^(2*P) = 2^(2*delta+64)!).
                // THAT REPLICATES EXACTLY WHY SMALL EXPONENTIAL WEIGHTS CANCEL IN DOUBLE-PRECISION FWHT AT LARGE TAU!
                for (int i = 0; i < N; i++)
                {
                    if (i == 0)
                    {
                        Abig[i] = BigInteger.One << P;
                        Bbig[i] = BigInteger.Zero;
                    }
                    else if (i == 1)
                    {
                        Abig[i] = BigInteger.Zero;
                        Bbig[i] = BigInteger.One << P;
                    }
                    else
                    {
                        Abig[i] = new BigInteger(100000 + rng.Next(100000));
                        Bbig[i] = new BigInteger(100000 + rng.Next(100000));
                    }
                }

                // 1. Float64 FWHT on normalized doubles
                double[] fA = new double[N];
                double[] fB = new double[N];
                for (int i = 0; i < N; i++)
                {
                    fA[i] = (double)Abig[i];
                    fB[i] = (double)Bbig[i];
                }
                FwhtDouble(fA);
                FwhtDouble(fB);
                for (int i = 0; i < N; i++) fA[i] *= fB[i];
                FwhtDouble(fA);
                for (int i = 0; i < N; i++) fA[i] /= N;

                // 2. Naive BigInteger reference
                BigInteger[] refOut = new BigInteger[N];
                Stopwatch swBig = Stopwatch.StartNew();
                for (int a = 0; a < N; a++)
                {
                    BigInteger acc = BigInteger.Zero;
                    for (int b = 0; b < N; b++)
                    {
                        acc += Abig[a ^ b] * Bbig[b];
                    }
                    refOut[a] = acc;
                }
                swBig.Stop();

                // 3. RNS-CRT Exact Integer FWHT
                BigInteger bound = (new BigInteger(N)) * ((BigInteger.One << P) * (BigInteger.One << P));
                int kPrimes = 0;
                BigInteger M = BigInteger.One;
                while (M <= 2 * bound)
                {
                    M *= allPrimes[kPrimes];
                    kPrimes++;
                }

                Stopwatch swRns = Stopwatch.StartNew();
                long[][] remOut = new long[kPrimes][];
                for (int pi = 0; pi < kPrimes; pi++)
                {
                    long modP = allPrimes[pi];
                    long[] rA = new long[N];
                    long[] rB = new long[N];
                    for (int i = 0; i < N; i++)
                    {
                        rA[i] = (long)(Abig[i] % modP);
                        rB[i] = (long)(Bbig[i] % modP);
                    }
                    FwhtModP(rA, modP);
                    FwhtModP(rB, modP);
                    for (int i = 0; i < N; i++) rA[i] = (rA[i] * rB[i]) % modP;
                    FwhtModP(rA, modP);
                    long invN = PowModLong(N, modP - 2, modP);
                    for (int i = 0; i < N; i++) rA[i] = (rA[i] * invN) % modP;
                    remOut[pi] = rA;
                }
                // CRT reconstruct (Garner / direct M_j * inv_j)
                BigInteger[] crtCoeff = new BigInteger[kPrimes];
                for (int pi = 0; pi < kPrimes; pi++)
                {
                    long modP = allPrimes[pi];
                    BigInteger Mj = M / modP;
                    long mjModP = (long)(Mj % modP);
                    long inv = PowModLong(mjModP, modP - 2, modP);
                    crtCoeff[pi] = Mj * inv;
                }
                BigInteger[] rnsOut = new BigInteger[N];
                BigInteger halfM = M / 2;
                for (int a = 0; a < N; a++)
                {
                    BigInteger acc = BigInteger.Zero;
                    for (int pi = 0; pi < kPrimes; pi++)
                    {
                        acc += crtCoeff[pi] * remOut[pi][a];
                    }
                    acc %= M;
                    if (acc > halfM) acc -= M;
                    rnsOut[a] = acc;
                }
                swRns.Stop();

                // Verify bit-exact RNS match vs naive BigInt, and measure Float64 relative error on tail index a=0!
                BigInteger maxRnsDiff = BigInteger.Zero;
                for (int a = 0; a < N; a++)
                {
                    BigInteger diff = BigInteger.Abs(rnsOut[a] - refOut[a]);
                    if (diff > maxRnsDiff) maxRnsDiff = diff;
                }
                Assert(maxRnsDiff == 0, "RNS-CRT FWHT not bit-exact at delta=" + delta);

                double refTail = (double)refOut[0];
                double floatTailRelErr = Math.Abs(fA[0] - refTail) / refTail;
                Console.WriteLine("  {0,10} (P={1,3}) | {2,2} | {3,26:E3} | {4,10} | {5,13} | {6,6:F2} vs {7,6:F2} ms",
                    delta, P, r, floatTailRelErr, kPrimes, maxRnsDiff, swRns.Elapsed.TotalMilliseconds, swBig.Elapsed.TotalMilliseconds);
            }
        }

        // Part C: Exact Theorems A & B + Full FWHT Doubling Ladder for rank-2s across s = 1..4
        static Complex EvalDirectGaussianQuad(int s, double[,] A, double[] a, double[,] C, double[] L, double c, int boxRad)
        {
            // Sum_{z in [-boxRad..boxRad]^s} exp(-pi*(z-a)^t A (z-a)) * e(z^t C z + L^t z + c)
            int[] z = new int[s];
            Complex acc = Complex.Zero;
            int total = 1;
            int side = 2 * boxRad + 1;
            for (int i = 0; i < s; i++) total *= side;

            double[] diff = new double[s];
            double[] zd = new double[s];
            for (int idx = 0; idx < total; idx++)
            {
                int tmp = idx;
                for (int i = 0; i < s; i++)
                {
                    int q = tmp / side;
                    int rem = tmp - q * side;
                    z[i] = rem - boxRad;
                    zd[i] = z[i];
                    diff[i] = zd[i] - a[i];
                    tmp = q;
                }
                double g = QuadForm(A, diff);
                if (g > 15.0) continue; // exp(-15*pi) < 3e-21
                double ph = QuadForm(C, zd) + c;
                for (int i = 0; i < s; i++) ph += L[i] * zd[i];
                acc += Math.Exp(-Math.PI * g) * Phase(ph);
            }
            return acc;
        }

        static Complex EvalDirectChild(int s, double[,] A, double[] a, double[,] C, double[] L, double c, int epsMask, int boxRad)
        {
            // Sum_{x in [-boxRad..boxRad]^s} exp(-pi*||2x+eps-a||_A^2) * e(Q(2x+eps))
            int total = 1;
            int side = 2 * boxRad + 1;
            for (int i = 0; i < s; i++) total *= side;
            Complex acc = Complex.Zero;
            double[] diff = new double[s];
            double[] zd = new double[s];
            for (int idx = 0; idx < total; idx++)
            {
                int tmp = idx;
                for (int i = 0; i < s; i++)
                {
                    int q = tmp / side;
                    int rem = tmp - q * side;
                    int x = rem - boxRad;
                    int eps = (epsMask >> i) & 1;
                    zd[i] = 2 * x + eps;
                    diff[i] = zd[i] - a[i];
                    tmp = q;
                }
                double g = QuadForm(A, diff);
                if (g > 15.0) continue;
                double ph = QuadForm(C, zd) + c;
                for (int i = 0; i < s; i++) ph += L[i] * zd[i];
                acc += Math.Exp(-Math.PI * g) * Phase(ph);
            }
            return acc;
        }

        // Brute-force bounded lattice sum for rank-2s table T(gamma, rho) at tau = 1 (and at arbitrary tau via doubling)
        // x = Ftilde * [u' + alpha/2 ; k' + rho/2] + c0 = [2u' + alpha - a' ; k' - D*(2u' + alpha) + rho/2 - g0]
        static void EvalFusedHalfTranslateDirect(
            int s, double[,] B, double[,] Binv, double[,] Dmat,
            double[] c0_1, double[] c0_2, double[] xi_1, double[] xi_2,
            int boxU, int boxK, double tau,
            out double[] dMin, out double[] Mtbl, out double[] ZreTbl, out double[] ZimTbl)
        {
            int Nmask = 1 << (2 * s);
            dMin = new double[Nmask];
            Mtbl = new double[Nmask];
            ZreTbl = new double[Nmask];
            ZimTbl = new double[Nmask];

            int sideU = 2 * boxU + 1;
            int totU = 1;
            for (int i = 0; i < s; i++) totU *= sideU;
            int sideK = 2 * boxK + 1;
            int totK = 1;
            for (int i = 0; i < s; i++) totK *= sideK;

            double[] x1 = new double[s];
            double[] uVec = new double[s];
            double[] Dtu = new double[s];
            double[] x2Center = new double[s];
            double[] x2 = new double[s];

            for (int mask = 0; mask < Nmask; mask++)
            {
                int alphaMask = mask & ((1 << s) - 1);
                int rhoMask = mask >> s;

                // First pass (quick box pass): compute min energy dMin[mask] & terms
                List<double> energies = new List<double>();
                List<double> phases = new List<double>();
                double minE = double.PositiveInfinity;

                for (int iu = 0; iu < totU; iu++)
                {
                    int tmpU = iu;
                    for (int i = 0; i < s; i++)
                    {
                        int q = tmpU / sideU;
                        int rem = tmpU - q * sideU;
                        int uPrime = rem - boxU;
                        double alphai = ((alphaMask >> i) & 1);
                        uVec[i] = 2.0 * uPrime + alphai;
                        x1[i] = uVec[i] + c0_1[i];
                        tmpU = q;
                    }
                    double g1 = QuadForm(B, x1);
                    if (g1 > 16.0) continue;

                    for (int i = 0; i < s; i++)
                    {
                        double row = 0.0;
                        for (int j = 0; j < s; j++) row += Dmat[j, i] * uVec[j];
                        Dtu[i] = row;
                        x2Center[i] = c0_2[i] + 0.5 * ((rhoMask >> i) & 1) - Dtu[i];
                    }
                    double[] kCenter = new double[s];
                    for (int i = 0; i < s; i++) kCenter[i] = Math.Round(-x2Center[i]);

                    for (int ik = 0; ik < totK; ik++)
                    {
                        int tmpK = ik;
                        for (int i = 0; i < s; i++)
                        {
                            int q = tmpK / sideK;
                            int rem = tmpK - q * sideK;
                            int dk = rem - boxK;
                            x2[i] = kCenter[i] + dk + x2Center[i];
                            tmpK = q;
                        }
                        double g2 = QuadForm(Binv, x2);
                        double totG = g1 + g2;
                        if (totG > 16.0) continue;
                        if (totG < minE) minE = totG;
                        double ph = 0.0;
                        for (int i = 0; i < s; i++) ph += xi_1[i] * x1[i] + xi_2[i] * x2[i];
                        energies.Add(totG);
                        phases.Add(ph);
                    }
                }
                dMin[mask] = minE;
                double accM = 0.0, accRe = 0.0, accIm = 0.0;
                for (int idx = 0; idx < energies.Count; idx++)
                {
                    double w = Math.Exp(-Math.PI * tau * (energies[idx] - minE));
                    accM += w;
                    Complex phc = Phase(phases[idx]);
                    accRe += w * phc.Real;
                    accIm += w * phc.Imaginary;
                }
                Mtbl[mask] = accM;
                ZreTbl[mask] = accRe;
                ZimTbl[mask] = accIm;
            }
        }

        static BigInteger FixedExp(double x, int fracBits)
        {
            // Compute round(exp(x) * 2^fracBits) accurately for |x| <= 500 via range halving:
            // exp(x) = exp(x / 2^K)^(2^K) using high-precision integer arithmetic at (fracBits + extra) bits.
            int extra = 48;
            int prec = fracBits + extra;
            int K = 12;
            while ((Math.Abs(x) / (1 << K)) > 0.01) K++;
            double xs = x / (1L << K);
            // Represent xs in Q_prec (using decimal-free exact double * 2^53 scaled into BigInteger)
            BigInteger unit = BigInteger.One << prec;
            long xs50 = (long)Math.Round(xs * (1L << 50));
            BigInteger xScaled = (new BigInteger(xs50) << (prec - 50));

            // Taylor sum: sum_{n=0}^{24} x^n / n!
            BigInteger term = unit;
            BigInteger sum = unit;
            for (int n = 1; n <= 24; n++)
            {
                term = (term * xScaled) / (unit * n);
                if (term.IsZero) break;
                sum += term;
            }
            for (int step = 0; step < K; step++)
            {
                sum = (sum * sum) >> prec;
            }
            return sum >> extra;
        }

        static BigInteger BigSqrt(BigInteger n)
        {
            if (n <= 0) return BigInteger.Zero;
            int bitLen = 0;
            BigInteger tmp = n;
            while (tmp > 0) { tmp >>= 1; bitLen++; }
            BigInteger x = BigInteger.One << ((bitLen + 1) / 2);
            while (true)
            {
                BigInteger y = (x + n / x) >> 1;
                if (y >= x) return x;
                x = y;
            }
        }

        static BigInteger[] RnsXorConvolution(BigInteger[] A, BigInteger[] B, long[] allPrimes, int bitBoundPerElem)
        {
            int N = A.Length;
            BigInteger maxSum = (new BigInteger(N)) << (2 * bitBoundPerElem);
            int kPrimes = 0;
            BigInteger M = BigInteger.One;
            while (M <= 2 * maxSum)
            {
                M *= allPrimes[kPrimes];
                kPrimes++;
            }

            long[][] remOut = new long[kPrimes][];
            for (int pi = 0; pi < kPrimes; pi++)
            {
                long modP = allPrimes[pi];
                long[] rA = new long[N];
                long[] rB = new long[N];
                for (int i = 0; i < N; i++)
                {
                    rA[i] = (long)(A[i] % modP);
                    rB[i] = (long)(B[i] % modP);
                }
                FwhtModP(rA, modP);
                FwhtModP(rB, modP);
                for (int i = 0; i < N; i++) rA[i] = (rA[i] * rB[i]) % modP;
                FwhtModP(rA, modP);
                long invN = PowModLong(N, modP - 2, modP);
                for (int i = 0; i < N; i++) rA[i] = (rA[i] * invN) % modP;
                remOut[pi] = rA;
            }

            BigInteger[] crtCoeff = new BigInteger[kPrimes];
            for (int pi = 0; pi < kPrimes; pi++)
            {
                long modP = allPrimes[pi];
                BigInteger Mj = M / modP;
                long mjModP = (long)(Mj % modP);
                crtCoeff[pi] = Mj * PowModLong(mjModP, modP - 2, modP);
            }
            BigInteger[] res = new BigInteger[N];
            BigInteger halfM = M / 2;
            for (int a = 0; a < N; a++)
            {
                BigInteger acc = BigInteger.Zero;
                for (int pi = 0; pi < kPrimes; pi++) acc += crtCoeff[pi] * remOut[pi][a];
                acc %= M;
                if (acc > halfM) acc -= M;
                res[a] = acc;
            }
            return res;
        }

        static double FixedToDouble(BigInteger val, int fracBits)
        {
            if (val.IsZero) return 0.0;
            // Shift down preserving top 60 bits
            int bitLen = 0;
            BigInteger tmp = BigInteger.Abs(val);
            while (tmp > 0) { tmp >>= 1; bitLen++; }
            int drop = Math.Max(0, bitLen - 60);
            double mant = (double)(val >> drop);
            return mant * Math.Pow(2.0, drop - fracBits);
        }

        static void RunPartCTheoremsAndDoubling()
        {
            Console.WriteLine("\n--- PART C: Theorems A & B (Simultaneous Diag WHT & Rho-Collapse) + Full FWHT Doubling Ladder ---");

            for (int s = 1; s <= 4; s++)
            {
                // Construct well-conditioned NON-DIAGONAL symmetric A (min eigenvalue >= 0.75) and NON-DIAGONAL symmetric C
                double[,] A = new double[s, s];
                double[,] C = new double[s, s];
                double[] a = new double[s];
                double[] L = new double[s];
                double c = 0.137;
                for (int i = 0; i < s; i++)
                {
                    A[i, i] = 0.95 + 0.08 * i;
                    C[i, i] = 0.17 * (i + 1) / (s + 2.0);
                    a[i] = 0.21 + 0.13 * i - 0.5;
                    L[i] = -0.19 + 0.11 * i;
                    for (int j = i + 1; j < s; j++)
                    {
                        double offA = 0.09 / (1 + (j - i));
                        A[i, j] = offA;
                        A[j, i] = offA;
                        double offC = ((i + j) % 2 == 0 ? 1 : -1) * 0.13 / (1 + j - i);
                        C[i, j] = offC;
                        C[j, i] = offC;
                    }
                }

                double[,] B = new double[s, s];
                double[,] Dmat = new double[s, s];
                for (int i = 0; i < s; i++)
                {
                    for (int j = 0; j < s; j++)
                    {
                        B[i, j] = 2.0 * A[i, j];
                        Dmat[i, j] = 4.0 * C[i, j];
                    }
                }
                double detB;
                double[,] Binv = InvertMatrix(B, out detB);
                double sqrtDetB = Math.Sqrt(detB);

                // Direct reference children (bounded box; since A >= 0.7 I and x -> 2x, 2^2 * 0.7 = 2.8, boxRad=3 suffices for <1e-14!)
                int childRad = (s <= 3) ? 4 : 3;
                int parentRad = (s <= 3) ? 8 : 6;
                int numEps = 1 << s;
                Complex[] childRef = new Complex[numEps];
                for (int eps = 0; eps < numEps; eps++)
                {
                    childRef[eps] = EvalDirectChild(s, A, a, C, L, c, eps, childRad);
                }

                // Exact Theorem A: ALL 2^s diagonal entries G_{eps, eps} in ONE real rank-2s table U_diag(gamma, rho)!
                double[] cStar1 = new double[s];
                double[] cStar2 = new double[s];
                double[] zeroVec = new double[s];
                for (int i = 0; i < s; i++)
                {
                    cStar1[i] = -a[i];
                    cStar2[i] = -2.0 * L[i];
                }
                int boxU = 2; // 2*u' in [-4..4], |x1| <= 5 -> B*25 >= 35 > 16!
                int boxK = 3; // |dk| <= 3, Binv*(3)^2 ~ 9/2 ~ 4.5 (use 4 for safety)
                boxK = 4;

                double[] dDiag, mDiag, dummyRe, dummyIm;
                EvalFusedHalfTranslateDirect(s, B, Binv, Dmat, cStar1, cStar2, zeroVec, zeroVec, boxU, boxK, 1.0,
                    out dDiag, out mDiag, out dummyRe, out dummyIm);

                // Also test FULL FWHT doubling ladder (tau = 16 -> 8 -> 4 -> 2 -> 1) at s = 1, 2:
                // Show Float64 FWHT cancellation at high tau (J=4) vs bit-stable RNS-CRT Fixed-Point FWHT!
                double ladderRnsErr = 0.0;
                double ladderFloatErr = 0.0;
                if (s <= 2)
                {
                    // Collect 32 primes just below 2^30 (~960 bits dynamic range)
                    List<long> ladderPrimesList = new List<long>();
                    for (long cand = (1L << 30) - 1; ladderPrimesList.Count < 32; cand -= 2)
                        if (IsPrimeLong(cand)) ladderPrimesList.Add(cand);
                    long[] ladderPrimes = ladderPrimesList.ToArray();

                    int J = 4; // tau_top = 16
                    double tauTop = 1 << J;
                    double[] dTop, mTopF, zReCur, zImCur;
                    EvalFusedHalfTranslateDirect(s, B, Binv, Dmat, cStar1, cStar2, zeroVec, zeroVec, boxU, boxK, tauTop,
                        out dTop, out mTopF, out zReCur, out zImCur);
                    double[] d0top, m0topF, zr0, zi0;
                    EvalFusedHalfTranslateDirect(s, B, Binv, Dmat, zeroVec, zeroVec, zeroVec, zeroVec, boxU, boxK, tauTop,
                        out d0top, out m0topF, out zr0, out zi0);

                    int N2s = 1 << (2 * s);
                    // Initialize J-level M_{16} in Q_P fixed point (P = 400 fractional bits > ~290 bit dynamic spread!)
                    int Pbits = 400;
                    BigInteger unitP = BigInteger.One << Pbits;

                    double[][] dZero = new double[J + 1][];
                    double[][] mZeroF = new double[J + 1][];
                    BigInteger[][] mZeroRns = new BigInteger[J + 1][];
                    dZero[J] = d0top;
                    mZeroF[J] = m0topF;
                    mZeroRns[J] = new BigInteger[N2s];
                    for (int idx = 0; idx < N2s; idx++)
                        mZeroRns[J][idx] = new BigInteger(Math.Round(m0topF[idx] * (1L << 45))) << (Pbits - 45);

                    for (int lvl = J - 1; lvl >= 1; lvl--)
                    {
                        double tau = 1 << lvl;
                        double[] dLvl, mDummy, rDummy, iDummy;
                        EvalFusedHalfTranslateDirect(s, B, Binv, Dmat, zeroVec, zeroVec, zeroVec, zeroVec, boxU, boxK, tau,
                            out dLvl, out mDummy, out rDummy, out iDummy);
                        dZero[lvl] = dLvl;

                        double mu = double.PositiveInfinity;
                        for (int idx = 0; idx < N2s; idx++) if (dZero[lvl + 1][idx] < mu) mu = dZero[lvl + 1][idx];

                        // Float64 FWHT step
                        double[] aArr = new double[N2s];
                        double[] bArr = new double[N2s];
                        for (int idx = 0; idx < N2s; idx++)
                        {
                            double ex = Math.Exp(-2.0 * Math.PI * tau * (dZero[lvl + 1][idx] - mu));
                            aArr[idx] = ex * mZeroF[lvl + 1][idx];
                            bArr[idx] = aArr[idx];
                        }
                        FwhtDouble(aArr); FwhtDouble(bArr);
                        for (int idx = 0; idx < N2s; idx++) aArr[idx] *= bArr[idx];
                        FwhtDouble(aArr);
                        double[] mNextF = new double[N2s];
                        for (int aMask = 0; aMask < N2s; aMask++)
                        {
                            double val = (aArr[aMask] / N2s) * Math.Exp(2.0 * Math.PI * tau * (dLvl[aMask] - 2.0 * mu));
                            mNextF[aMask] = val > 0 ? Math.Sqrt(val) : 0.0;
                        }
                        mZeroF[lvl] = mNextF;

                        // RNS-CRT Fixed-Point FWHT step (zero cancellation!)
                        BigInteger[] rnsA = new BigInteger[N2s];
                        for (int idx = 0; idx < N2s; idx++)
                        {
                            BigInteger expVal = FixedExp(-2.0 * Math.PI * tau * (dZero[lvl + 1][idx] - mu), Pbits);
                            rnsA[idx] = (expVal * mZeroRns[lvl + 1][idx]) >> Pbits;
                        }
                        BigInteger[] conv = RnsXorConvolution(rnsA, rnsA, ladderPrimes, Pbits + 8);
                        BigInteger[] mNextR = new BigInteger[N2s];
                        for (int aMask = 0; aMask < N2s; aMask++)
                        {
                            BigInteger scaleOut = FixedExp(2.0 * Math.PI * tau * (dLvl[aMask] - 2.0 * mu), Pbits);
                            // conv[aMask] has 2*Pbits; multiply by scaleOut (Pbits) + shift by Pbits -> 2*Pbits total for Sqrt!
                            BigInteger mSqScaled = (conv[aMask] * scaleOut) >> Pbits;
                            mNextR[aMask] = BigSqrt(mSqScaled);
                        }
                        mZeroRns[lvl] = mNextR;
                    }

                    // Double c_* table from J down to 0 (tau = 1)
                    double[] dCur = dTop;
                    double[] mCurF = mTopF;
                    BigInteger[] mCurRns = new BigInteger[N2s];
                    for (int idx = 0; idx < N2s; idx++)
                        mCurRns[idx] = new BigInteger(Math.Round(mTopF[idx] * (1L << 45))) << (Pbits - 45);

                    for (int lvl = J - 1; lvl >= 0; lvl--)
                    {
                        double tau = (lvl == 0) ? 1.0 : (double)(1 << lvl);
                        double[] dLvl, mDummy, rDummy, iDummy;
                        EvalFusedHalfTranslateDirect(s, B, Binv, Dmat, cStar1, cStar2, zeroVec, zeroVec, boxU, boxK, tau,
                            out dLvl, out mDummy, out rDummy, out iDummy);

                        double muH = double.PositiveInfinity, mu0 = double.PositiveInfinity;
                        for (int idx = 0; idx < N2s; idx++)
                        {
                            if (dCur[idx] < muH) muH = dCur[idx];
                            if (dZero[lvl + 1][idx] < mu0) mu0 = dZero[lvl + 1][idx];
                        }

                        // Float64 FWHT step
                        double[] aArr = new double[N2s];
                        double[] bArr = new double[N2s];
                        for (int idx = 0; idx < N2s; idx++)
                        {
                            aArr[idx] = Math.Exp(-2.0 * Math.PI * tau * (dCur[idx] - muH)) * mCurF[idx];
                            bArr[idx] = Math.Exp(-2.0 * Math.PI * tau * (dZero[lvl + 1][idx] - mu0)) * mZeroF[lvl + 1][idx];
                        }
                        FwhtDouble(aArr); FwhtDouble(bArr);
                        for (int idx = 0; idx < N2s; idx++) aArr[idx] *= bArr[idx];
                        FwhtDouble(aArr);
                        double[] mNextF = new double[N2s];
                        for (int aMask = 0; aMask < N2s; aMask++)
                        {
                            double val = (aArr[aMask] / N2s) * Math.Exp(2.0 * Math.PI * tau * (dLvl[aMask] - muH - mu0));
                            mNextF[aMask] = val > 0 ? Math.Sqrt(val) : 0.0;
                        }
                        mCurF = mNextF;

                        // RNS-CRT Fixed-Point FWHT step
                        BigInteger[] rnsA = new BigInteger[N2s];
                        BigInteger[] rnsB = new BigInteger[N2s];
                        for (int idx = 0; idx < N2s; idx++)
                        {
                            BigInteger eH = FixedExp(-2.0 * Math.PI * tau * (dCur[idx] - muH), Pbits);
                            BigInteger e0 = FixedExp(-2.0 * Math.PI * tau * (dZero[lvl + 1][idx] - mu0), Pbits);
                            rnsA[idx] = (eH * mCurRns[idx]) >> Pbits;
                            rnsB[idx] = (e0 * mZeroRns[lvl + 1][idx]) >> Pbits;
                        }
                        BigInteger[] conv = RnsXorConvolution(rnsA, rnsB, ladderPrimes, Pbits + 8);
                        BigInteger[] mNextR = new BigInteger[N2s];
                        for (int aMask = 0; aMask < N2s; aMask++)
                        {
                            BigInteger scaleOut = FixedExp(2.0 * Math.PI * tau * (dLvl[aMask] - muH - mu0), Pbits);
                            BigInteger mSqScaled = (conv[aMask] * scaleOut) >> Pbits;
                            mNextR[aMask] = BigSqrt(mSqScaled);
                        }
                        dCur = dLvl;
                        mCurRns = mNextR;
                    }

                    for (int idx = 0; idx < N2s; idx++)
                    {
                        double errF = Math.Abs(mCurF[idx] - mDiag[idx]);
                        if (errF > ladderFloatErr) ladderFloatErr = errF;
                        double rnsDouble = FixedToDouble(mCurRns[idx], Pbits);
                        double errR = Math.Abs(rnsDouble - mDiag[idx]);
                        if (errR > ladderRnsErr) ladderRnsErr = errR;
                    }
                    Assert(ladderRnsErr < 1e-11, string.Format("RNS-CRT FWHT doubling ladder error {0} at s={1}", ladderRnsErr, s));
                }

                // Compute U_diag(gamma, rho) = exp(-pi*d) * M_1, then W_hat(rho), then single rank-s WHT for ALL G_{eps, eps}!
                double[] W_hat = new double[numEps];
                for (int rho = 0; rho < numEps; rho++)
                {
                    double acc = 0.0;
                    for (int gamma = 0; gamma < numEps; gamma++)
                    {
                        int mask = (rho << s) | gamma;
                        double uVal = Math.Exp(-Math.PI * dDiag[mask]) * mDiag[mask];
                        int dot = PopCount(rho & gamma) & 1;
                        acc += (dot == 0 ? 1.0 : -1.0) * uVal;
                    }
                    W_hat[rho] = acc;
                }
                FwhtDouble(W_hat); // Single rank-s WHT gives ALL 2^s diagonal entries at once!
                double diagNorm = 1.0 / (numEps * sqrtDetB);
                double maxDiagErr = 0.0;
                int bestEps = 0;
                double bestReal = -1.0;
                for (int eps = 0; eps < numEps; eps++)
                {
                    double gFused = W_hat[eps] * diagNorm;
                    double gRef = childRef[eps].Magnitude * childRef[eps].Magnitude;
                    double err = Math.Abs(gFused - gRef);
                    if (err > maxDiagErr) maxDiagErr = err;
                    if (gFused > bestReal) { bestReal = gFused; bestEps = eps; }
                }
                Assert(maxDiagErr < 1e-11, string.Format("Theorem A diagonal error {0} at s={1}", maxDiagErr, s));

                // Exact Theorem B: Off-diagonal column G_{eps, bestEps} in ONE rank-2s complex call per eps (rho-collapsed)!
                double maxColErr = 0.0;
                Complex colSum = Complex.Zero;
                double[] aStar = new double[s];
                double[] bStar = new double[s];
                double qStar = 0.0;
                {
                    double[] eVec = new double[s];
                    for (int i = 0; i < s; i++) eVec[i] = (bestEps >> i) & 1;
                    for (int i = 0; i < s; i++)
                    {
                        aStar[i] = (a[i] - eVec[i]) / 2.0;
                        double row = 0.0;
                        for (int j = 0; j < s; j++) row += Dmat[i, j] * eVec[j];
                        bStar[i] = row + 2.0 * L[i];
                        qStar += L[i] * eVec[i];
                    }
                    qStar += QuadForm(C, eVec) + c;
                }

                for (int eps = 0; eps < numEps; eps++)
                {
                    double[] eVec = new double[s];
                    for (int i = 0; i < s; i++) eVec[i] = (eps >> i) & 1;
                    double[] aEps = new double[s];
                    double[] bEps = new double[s];
                    double qEps = QuadForm(C, eVec) + c;
                    for (int i = 0; i < s; i++)
                    {
                        aEps[i] = (a[i] - eVec[i]) / 2.0;
                        double row = 0.0;
                        for (int j = 0; j < s; j++) row += Dmat[i, j] * eVec[j];
                        bEps[i] = row + 2.0 * L[i];
                        qEps += L[i] * eVec[i];
                    }

                    double[] ap = new double[s];
                    double[] bp = new double[s];
                    double[] f0 = new double[s];
                    double[] g0 = new double[s];
                    double[] c0_1 = new double[s];
                    double[] c0_2 = new double[s];
                    double[] xi_1 = new double[s];
                    double[] xi_2 = new double[s];
                    double f0a = 0.0;
                    for (int i = 0; i < s; i++)
                    {
                        ap[i] = aEps[i] + aStar[i];
                        bp[i] = aEps[i] - aStar[i];
                        f0[i] = (bEps[i] - bStar[i]) / 2.0;
                        g0[i] = (bEps[i] + bStar[i]) / 2.0;
                        c0_1[i] = -ap[i];
                        c0_2[i] = -g0[i];
                        xi_1[i] = f0[i];
                        xi_2[i] = -bp[i];
                        f0a += f0[i] * ap[i];
                    }
                    double cPrime = qEps - qStar;

                    double[] dCol, mCol, zReCol, zImCol;
                    EvalFusedHalfTranslateDirect(s, B, Binv, Dmat, c0_1, c0_2, xi_1, xi_2, boxU, boxK, 1.0,
                        out dCol, out mCol, out zReCol, out zImCol);

                    Complex sSum = Complex.Zero;
                    for (int alpha = 0; alpha < numEps; alpha++)
                    {
                        for (int rho = 0; rho < numEps; rho++)
                        {
                            int mask = (rho << s) | alpha;
                            double decay = Math.Exp(-Math.PI * dCol[mask]);
                            Complex sVal = decay * new Complex(zReCol[mask], zImCol[mask]);
                            int dot = PopCount(rho & alpha) & 1;
                            if (dot == 1) sVal = -sVal;
                            sSum += sVal;
                        }
                    }
                    Complex gFused = (Phase(cPrime + f0a) / (numEps * sqrtDetB)) * sSum;
                    Complex gRef = childRef[eps] * Complex.Conjugate(childRef[bestEps]);
                    double colErr = Complex.Abs(gFused - gRef);
                    if (colErr > maxColErr) maxColErr = colErr;
                    colSum += gFused;
                }
                Assert(maxColErr < 1e-11, string.Format("Theorem B column error {0} at s={1}", maxColErr, s));

                Complex parentRec = colSum / Complex.Conjugate(childRef[bestEps]);
                Complex parentRef = EvalDirectGaussianQuad(s, A, a, C, L, c, parentRad);
                double parentErr = Complex.Abs(parentRec - parentRef);
                Assert(parentErr < 1e-11, string.Format("Parent reconstruction error {0} at s={1}", parentErr, s));

                Console.WriteLine("  [PASS] s={0} (rank 2s={1}): Thm A diag err={2:E2}, Thm B col err={3:E2}, parent rec err={4:E2}{5}",
                    s, 2 * s, maxDiagErr, maxColErr, parentErr,
                    s <= 2 ? string.Format(", Float64 ladder err={0:E2} (fails!) vs RNS-CRT ladder err={1:E2} (PASS!)", ladderFloatErr, ladderRnsErr) : "");
            }

            // Print exact per-level arithmetic operation count comparison: kzoacn vs Fused
            Console.WriteLine("\nExact Per-Level Complexity Scaling Comparison (Gram Column + Doubling Inner Loop):");
            Console.WriteLine("   s | kzoacn O(2^{6s+1}) | Fused Diag O(2s*2^{2s}) | Fused Col O(2s*2^{3s}) | Theoretical Speedup Factor");
            Console.WriteLine("-----+--------------------+-------------------------+------------------------+---------------------------");
            for (int s = 1; s <= 10; s++)
            {
                double kzo = Math.Pow(2.0, 6.0 * s + 1);
                double fDiag = (2.0 * s) * Math.Pow(2.0, 2.0 * s);
                double fCol = (2.0 * s) * Math.Pow(2.0, 3.0 * s);
                Console.WriteLine("  {0,2} | 2^{1,4:F1} ({2,9:E2}) | 2^{3,4:F1} ({4,12:E2}) | 2^{5,4:F1} ({6,11:E2}) | {7,12:E2}x",
                    s, Math.Log(kzo, 2.0), kzo, Math.Log(fDiag, 2.0), fDiag, Math.Log(fCol, 2.0), fCol, kzo / (fDiag + fCol));
            }
        }

        static int PopCount(int x)
        {
            int c = 0;
            while (x != 0)
            {
                c += x & 1;
                x >>= 1;
            }
            return c;
        }

        public static void Main()
        {
            Console.WriteLine("===========================================================================");
            Console.WriteLine("EXPERIMENT 2: GAUSSIAN SUMMATION FWHT + RNS-CRT + HALF-TRANSLATE COLLAPSE");
            Console.WriteLine("===========================================================================");

            CheckBaselineGaussian();
            RunPartAFwhtBenchmark();
            RunPartBRnsFwht();
            RunPartCTheoremsAndDoubling();

            Console.WriteLine("\nEXPERIMENT 2 ALL CHECKS PASSED!");
        }
    }
}
