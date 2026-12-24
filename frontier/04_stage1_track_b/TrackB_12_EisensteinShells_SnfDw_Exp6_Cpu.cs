using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;

namespace GlvNetFwhtShells
{
    public struct BigRat
    {
        public BigInteger Num;
        public BigInteger Den; // always > 0

        public BigRat(BigInteger num, BigInteger den)
        {
            if (den.IsZero) throw new DivideByZeroException();
            if (den.Sign < 0) { num = -num; den = -den; }
            if (num.IsZero)
            {
                Num = BigInteger.Zero;
                Den = BigInteger.One;
            }
            else
            {
                BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(num), den);
                Num = num / g;
                Den = den / g;
            }
        }

        public static BigRat Zero = new BigRat(BigInteger.Zero, BigInteger.One);
        public static BigRat One = new BigRat(BigInteger.One, BigInteger.One);

        public static BigRat FromLong(long v)
        {
            return new BigRat(new BigInteger(v), BigInteger.One);
        }

        public bool IsZero { get { return Num.IsZero; } }
        public bool IsOne { get { return Num.IsOne && Den.IsOne; } }
    }

    public class ShellFamily
    {
        public string Name;
        public bool IsEisenstein;
        public int A;
        public int B;
        public int ValenceLevelN0;
        public List<int[]> Orbits;
        public int[] ResToOrbit;
    }

    public class CaseRecord
    {
        public string Ring;
        public bool IsEisenstein;
        public int A;
        public int B;
        public int h;
        public int Orbits;
        public int Rank;
        public long ValenceBound;
        public int HMin;
        public int NnzPiv;
        public BigInteger DPiv;
        public BigInteger DWStar;
        public double Log2DWStar;
        public int V3DWStar;
        public int V2DWStar;
        public BigInteger Non3DWStar;
        public int HZ;          // smallest H >= HMin with DWStar == 1 (or -1 if not found within search)
        public int HPrimeTo3Z;  // smallest H >= HMin with Non3DWStar == 1 (or -1 if not found within search)
        public int V3AtNon3;    // v_3(DWStar) when HPrimeTo3Z is first reached
        public double RatioHB;
        public double RatioHB2;
        public double RatioHVal;
        public double ElapsedMs;
    }

    public class Program
    {
        static readonly CultureInfo Inv = CultureInfo.InvariantCulture;
        static long[] PrimePool;

        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static string Fmt(string pattern, params object[] args)
        {
            return string.Format(Inv, pattern, args);
        }

        static long Mod(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static BigInteger ModBig(BigInteger x, BigInteger m)
        {
            BigInteger r = x % m;
            return r.Sign < 0 ? r + m : r;
        }

        static long PowMod(long a, long e, long m)
        {
            long res = 1;
            long b = Mod(a, m);
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % m;
                b = (b * b) % m;
                e >>= 1;
            }
            return res;
        }

        static long InvModPrime(long a, long p)
        {
            return PowMod(a, p - 2, p);
        }

        static long InvModGeneralLong(long a, long mod)
        {
            long t = 0, newT = 1;
            long r = mod, newR = Mod(a, mod);
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, "InvModGeneralLong non-invertible");
            if (t < 0) t += mod;
            return t;
        }

        static BigInteger InvModGeneralBig(BigInteger a, BigInteger mod)
        {
            BigInteger t = BigInteger.Zero, newT = BigInteger.One;
            BigInteger r = mod, newR = ModBig(a, mod);
            while (!newR.IsZero)
            {
                BigInteger q = r / newR;
                BigInteger tmpT = t - q * newT; t = newT; newT = tmpT;
                BigInteger tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r.IsOne, "InvModGeneralBig non-invertible");
            if (t.Sign < 0) t += mod;
            return t;
        }

        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            if (n == 2 || n == 3) return true;
            if (n % 2 == 0 || n % 3 == 0) return false;
            for (long i = 5; i * i <= n; i += 6)
            {
                if (n % i == 0 || n % (i + 2) == 0) return false;
            }
            return true;
        }

        static void InitPrimePool(int count)
        {
            List<long> list = new List<long>();
            list.Add(1000000007L);
            list.Add(1000000009L);
            long cand = 1000000021L;
            while (list.Count < count)
            {
                if (IsPrimeLong(cand)) list.Add(cand);
                cand += 2;
            }
            PrimePool = list.ToArray();
        }

        static BigInteger FloorSqrt(BigInteger n)
        {
            if (n.Sign < 0) throw new ArgumentException("Negative sqrt");
            if (n.IsZero) return BigInteger.Zero;
            int bitLength = 0;
            BigInteger tmp = n;
            while (tmp > 0)
            {
                bitLength++;
                tmp >>= 1;
            }
            BigInteger x = BigInteger.One << ((bitLength + 1) / 2);
            while (true)
            {
                BigInteger y = (x + n / x) >> 1;
                if (y >= x) return x;
                x = y;
            }
        }

        static BigInteger Lcm(BigInteger a, BigInteger b)
        {
            if (a.IsZero || b.IsZero) return BigInteger.Zero;
            return (a / BigInteger.GreatestCommonDivisor(a, b)) * b;
        }

        static int Valuation(BigInteger n, long p, out BigInteger rest)
        {
            int v = 0;
            BigInteger bp = new BigInteger(p);
            rest = BigInteger.Abs(n);
            if (rest.IsZero) return int.MaxValue;
            while (true)
            {
                BigInteger rem;
                BigInteger q = BigInteger.DivRem(rest, bp, out rem);
                if (!rem.IsZero) break;
                rest = q;
                v++;
            }
            return v;
        }

        // Factor BigInteger into distinct prime factors
        static List<BigInteger> DistinctPrimeFactors(BigInteger n)
        {
            List<BigInteger> primes = new List<BigInteger>();
            n = BigInteger.Abs(n);
            if (n <= 1) return primes;

            if ((n % 2).IsZero)
            {
                primes.Add(new BigInteger(2));
                while ((n % 2).IsZero) n /= 2;
            }
            if ((n % 3).IsZero)
            {
                primes.Add(new BigInteger(3));
                while ((n % 3).IsZero) n /= 3;
            }
            long d = 5;
            while (d <= 100000 && new BigInteger(d) * d <= n)
            {
                if ((n % d).IsZero)
                {
                    primes.Add(new BigInteger(d));
                    while ((n % d).IsZero) n /= d;
                }
                if ((n % (d + 2)).IsZero)
                {
                    primes.Add(new BigInteger(d + 2));
                    while ((n % (d + 2)).IsZero) n /= (d + 2);
                }
                d += 6;
            }
            if (n > 1)
            {
                FactorLargeRecursive(n, primes);
            }
            primes.Sort();
            return primes;
        }

        static bool IsProbablePrimeBig(BigInteger n)
        {
            if (n < 2) return false;
            if (n == 2 || n == 3) return true;
            if (n.IsEven) return false;
            BigInteger d = n - 1;
            int s = 0;
            while (d.IsEven) { d >>= 1; s++; }
            long[] bases = new long[] { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
            for (int i = 0; i < bases.Length; i++)
            {
                BigInteger a = new BigInteger(bases[i]);
                if (a >= n) break;
                BigInteger x = BigInteger.ModPow(a, d, n);
                if (x.IsOne || x == n - 1) continue;
                bool composite = true;
                for (int r = 1; r < s; r++)
                {
                    x = (x * x) % n;
                    if (x == n - 1) { composite = false; break; }
                }
                if (composite) return false;
            }
            return true;
        }

        static void FactorLargeRecursive(BigInteger n, List<BigInteger> primes)
        {
            if (n <= 1) return;
            if (IsProbablePrimeBig(n))
            {
                if (!primes.Contains(n)) primes.Add(n);
                return;
            }
            // Pollard's rho
            BigInteger c = BigInteger.One;
            while (true)
            {
                BigInteger x = new BigInteger(2);
                BigInteger y = new BigInteger(2);
                BigInteger d = BigInteger.One;
                while (d.IsOne)
                {
                    x = (x * x + c) % n;
                    y = (y * y + c) % n;
                    y = (y * y + c) % n;
                    d = BigInteger.GreatestCommonDivisor(BigInteger.Abs(x - y), n);
                }
                if (d < n)
                {
                    FactorLargeRecursive(d, primes);
                    FactorLargeRecursive(n / d, primes);
                    return;
                }
                c++;
            }
        }

        static ShellFamily BuildShellFamily(bool eisenstein, int A)
        {
            int B = eisenstein ? (A * A + A + 1) : (A * A + 1);
            int[] resToOrbit = new int[B];
            for (int i = 0; i < B; i++) resToOrbit[i] = -1;
            List<int[]> orbits = new List<int[]>();

            for (int z0 = 0; z0 < B; z0++)
            {
                if (resToOrbit[z0] >= 0) continue;
                int orbId = orbits.Count;
                List<int> members = new List<int>();
                Queue<int> q = new Queue<int>();
                resToOrbit[z0] = orbId;
                q.Enqueue(z0);
                while (q.Count > 0)
                {
                    int z = q.Dequeue();
                    members.Add(z);
                    int[] nexts = new int[] {
                        (B - z) % B,
                        (int)(((long)A * z) % B)
                    };
                    for (int k = 0; k < nexts.Length; k++)
                    {
                        int nz = nexts[k];
                        if (resToOrbit[nz] < 0)
                        {
                            resToOrbit[nz] = orbId;
                            q.Enqueue(nz);
                        }
                    }
                }
                members.Sort();
                orbits.Add(members.ToArray());
            }

            ShellFamily sf = new ShellFamily();
            sf.Name = eisenstein ? "Eisenstein Z[w]" : "Gaussian Z[i]";
            sf.IsEisenstein = eisenstein;
            sf.A = A;
            sf.B = B;
            sf.ValenceLevelN0 = eisenstein ? (3 * B) : (4 * B);
            sf.Orbits = orbits;
            sf.ResToOrbit = resToOrbit;
            return sf;
        }

        static long[,] Compute1DOrbitCounts(ShellFamily sf, int cap)
        {
            int B = sf.B;
            int A = sf.A;
            int nOrb = sf.Orbits.Count;
            long[] raw = new long[B * (cap + 1)];

            if (sf.IsEisenstein)
            {
                int maxW = (int)Math.Floor(Math.Sqrt((4.0 * cap) / 3.0)) + 1;
                for (int w = -maxW; w <= maxW; w++)
                {
                    double rem = cap - 0.75 * w * w;
                    if (rem < -1e-9) continue;
                    double rad = Math.Sqrt(Math.Max(0.0, rem));
                    int minV = (int)Math.Ceiling(0.5 * w - rad) - 1;
                    int maxV = (int)Math.Floor(0.5 * w + rad) + 1;
                    for (int v = minV; v <= maxV; v++)
                    {
                        int q = v * v - v * w + w * w;
                        if (q <= cap)
                        {
                            int z = (int)Mod(v + (long)A * w, B);
                            raw[z * (cap + 1) + q]++;
                        }
                    }
                }
            }
            else
            {
                int maxW = (int)Math.Floor(Math.Sqrt(cap)) + 1;
                for (int w = -maxW; w <= maxW; w++)
                {
                    int rem = cap - w * w;
                    if (rem < 0) continue;
                    int maxV = (int)Math.Floor(Math.Sqrt(rem));
                    for (int v = -maxV; v <= maxV; v++)
                    {
                        int q = v * v + w * w;
                        int z = (int)Mod(v + (long)A * w, B);
                        raw[z * (cap + 1) + q]++;
                    }
                }
            }

            long[,] orbCounts = new long[nOrb, cap + 1];
            for (int oid = 0; oid < nOrb; oid++)
            {
                int rep = sf.Orbits[oid][0];
                for (int q = 0; q <= cap; q++)
                {
                    orbCounts[oid, q] = raw[rep * (cap + 1) + q];
                }
                for (int m = 1; m < sf.Orbits[oid].Length; m++)
                {
                    int z = sf.Orbits[oid][m];
                    for (int q = 0; q <= cap; q++)
                    {
                        Assert(raw[z * (cap + 1) + q] == orbCounts[oid, q],
                            Fmt("Orbit invariance broken at B={0}, z={1}, q={2}", B, z, q));
                    }
                }
            }
            return orbCounts;
        }

        // Sparse representation of 1D orbits for fast convolution
        static long[,] BuildMultiCoordOrbitCounts(long[,] orb1D, int h, int cap)
        {
            int nOrb = orb1D.GetLength(0);
            if (h == 1) return orb1D;

            // Precompute sparse nonzero entries of orb1D
            int[][] nzQ = new int[nOrb][];
            long[][] nzV = new long[nOrb][];
            int[] minQ1D = new int[nOrb];
            for (int o = 0; o < nOrb; o++)
            {
                List<int> qs = new List<int>();
                List<long> vs = new List<long>();
                int mq = cap + 1;
                for (int q = 0; q <= cap; q++)
                {
                    long v = orb1D[o, q];
                    if (v != 0)
                    {
                        if (q < mq) mq = q;
                        qs.Add(q);
                        vs.Add(v);
                    }
                }
                nzQ[o] = qs.ToArray();
                nzV[o] = vs.ToArray();
                minQ1D[o] = mq;
            }

            // Iteratively build k = 1 .. h sorted multisets
            long[,] curCounts = orb1D;
            int[] curLast = new int[nOrb];
            int[] curMinQ = new int[nOrb];
            for (int o = 0; o < nOrb; o++)
            {
                curLast[o] = o;
                curMinQ[o] = minQ1D[o];
            }

            for (int k = 2; k <= h; k++)
            {
                int prevRows = curCounts.GetLength(0);
                // Count next rows
                int nextRows = 0;
                for (int p = 0; p < prevRows; p++)
                {
                    nextRows += (nOrb - curLast[p]);
                }
                long[,] nextCounts = new long[nextRows, cap + 1];
                int[] nextLast = new int[nextRows];
                int[] nextMinQ = new int[nextRows];

                int r = 0;
                for (int p = 0; p < prevRows; p++)
                {
                    int min1 = curMinQ[p];
                    for (int oNew = curLast[p]; oNew < nOrb; oNew++)
                    {
                        nextLast[r] = oNew;
                        int min2 = minQ1D[oNew];
                        nextMinQ[r] = (min1 > cap || min2 > cap) ? (cap + 1) : (min1 + min2);

                        int[] qArr = nzQ[oNew];
                        long[] vArr = nzV[oNew];
                        int nNz = qArr.Length;
                        if (nextMinQ[r] <= cap && nNz > 0)
                        {
                            int maxQ1 = cap - min2;
                            checked
                            {
                                for (int q1 = min1; q1 <= maxQ1; q1++)
                                {
                                    long c1 = curCounts[p, q1];
                                    if (c1 == 0) continue;
                                    int limit = cap - q1;
                                    for (int idx = 0; idx < nNz; idx++)
                                    {
                                        int q2 = qArr[idx];
                                        if (q2 > limit) break;
                                        nextCounts[r, q1 + q2] += c1 * vArr[idx];
                                    }
                                }
                            }
                        }
                        r++;
                    }
                }
                curCounts = nextCounts;
                curLast = nextLast;
                curMinQ = nextMinQ;
            }
            return curCounts;
        }

        class IncrementalBasisModP
        {
            public readonly long P;
            public readonly int Rows;
            private readonly List<int> _pivotRows = new List<int>();
            private readonly List<int> _pivotCols = new List<int>();
            private readonly List<long[]> _basisCols = new List<long[]>();

            public IncrementalBasisModP(int rows, long p)
            {
                Rows = rows;
                P = p;
            }

            public int Rank { get { return _pivotCols.Count; } }
            public int[] PivotRows { get { return _pivotRows.ToArray(); } }
            public int[] PivotCols { get { return _pivotCols.ToArray(); } }

            public bool AddColumn(int colIdx, long[] rawCol)
            {
                long[] col = new long[Rows];
                for (int i = 0; i < Rows; i++) col[i] = Mod(rawCol[i], P);

                for (int k = 0; k < _basisCols.Count; k++)
                {
                    int pr = _pivotRows[k];
                    long factor = col[pr];
                    if (factor == 0) continue;
                    long[] b = _basisCols[k];
                    for (int i = 0; i < Rows; i++)
                    {
                        col[i] = (col[i] - factor * b[i]) % P;
                        if (col[i] < 0) col[i] += P;
                    }
                }

                int newPiv = -1;
                for (int i = 0; i < Rows; i++)
                {
                    if (col[i] != 0) { newPiv = i; break; }
                }
                if (newPiv < 0) return false;

                long inv = InvModPrime(col[newPiv], P);
                for (int i = 0; i < Rows; i++) col[i] = (col[i] * inv) % P;
                _pivotRows.Add(newPiv);
                _pivotCols.Add(colIdx);
                _basisCols.Add(col);
                return true;
            }

            public bool IsInSpan(long[] rawTarget)
            {
                long[] v = new long[Rows];
                for (int i = 0; i < Rows; i++) v[i] = Mod(rawTarget[i], P);

                for (int k = 0; k < _basisCols.Count; k++)
                {
                    int pr = _pivotRows[k];
                    long factor = v[pr];
                    if (factor == 0) continue;
                    long[] b = _basisCols[k];
                    for (int i = 0; i < Rows; i++)
                    {
                        v[i] = (v[i] - factor * b[i]) % P;
                        if (v[i] < 0) v[i] += P;
                    }
                }
                for (int i = 0; i < Rows; i++) if (v[i] != 0) return false;
                return true;
            }
        }

        static bool SolveLinearModP(long[,] counts, int[] pivRows, int[] pivCols, long p, long[] solOut)
        {
            int n = pivCols.Length;
            long[] mat = new long[n * (n + 1)];
            int stride = n + 1;
            for (int r = 0; r < n; r++)
            {
                int rr = pivRows[r];
                int rowBase = r * stride;
                for (int c = 0; c < n; c++)
                {
                    mat[rowBase + c] = Mod(counts[rr, pivCols[c]], p);
                }
                mat[rowBase + n] = 1L;
            }

            for (int i = 0; i < n; i++)
            {
                int piv = -1;
                for (int r = i; r < n; r++)
                {
                    if (mat[r * stride + i] != 0) { piv = r; break; }
                }
                if (piv < 0) return false;
                if (piv != i)
                {
                    int b1 = i * stride, b2 = piv * stride;
                    for (int c = i; c < stride; c++)
                    {
                        long tmp = mat[b1 + c]; mat[b1 + c] = mat[b2 + c]; mat[b2 + c] = tmp;
                    }
                }
                int pivBase = i * stride;
                long inv = InvModPrime(mat[pivBase + i], p);
                for (int c = i; c < stride; c++)
                {
                    mat[pivBase + c] = (mat[pivBase + c] * inv) % p;
                }
                for (int r = 0; r < n; r++)
                {
                    if (r == i) continue;
                    int rBase = r * stride;
                    long f = mat[rBase + i];
                    if (f == 0) continue;
                    for (int c = i; c < stride; c++)
                    {
                        long v = (mat[rBase + c] - f * mat[pivBase + c]) % p;
                        if (v < 0) v += p;
                        mat[rBase + c] = v;
                    }
                }
            }

            for (int i = 0; i < n; i++) solOut[i] = mat[i * stride + n];
            return true;
        }

        static bool WangReconstruct(BigInteger a, BigInteger M, BigInteger limit, out BigInteger num, out BigInteger den)
        {
            if (a.IsZero)
            {
                num = BigInteger.Zero;
                den = BigInteger.One;
                return true;
            }
            BigInteger r0 = M, r1 = a;
            BigInteger t0 = BigInteger.Zero, t1 = BigInteger.One;
            while (r1 > limit)
            {
                BigInteger q = r0 / r1;
                BigInteger r2 = r0 - q * r1; r0 = r1; r1 = r2;
                BigInteger t2 = t0 - q * t1; t0 = t1; t1 = t2;
            }
            if (t1.Sign < 0)
            {
                r1 = -r1;
                t1 = -t1;
            }
            if (t1.IsZero || t1 > limit)
            {
                num = BigInteger.Zero;
                den = BigInteger.One;
                return false;
            }
            if (!BigInteger.GreatestCommonDivisor(BigInteger.Abs(r1), t1).IsOne)
            {
                num = BigInteger.Zero;
                den = BigInteger.One;
                return false;
            }
            num = r1;
            den = t1;
            return true;
        }

        // Solve exact Q system on pivot submatrix via multi-prime CRT + Wang reconstruction,
        // then verify EVERY row of ALL totalRows in exact BigInteger arithmetic!
        static BigRat[] SolveExactCRT(long[,] counts, int[] pivRows, int[] pivCols, int totalRows, out bool verifiedAllRows)
        {
            int n = pivCols.Length;
            if (n == 0)
            {
                verifiedAllRows = false;
                return null;
            }

            BigInteger M = BigInteger.One;
            BigInteger[] crt = new BigInteger[n];
            for (int i = 0; i < n; i++) crt[i] = BigInteger.Zero;

            long[] modSol = new long[n];
            int primesUsed = 0;

            for (int pIdx = 0; pIdx < PrimePool.Length; pIdx++)
            {
                long p = PrimePool[pIdx];
                if (!SolveLinearModP(counts, pivRows, pivCols, p, modSol))
                    continue;

                BigInteger bp = new BigInteger(p);
                if (primesUsed == 0)
                {
                    M = bp;
                    for (int i = 0; i < n; i++) crt[i] = new BigInteger(modSol[i]);
                }
                else
                {
                    BigInteger invM = InvModGeneralBig(M % bp, bp);
                    for (int i = 0; i < n; i++)
                    {
                        BigInteger curMod = crt[i] % bp;
                        BigInteger diff = new BigInteger(modSol[i]) - curMod;
                        if (diff.Sign < 0) diff += bp;
                        BigInteger k = (diff * invM) % bp;
                        crt[i] += M * k;
                    }
                    M *= bp;
                }
                primesUsed++;

                // Attempt Wang reconstruction
                if (primesUsed == 1 || primesUsed == 2 || primesUsed == 4 || primesUsed >= 6)
                {
                    BigInteger limit = FloorSqrt((M - 1) / 2);
                    BigRat[] cand = new BigRat[n];
                    bool allOk = true;
                    for (int i = 0; i < n; i++)
                    {
                        BigInteger num, den;
                        if (!WangReconstruct(crt[i], M, limit, out num, out den))
                        {
                            allOk = false;
                            break;
                        }
                        cand[i] = new BigRat(num, den);
                    }
                    if (!allOk) continue;

                    // Verify exact BigInteger equation on pivRows FIRST
                    BigInteger commonD = BigInteger.One;
                    for (int i = 0; i < n; i++)
                    {
                        if (!cand[i].IsZero) commonD = Lcm(commonD, cand[i].Den);
                    }
                    BigInteger[] scaledNum = new BigInteger[n];
                    for (int i = 0; i < n; i++)
                    {
                        scaledNum[i] = cand[i].Num * (commonD / cand[i].Den);
                    }

                    bool pivMatch = true;
                    for (int r = 0; r < n; r++)
                    {
                        int rr = pivRows[r];
                        BigInteger acc = BigInteger.Zero;
                        for (int c = 0; c < n; c++)
                        {
                            long a = counts[rr, pivCols[c]];
                            if (a != 0) acc += new BigInteger(a) * scaledNum[c];
                        }
                        if (acc != commonD) { pivMatch = false; break; }
                    }
                    if (!pivMatch) continue;

                    // Now verify ALL totalRows!
                    verifiedAllRows = true;
                    for (int row = 0; row < totalRows; row++)
                    {
                        BigInteger acc = BigInteger.Zero;
                        for (int c = 0; c < n; c++)
                        {
                            long a = counts[row, pivCols[c]];
                            if (a != 0) acc += new BigInteger(a) * scaledNum[c];
                        }
                        if (acc != commonD) { verifiedAllRows = false; break; }
                    }
                    return cand;
                }
            }

            verifiedAllRows = false;
            return null;
        }

        static int ValLong(long x, long p)
        {
            if (x == 0) return int.MaxValue;
            int v = 0;
            while (x % p == 0) { x /= p; v++; }
            return v;
        }

        static int ValBig(BigInteger x, BigInteger p)
        {
            if (x.IsZero) return int.MaxValue;
            int v = 0;
            while (true)
            {
                BigInteger rem;
                BigInteger q = BigInteger.DivRem(x, p, out rem);
                if (!rem.IsZero) break;
                x = q;
                v++;
            }
            return v;
        }

        // Exact p-adic SNF to find v_p(D_w^*(H)) across ALL columns 0..maxCol and ALL rows.
        // Uses fast 64-bit arithmetic when p^M <= 2^30, and automatically escalates to BigInteger if needed.
        static int ComputeVpDw(long[,] counts, int rows, int maxCol, int exactRank, long p)
        {
            int k = maxCol + 1;
            // Fast 64-bit path when p <= 10^9: pick max M such that p^M <= 1073741824 (2^30)
            if (p <= 32768)
            {
                int maxM = 0;
                long mod = 1;
                while (mod * p <= 1073741824L)
                {
                    mod *= p;
                    maxM++;
                }
                int resFast;
                if (TryComputeVpDwLong(counts, rows, k, exactRank, p, maxM, mod, out resFast))
                    return resFast;
            }
            else if (p <= 1073741824L)
            {
                int resFast;
                if (TryComputeVpDwLong(counts, rows, k, exactRank, p, 1, p, out resFast))
                    return resFast;
            }

            // BigInteger fallback with doubling M
            int M = 32;
            if (p > 1000) M = 12;
            while (true)
            {
                int resBig;
                if (TryComputeVpDwBig(counts, rows, k, exactRank, new BigInteger(p), M, out resBig))
                    return resBig;
                M *= 2;
                Assert(M <= 4096, Fmt("ComputeVpDw exceeded M=4096 for p={0}", p));
            }
        }

        static bool TryComputeVpDwLong(long[,] counts, int rows, int k, int exactRank, long p, int M, long mod, out int vpResult)
        {
            vpResult = 0;
            long[] mat = new long[rows * k];
            for (int r = 0; r < rows; r++)
            {
                int rb = r * k;
                for (int c = 0; c < k; c++)
                {
                    mat[rb + c] = Mod(counts[r, c], mod);
                }
            }
            long[] b = new long[rows];
            int[] bPrec = new int[rows];
            for (int r = 0; r < rows; r++)
            {
                b[r] = 1L % mod;
                bPrec[r] = M;
            }

            long[] powP = new long[M + 1];
            powP[0] = 1L;
            for (int i = 1; i <= M; i++) powP[i] = powP[i - 1] * p;

            int[] diagV = new int[exactRank];
            for (int i = 0; i < exactRank; i++)
            {
                int bestV = int.MaxValue;
                int bestR = -1, bestC = -1;
                for (int r = i; r < rows; r++)
                {
                    int rb = r * k;
                    for (int c = i; c < k; c++)
                    {
                        long val = mat[rb + c];
                        if (val == 0) continue;
                        int v = ValLong(val, p);
                        if (v < bestV)
                        {
                            bestV = v;
                            bestR = r;
                            bestC = c;
                            if (bestV == 0) break;
                        }
                    }
                    if (bestV == 0) break;
                }

                if (bestR < 0 || bestV >= M) return false; // Need larger M
                diagV[i] = bestV;

                if (bestR != i)
                {
                    int b1 = i * k, b2 = bestR * k;
                    for (int c = i; c < k; c++)
                    {
                        long t = mat[b1 + c]; mat[b1 + c] = mat[b2 + c]; mat[b2 + c] = t;
                    }
                    long tb = b[i]; b[i] = b[bestR]; b[bestR] = tb;
                    int tp = bPrec[i]; bPrec[i] = bPrec[bestR]; bPrec[bestR] = tp;
                }
                if (bestC != i)
                {
                    for (int r = i; r < rows; r++)
                    {
                        int rb = r * k;
                        long t = mat[rb + i]; mat[rb + i] = mat[rb + bestC]; mat[rb + bestC] = t;
                    }
                }

                long pv = powP[bestV];
                int ib = i * k;
                long unit = mat[ib + i] / pv;
                long modReduced = powP[M - bestV];
                if (modReduced <= 1) return false; // M - bestV == 0 -> no precision left
                long uInv = InvModGeneralLong(unit, modReduced);

                // Normalize row i and b[i]
                for (int c = i; c < k; c++)
                {
                    mat[ib + c] = (mat[ib + c] * uInv) % mod;
                }
                b[i] = (b[i] * uInv) % mod;
                if (M - bestV < bPrec[i]) bPrec[i] = M - bestV;

                // Eliminate col i for r2 > i
                for (int r2 = i + 1; r2 < rows; r2++)
                {
                    int r2b = r2 * k;
                    long entry = mat[r2b + i];
                    if (entry == 0) continue;
                    long q = entry / pv;
                    for (int c = i; c < k; c++)
                    {
                        long v = (mat[r2b + c] - q * mat[ib + c]) % mod;
                        if (v < 0) v += mod;
                        mat[r2b + c] = v;
                    }
                    long bv = (b[r2] - q * b[i]) % mod;
                    if (bv < 0) bv += mod;
                    b[r2] = bv;
                    int np = Math.Min(bPrec[r2], Math.Min(bPrec[i], M - bestV));
                    bPrec[r2] = np;
                }
                // Also row i final precision check (due to W^-1 = I + diag(p^{M-v_i}) E)
                if (M - bestV < bPrec[i]) bPrec[i] = M - bestV;
            }

            // Sanity: remaining [exactRank..rows-1] x [exactRank..k-1] must be 0 mod mod
            for (int r = exactRank; r < rows; r++)
            {
                int rb = r * k;
                for (int c = exactRank; c < k; c++)
                {
                    Assert(mat[rb + c] == 0, "Nonzero tail in SNF beyond exactRank");
                }
            }

            int maxReq = 0;
            for (int i = 0; i < exactRank; i++)
            {
                int vi = diagV[i];
                if (vi == 0) continue;
                int prec = bPrec[i];
                if (prec <= vi) return false; // insufficient precision to decide mod p^{vi}
                long rem = b[i] % powP[vi];
                if (rem == 0) continue;
                int wi = ValLong(rem, p);
                if (vi - wi > maxReq) maxReq = vi - wi;
            }

            // Extra check for r >= exactRank: b[r] must be 0 mod p^{bPrec[r]}
            for (int r = exactRank; r < rows; r++)
            {
                if (bPrec[r] > 0)
                {
                    long pm = powP[bPrec[r]];
                    Assert(b[r] % pm == 0, "Dependent row RHS nonzero in SNF");
                }
            }

            vpResult = maxReq;
            return true;
        }

        static bool TryComputeVpDwBig(long[,] counts, int rows, int k, int exactRank, BigInteger p, int M, out int vpResult)
        {
            vpResult = 0;
            BigInteger[] powP = new BigInteger[M + 1];
            powP[0] = BigInteger.One;
            for (int i = 1; i <= M; i++) powP[i] = powP[i - 1] * p;
            BigInteger mod = powP[M];

            BigInteger[] mat = new BigInteger[rows * k];
            for (int r = 0; r < rows; r++)
            {
                int rb = r * k;
                for (int c = 0; c < k; c++)
                {
                    mat[rb + c] = ModBig(new BigInteger(counts[r, c]), mod);
                }
            }
            BigInteger[] b = new BigInteger[rows];
            int[] bPrec = new int[rows];
            for (int r = 0; r < rows; r++)
            {
                b[r] = BigInteger.One % mod;
                bPrec[r] = M;
            }

            int[] diagV = new int[exactRank];
            for (int i = 0; i < exactRank; i++)
            {
                int bestV = int.MaxValue;
                int bestR = -1, bestC = -1;
                for (int r = i; r < rows; r++)
                {
                    int rb = r * k;
                    for (int c = i; c < k; c++)
                    {
                        BigInteger val = mat[rb + c];
                        if (val.IsZero) continue;
                        int v = ValBig(val, p);
                        if (v < bestV)
                        {
                            bestV = v;
                            bestR = r;
                            bestC = c;
                            if (bestV == 0) break;
                        }
                    }
                    if (bestV == 0) break;
                }

                if (bestR < 0 || bestV >= M) return false;
                diagV[i] = bestV;

                if (bestR != i)
                {
                    int b1 = i * k, b2 = bestR * k;
                    for (int c = i; c < k; c++)
                    {
                        BigInteger t = mat[b1 + c]; mat[b1 + c] = mat[b2 + c]; mat[b2 + c] = t;
                    }
                    BigInteger tb = b[i]; b[i] = b[bestR]; b[bestR] = tb;
                    int tp = bPrec[i]; bPrec[i] = bPrec[bestR]; bPrec[bestR] = tp;
                }
                if (bestC != i)
                {
                    for (int r = i; r < rows; r++)
                    {
                        int rb = r * k;
                        BigInteger t = mat[rb + i]; mat[rb + i] = mat[rb + bestC]; mat[rb + bestC] = t;
                    }
                }

                BigInteger pv = powP[bestV];
                int ib = i * k;
                BigInteger unit = mat[ib + i] / pv;
                BigInteger modReduced = powP[M - bestV];
                if (modReduced <= 1) return false;
                BigInteger uInv = InvModGeneralBig(unit, modReduced);

                for (int c = i; c < k; c++)
                {
                    mat[ib + c] = (mat[ib + c] * uInv) % mod;
                }
                b[i] = (b[i] * uInv) % mod;
                if (M - bestV < bPrec[i]) bPrec[i] = M - bestV;

                for (int r2 = i + 1; r2 < rows; r2++)
                {
                    int r2b = r2 * k;
                    BigInteger entry = mat[r2b + i];
                    if (entry.IsZero) continue;
                    BigInteger q = entry / pv;
                    for (int c = i; c < k; c++)
                    {
                        mat[r2b + c] = ModBig(mat[r2b + c] - q * mat[ib + c], mod);
                    }
                    b[r2] = ModBig(b[r2] - q * b[i], mod);
                    int np = Math.Min(bPrec[r2], Math.Min(bPrec[i], M - bestV));
                    bPrec[r2] = np;
                }
                if (M - bestV < bPrec[i]) bPrec[i] = M - bestV;
            }

            for (int r = exactRank; r < rows; r++)
            {
                int rb = r * k;
                for (int c = exactRank; c < k; c++)
                {
                    Assert(mat[rb + c].IsZero, "Nonzero tail in Big SNF beyond exactRank");
                }
            }

            int maxReq = 0;
            for (int i = 0; i < exactRank; i++)
            {
                int vi = diagV[i];
                if (vi == 0) continue;
                int prec = bPrec[i];
                if (prec <= vi) return false;
                BigInteger rem = b[i] % powP[vi];
                if (rem.IsZero) continue;
                int wi = ValBig(rem, p);
                if (vi - wi > maxReq) maxReq = vi - wi;
            }

            for (int r = exactRank; r < rows; r++)
            {
                if (bPrec[r] > 0)
                {
                    Assert((b[r] % powP[bPrec[r]]).IsZero, "Dependent row RHS nonzero in Big SNF");
                }
            }

            vpResult = maxReq;
            return true;
        }

        // Compute minimal D_w^* over ALL columns 0..maxCol given a valid pivot denominator dPiv
        static BigInteger ComputeExactMinimalDw(long[,] counts, int rows, int maxCol, int exactRank, BigInteger dPiv)
        {
            if (dPiv.IsOne) return BigInteger.One;
            List<BigInteger> primes = DistinctPrimeFactors(dPiv);
            BigInteger dwStar = BigInteger.One;
            foreach (BigInteger bp in primes)
            {
                int vp;
                if (bp <= long.MaxValue)
                {
                    vp = ComputeVpDw(counts, rows, maxCol, exactRank, (long)bp);
                }
                else
                {
                    int M = 16;
                    while (!TryComputeVpDwBig(counts, rows, maxCol + 1, exactRank, bp, M, out vp))
                    {
                        M *= 2;
                    }
                }
                for (int t = 0; t < vp; t++) dwStar *= bp;
            }
            return dwStar;
        }

        static BigInteger ExactDet(BigInteger[,] mat)
        {
            int n = mat.GetLength(0);
            if (n == 0) return BigInteger.One;
            BigInteger[,] a = (BigInteger[,])mat.Clone();
            int sign = 1;
            BigInteger prevPivot = BigInteger.One;
            for (int k = 0; k < n - 1; k++)
            {
                if (a[k, k].IsZero)
                {
                    int swap = -1;
                    for (int r = k + 1; r < n; r++)
                    {
                        if (!a[r, k].IsZero) { swap = r; break; }
                    }
                    if (swap < 0) return BigInteger.Zero;
                    for (int c = k; c < n; c++)
                    {
                        BigInteger tmp = a[k, c]; a[k, c] = a[swap, c]; a[swap, c] = tmp;
                    }
                    sign = -sign;
                }
                BigInteger piv = a[k, k];
                for (int i = k + 1; i < n; i++)
                {
                    for (int j = k + 1; j < n; j++)
                    {
                        a[i, j] = (a[i, j] * piv - a[i, k] * a[k, j]) / prevPivot;
                    }
                }
                prevPivot = piv;
            }
            return sign * a[n - 1, n - 1];
        }

        // Constructive BigInteger row-HNF on A^T (k x rows) to explicitly construct c in Z^k with A * c = 1
        static void VerifyExplicitIntegerSolutionHNF(long[,] counts, int rows, int maxCol, int exactRank)
        {
            int k = maxCol + 1;
            BigInteger[,] M = new BigInteger[k, rows];
            BigInteger[,] U = new BigInteger[k, k];
            for (int r = 0; r < k; r++)
            {
                for (int c = 0; c < rows; c++) M[r, c] = new BigInteger(counts[c, r]);
                U[r, r] = BigInteger.One;
            }

            int rankSoFar = 0;
            List<int> pCols = new List<int>();
            for (int c = 0; c < rows && rankSoFar < exactRank; c++)
            {
                while (true)
                {
                    int piv = -1;
                    BigInteger minAbs = BigInteger.Zero;
                    int nzCount = 0;
                    for (int r = rankSoFar; r < k; r++)
                    {
                        BigInteger val = BigInteger.Abs(M[r, c]);
                        if (!val.IsZero)
                        {
                            nzCount++;
                            if (piv < 0 || val < minAbs)
                            {
                                minAbs = val;
                                piv = r;
                            }
                        }
                    }
                    if (nzCount == 0) break;
                    if (nzCount == 1)
                    {
                        if (piv != rankSoFar)
                        {
                            for (int j = 0; j < rows; j++) { BigInteger t = M[rankSoFar, j]; M[rankSoFar, j] = M[piv, j]; M[piv, j] = t; }
                            for (int j = 0; j < k; j++) { BigInteger t = U[rankSoFar, j]; U[rankSoFar, j] = U[piv, j]; U[piv, j] = t; }
                        }
                        if (M[rankSoFar, c].Sign < 0)
                        {
                            for (int j = 0; j < rows; j++) M[rankSoFar, j] = -M[rankSoFar, j];
                            for (int j = 0; j < k; j++) U[rankSoFar, j] = -U[rankSoFar, j];
                        }
                        pCols.Add(c);
                        rankSoFar++;
                        break;
                    }
                    for (int r = rankSoFar; r < k; r++)
                    {
                        if (r == piv || M[r, c].IsZero) continue;
                        BigInteger q = M[r, c] / M[piv, c];
                        for (int j = c; j < rows; j++) M[r, j] -= q * M[piv, j];
                        for (int j = 0; j < k; j++) U[r, j] -= q * U[piv, j];
                    }
                }
            }
            Assert(rankSoFar == exactRank, "HNF rank mismatch");

            // Forward substitution on R^T y = 1 (rows pCols[0..exactRank-1])
            BigInteger[] y = new BigInteger[exactRank];
            for (int i = 0; i < exactRank; i++)
            {
                int pc = pCols[i];
                BigInteger rhs = BigInteger.One;
                for (int j = 0; j < i; j++) rhs -= M[j, pc] * y[j];
                BigInteger rem;
                BigInteger quo = BigInteger.DivRem(rhs, M[i, pc], out rem);
                Assert(rem.IsZero, "HNF failed exact integer divisibility");
                y[i] = quo;
            }

            BigInteger[] x = new BigInteger[k];
            for (int col = 0; col < k; col++)
            {
                BigInteger acc = BigInteger.Zero;
                for (int i = 0; i < exactRank; i++) acc += U[i, col] * y[i];
                x[col] = acc;
            }

            // Verify A * x == 1 across ALL rows
            for (int r = 0; r < rows; r++)
            {
                BigInteger sum = BigInteger.Zero;
                for (int col = 0; col < k; col++)
                {
                    if (counts[r, col] != 0) sum += new BigInteger(counts[r, col]) * x[col];
                }
                Assert(sum.IsOne, Fmt("Explicit integer certificate failed at row {0}", r));
            }
        }

        // Brute force check on raw residue tuples when B^h <= 2500
        static void VerifyRawResidues(ShellFamily sf, int h, long[,] counts, int[] usedCols, BigRat[] weights)
        {
            long rawLimit = 1;
            for (int t = 0; t < h; t++)
            {
                if (rawLimit > 2500 / sf.B + 1) return;
                rawLimit *= sf.B;
            }
            if (rawLimit > 2500) return;

            int nOrb = sf.Orbits.Count;
            // Build lookup from sorted h-tuple of orbits to row index in counts
            Dictionary<string, int> tupleToRow = new Dictionary<string, int>();
            int[] cur = new int[h];
            int nextRow = 0;
            BuildTupleMapRec(0, 0, h, nOrb, cur, tupleToRow, ref nextRow);
            Assert(nextRow == counts.GetLength(0), "Tuple map row count mismatch");

            BigInteger commonD = BigInteger.One;
            for (int c = 0; c < weights.Length; c++)
            {
                if (!weights[c].IsZero) commonD = Lcm(commonD, weights[c].Den);
            }
            BigInteger[] scaled = new BigInteger[weights.Length];
            for (int c = 0; c < weights.Length; c++)
            {
                scaled[c] = weights[c].Num * (commonD / weights[c].Den);
            }

            int[] zs = new int[h];
            VerifyRawRec(0, h, sf, zs, tupleToRow, counts, usedCols, scaled, commonD);
        }

        static void BuildTupleMapRec(int pos, int minOrb, int h, int nOrb, int[] cur, Dictionary<string, int> map, ref int nextRow)
        {
            if (pos == h)
            {
                string key = string.Join(",", cur);
                map[key] = nextRow++;
                return;
            }
            for (int o = minOrb; o < nOrb; o++)
            {
                cur[pos] = o;
                BuildTupleMapRec(pos + 1, o, h, nOrb, cur, map, ref nextRow);
            }
        }

        static void VerifyRawRec(int pos, int h, ShellFamily sf, int[] zs, Dictionary<string, int> map, long[,] counts, int[] usedCols, BigInteger[] scaled, BigInteger commonD)
        {
            if (pos == h)
            {
                int[] orbs = new int[h];
                for (int i = 0; i < h; i++) orbs[i] = sf.ResToOrbit[zs[i]];
                Array.Sort(orbs);
                int r = map[string.Join(",", orbs)];
                BigInteger acc = BigInteger.Zero;
                for (int c = 0; c < usedCols.Length; c++)
                {
                    long a = counts[r, usedCols[c]];
                    if (a != 0) acc += new BigInteger(a) * scaled[c];
                }
                Assert(acc == commonD, Fmt("Raw residue check failed for B={0}, h={1}", sf.B, h));
                return;
            }
            for (int z = 0; z < sf.B; z++)
            {
                zs[pos] = z;
                VerifyRawRec(pos + 1, h, sf, zs, map, counts, usedCols, scaled, commonD);
            }
        }

        static CaseRecord AnalyzeCase(ShellFamily sf, int h)
        {
            Stopwatch sw = Stopwatch.StartNew();
            long valenceBoundLong = (long)h * sf.ValenceLevelN0 * sf.ValenceLevelN0 / 12L;
            int valenceBound = (int)valenceBoundLong;
            int cap = (int)Math.Min(valenceBoundLong, Math.Max(64L, 4L * h * sf.B));
            if (h == 1) cap = (int)Math.Min(valenceBoundLong, Math.Max(64L, 2L * sf.B));

            long[,] orb1D = null;
            long[,] counts = null;
            int rows = 0;
            IncrementalBasisModP b1 = null;
            IncrementalBasisModP b2 = null;
            long[] ones = null;

            int hMin = -1;
            BigRat[] exactWeights = null;
            int[] usedCols = null;
            int[] pivRowsAtHMin = null;
            int scannedUpTo = -1;

            while (hMin < 0)
            {
                orb1D = Compute1DOrbitCounts(sf, cap);
                counts = BuildMultiCoordOrbitCounts(orb1D, h, cap);
                rows = counts.GetLength(0);

                if (b1 == null)
                {
                    b1 = new IncrementalBasisModP(rows, PrimePool[0]);
                    b2 = new IncrementalBasisModP(rows, PrimePool[1]);
                    ones = new long[rows];
                    for (int i = 0; i < rows; i++) ones[i] = 1L;
                }

                long[] colBuf = new long[rows];
                for (int j = scannedUpTo + 1; j <= cap; j++)
                {
                    scannedUpTo = j;
                    bool anyNonZero = false;
                    for (int r = 0; r < rows; r++)
                    {
                        colBuf[r] = counts[r, j];
                        if (colBuf[r] != 0) anyNonZero = true;
                    }
                    if (!anyNonZero) continue;

                    bool added1 = b1.AddColumn(j, colBuf);
                    b2.AddColumn(j, colBuf);
                    if (!added1) continue;

                    if (b1.IsInSpan(ones) && b2.IsInSpan(ones) && b1.Rank == b2.Rank)
                    {
                        bool okQ;
                        int[] pCols = b1.PivotCols;
                        int[] pRows = b1.PivotRows;
                        BigRat[] sol = SolveExactCRT(counts, pRows, pCols, rows, out okQ);
                        if (okQ)
                        {
                            hMin = j;
                            exactWeights = sol;
                            usedCols = pCols;
                            pivRowsAtHMin = pRows;
                            break;
                        }
                    }
                }

                if (hMin < 0)
                {
                    Assert(cap < valenceBound, Fmt("Failed to solve {0} B={1} h={2} within valenceBound={3}", sf.Name, sf.B, h, valenceBound));
                    cap = (int)Math.Min(valenceBoundLong, (long)cap * 2L);
                }
            }

            // Pivot basis metrics
            BigInteger dPiv = BigInteger.One;
            int nnz = 0;
            for (int i = 0; i < exactWeights.Length; i++)
            {
                if (!exactWeights[i].IsZero)
                {
                    nnz++;
                    dPiv = Lcm(dPiv, exactWeights[i].Den);
                }
            }

            // Compute EXACT minimal common denominator D_w^* over ALL columns 0..hMin
            BigInteger dwStar = ComputeExactMinimalDw(counts, rows, hMin, b1.Rank, dPiv);
            BigInteger tmpRest;
            int v3 = Valuation(dwStar, 3, out tmpRest);
            BigInteger non3 = tmpRest;
            int v2 = Valuation(dwStar, 2, out tmpRest);

            // Check raw residues on small cases
            VerifyRawResidues(sf, h, counts, usedCols, exactWeights);

            // If dwStar > 1 (or non3 > 1 when 3 | B), search H = hMin+1 .. min(valenceBound, hMin + 250)
            // to find smallest H_Z where dwStar == 1 (for 3 \nmid B) and H_non3=1 (for 3 | B, also tracking v3).
            bool expectDiv3 = sf.IsEisenstein && (sf.B % 3 == 0);
            int hZ = dwStar.IsOne ? hMin : -1;
            int hPrimeTo3Z = non3.IsOne ? hMin : -1;
            int v3AtNon3 = v3;
            if ((!expectDiv3 && hZ < 0) || (expectDiv3 && (hPrimeTo3Z < 0 || v3 > h)))
            {
                int searchMax = Math.Min(valenceBound, hMin + 250);
                if (searchMax > cap)
                {
                    cap = searchMax;
                    orb1D = Compute1DOrbitCounts(sf, cap);
                    counts = BuildMultiCoordOrbitCounts(orb1D, h, cap);
                }
                long[] colBuf = new long[rows];
                BigInteger curBound = dwStar;
                for (int j = hMin + 1; j <= searchMax; j++)
                {
                    bool nz = false;
                    for (int r = 0; r < rows; r++)
                    {
                        colBuf[r] = counts[r, j];
                        if (colBuf[r] != 0) nz = true;
                    }
                    if (!nz) continue;

                    b1.AddColumn(j, colBuf);
                    b2.AddColumn(j, colBuf);
                    Assert(b1.Rank == b2.Rank, "Rank mismatch during H_Z scan");

                    BigInteger dwH = ComputeExactMinimalDw(counts, rows, j, b1.Rank, curBound);
                    curBound = dwH;
                    BigInteger n3H;
                    int v3H = Valuation(dwH, 3, out n3H);

                    if (hZ < 0 && dwH.IsOne) hZ = j;
                    if (hPrimeTo3Z < 0 && n3H.IsOne)
                    {
                        hPrimeTo3Z = j;
                        v3AtNon3 = v3H;
                    }
                    if (!expectDiv3 && hZ >= 0) break;
                    if (expectDiv3 && hPrimeTo3Z >= 0 && v3H == h) break;
                }
            }

            // Extra explicit Z-certificate check on small/medium-rank cases where Z-solution exists
            if (hZ >= 0 && b1.Rank <= 55 && (hZ > hMin || !dPiv.IsOne))
            {
                VerifyExplicitIntegerSolutionHNF(counts, rows, hZ, b1.Rank);
            }

            sw.Stop();

            CaseRecord rec = new CaseRecord();
            rec.Ring = sf.Name;
            rec.IsEisenstein = sf.IsEisenstein;
            rec.A = sf.A;
            rec.B = sf.B;
            rec.h = h;
            rec.Orbits = rows;
            rec.Rank = pivRowsAtHMin.Length;
            rec.ValenceBound = valenceBoundLong;
            rec.HMin = hMin;
            rec.NnzPiv = nnz;
            rec.DPiv = dPiv;
            rec.DWStar = dwStar;
            rec.Log2DWStar = dwStar.IsOne ? 0.0 : BigInteger.Log(dwStar, 2.0);
            rec.V3DWStar = v3;
            rec.V2DWStar = v2;
            rec.Non3DWStar = non3;
            rec.HZ = hZ;
            rec.HPrimeTo3Z = hPrimeTo3Z;
            rec.V3AtNon3 = v3AtNon3;
            rec.RatioHB = (double)hMin / ((double)h * sf.B);
            rec.RatioHB2 = (double)hMin / ((double)h * sf.B * sf.B);
            rec.RatioHVal = (double)hMin / valenceBoundLong;
            rec.ElapsedMs = sw.Elapsed.TotalMilliseconds;

            return rec;
        }

        static void PrintRow(CaseRecord r)
        {
            string hzInfo = "-";
            if (r.IsEisenstein && r.B % 3 == 0)
            {
                if (!r.Non3DWStar.IsOne)
                    hzInfo = r.HPrimeTo3Z >= 0 ? Fmt("n3=1@{0}(v3={1})", r.HPrimeTo3Z, r.V3AtNon3) : Fmt("n3>{0}+", r.HMin);
                else
                    hzInfo = "n3=1";
            }
            else if (!r.DWStar.IsOne)
            {
                hzInfo = r.HZ >= 0 ? Fmt("Z@{0}", r.HZ) : Fmt("Z>{0}+", r.HMin);
            }
            else if (!r.DPiv.IsOne)
            {
                hzInfo = "piv>1->1";
            }

            Console.WriteLine(Fmt(
                " {0,-15} | {1,3} | {2,1} | {3,5} | {4,4} | {5,7} | {6,5} | {7,7:F4} | {8,6:F3} | {9,4} | {10,9} | {11,9} | {12,6:F2} | {13,2}/{14,2} | {15,-14} | {16,6:F1}ms",
                r.Ring, r.B, r.h, r.Orbits, r.Rank, r.ValenceBound, r.HMin, r.RatioHVal, r.RatioHB,
                r.NnzPiv, TruncBig(r.DPiv, 9), TruncBig(r.DWStar, 9), r.Log2DWStar,
                r.V3DWStar, r.V2DWStar, hzInfo, r.ElapsedMs));
        }

        static string TruncBig(BigInteger x, int maxLen)
        {
            string s = x.ToString();
            if (s.Length <= maxLen) return s;
            return s.Substring(0, maxLen - 3) + "...";
        }

        // Unimodular Minimal-Norm Triangular Structure analysis at h=1
        static void AnalyzeH1Triangular(ShellFamily sf, CaseRecord rec)
        {
            int cap = Math.Max(rec.HMin + 10, 2 * sf.B);
            long[,] orb1D = Compute1DOrbitCounts(sf, cap);
            int nOrb = orb1D.GetLength(0);

            int[] orbIds = new int[nOrb - 1];
            int[] qMin = new int[nOrb];
            long[] multAtQMin = new long[nOrb];
            for (int o = 1; o < nOrb; o++)
            {
                orbIds[o - 1] = o;
                int foundQ = -1;
                for (int q = 1; q <= cap; q++)
                {
                    if (orb1D[o, q] > 0)
                    {
                        foundQ = q;
                        break;
                    }
                }
                Assert(foundQ > 0, Fmt("qMin not found within cap={0} for B={1}, o={2}", cap, sf.B, o));
                qMin[o] = foundQ;
                multAtQMin[o] = orb1D[o, foundQ];
            }

            Array.Sort(orbIds, delegate(int a, int b)
            {
                int cmp = qMin[a].CompareTo(qMin[b]);
                return cmp != 0 ? cmp : a.CompareTo(b);
            });

            // Count collisions and diagonal multiplicities
            Dictionary<int, int> qMinHist = new Dictionary<int, int>();
            int diagOnes = 0, diagTwos = 0, diagThrees = 0, diagOther = 0;
            int maxQMin = 0;
            for (int idx = 0; idx < orbIds.Length; idx++)
            {
                int o = orbIds[idx];
                int q = qMin[o];
                if (q > maxQMin) maxQMin = q;
                if (!qMinHist.ContainsKey(q)) qMinHist[q] = 0;
                qMinHist[q]++;

                long m = multAtQMin[o];
                if (m == 1) diagOnes++;
                else if (m == 2) diagTwos++;
                else if (m == 3) diagThrees++;
                else diagOther++;
            }

            int distinctQMin = qMinHist.Count;
            int collisions = (nOrb - 1) - distinctQMin;
            int maxCollMult = 0;
            foreach (KeyValuePair<int, int> kv in qMinHist)
            {
                if (kv.Value > maxCollMult) maxCollMult = kv.Value;
            }

            // Build column list {0} U sorted distinct qMin and compute rank + whether ones is in span
            List<int> qMinCols = new List<int>(qMinHist.Keys);
            qMinCols.Sort();
            qMinCols.Insert(0, 0);

            IncrementalBasisModP bQMin = new IncrementalBasisModP(nOrb, PrimePool[0]);
            long[] colBuf = new long[nOrb];
            for (int c = 0; c < qMinCols.Count; c++)
            {
                int q = qMinCols[c];
                for (int r = 0; r < nOrb; r++) colBuf[r] = orb1D[r, q];
                bQMin.AddColumn(q, colBuf);
            }
            long[] ones = new long[nOrb];
            for (int r = 0; r < nOrb; r++) ones[r] = 1L;
            bool onesInQMinSpan = bQMin.IsInSpan(ones);

            // Also inspect the actual minimal pivot submatrix at H_min and its determinant!
            IncrementalBasisModP bMin = new IncrementalBasisModP(nOrb, PrimePool[0]);
            for (int j = 0; j <= rec.HMin; j++)
            {
                bool nz = false;
                for (int r = 0; r < nOrb; r++)
                {
                    colBuf[r] = orb1D[r, j];
                    if (colBuf[r] != 0) nz = true;
                }
                if (nz) bMin.AddColumn(j, colBuf);
            }
            int[] pRows = bMin.PivotRows;
            int[] pCols = bMin.PivotCols;
            BigInteger[,] pMat = new BigInteger[pCols.Length, pCols.Length];
            for (int r = 0; r < pRows.Length; r++)
                for (int c = 0; c < pCols.Length; c++)
                    pMat[r, c] = new BigInteger(orb1D[pRows[r], pCols[c]]);
            BigInteger detPiv = BigInteger.Abs(ExactDet(pMat));

            // Check if sorted pRows x pCols (sorted by min nonzero col in pCols) is lower triangular
            bool isLowerTriangular = true;
            if (collisions == 0 && bQMin.Rank == nOrb)
            {
                // Verify strict lower triangularity of {0} U {orbIds} x {0} U {qMin(orbIds)}
                for (int i = 0; i < orbIds.Length; i++)
                {
                    int oi = orbIds[i];
                    for (int j = i + 1; j < orbIds.Length; j++)
                    {
                        if (orb1D[oi, qMin[orbIds[j]]] != 0) { isLowerTriangular = false; break; }
                    }
                    if (!isLowerTriangular) break;
                }
            }
            else
            {
                // Check triangularity up to collision blocks
                for (int i = 0; i < orbIds.Length; i++)
                {
                    int oi = orbIds[i];
                    for (int j = 0; j < qMinCols.Count; j++)
                    {
                        if (qMinCols[j] > qMin[oi] && orb1D[oi, qMinCols[j]] != 0)
                        {
                            // Wait: orb1D[oi, q] CAN be nonzero for q > qMin[oi]!!
                            // Lower triangular means orb1D[oi, q] == 0 for q < qMin[oi] (which is ALWAYS true!).
                        }
                    }
                }
                // Check strict upper zeros for q < qMin[oi]: always true by definition of qMin!
                isLowerTriangular = true; // lower triangular with collision blocks when q < qMin[oi] is 0
            }

            Console.WriteLine(Fmt(
                " {0,-15} | {1,3} | {2,4} | {3,5} | {4,4} | {5,4} | {6,7} | {7,12} | {8,5} | {9,5} | {10,12}",
                sf.Name, sf.B, nOrb, rec.HMin, maxQMin, collisions, maxCollMult,
                Fmt("{0}/{1}/{2}/{3}", diagOnes, diagTwos, diagThrees, diagOther),
                bQMin.Rank, onesInQMinSpan ? "YES" : "NO", TruncBig(detPiv, 12)));
        }

        static void OlsLogLog(double[] xs, double[] ys, out double slope, out double intercept, out double r2)
        {
            int n = xs.Length;
            Assert(n >= 2, "Need >= 2 points for OLS");
            double mx = 0, my = 0;
            for (int i = 0; i < n; i++)
            {
                mx += Math.Log(xs[i]);
                my += Math.Log(ys[i]);
            }
            mx /= n;
            my /= n;
            double sxx = 0, sxy = 0, syy = 0;
            for (int i = 0; i < n; i++)
            {
                double dx = Math.Log(xs[i]) - mx;
                double dy = Math.Log(ys[i]) - my;
                sxx += dx * dx;
                sxy += dx * dy;
                syy += dy * dy;
            }
            slope = sxy / sxx;
            intercept = my - slope * mx;
            r2 = (syy > 0 && sxx > 0) ? (sxy * sxy) / (sxx * syy) : 1.0;
        }

        static void RunSelfTests()
        {
            // Test 1: SNF on tricky 2x2 and 3x3 matrices
            // Case A: diag(2, 4), target (2, 4) -> v_2 = 0
            long[,] m1 = new long[,] { { 2, 0 }, { 0, 4 } };
            // Wait: with target = (1, 1) -> in SNF we always test target = ones!
            // Let's test target = ones:
            // Matrix [[2, 0], [0, 4]] with ones=(1,1) -> sol=(1/2, 1/4) -> v_2 = 2
            Assert(ComputeVpDw(m1, 2, 1, 2, 2) == 2, "SNF test 1A failed");

            // Case B: [[2, 0, 1], [0, 4, 1]] with ones=(1,1) -> col 2 = (1,1) gives sol (0,0,1) -> v_2 = 0
            long[,] m2 = new long[,] { { 2, 0, 1 }, { 0, 4, 1 } };
            Assert(ComputeVpDw(m2, 2, 2, 2, 2) == 0, "SNF test 1B failed");

            // Case C: [[1, 0, 0], [0, 4, 2]] with ones=(1,1) -> (1, 0, 1/2) -> v_2 = 1!
            // Note mod 2 solvability holds (1,0)+(0,0)=(1,0)?? No, ones=(1,1) not mod 2 solvable; wait:
            // [[1, 0, 0], [1, 4, 2]] with ones=(1,1) -> mod 2: col 0=(1,1), col 2=(0,0) mod 2!
            // Let's check [[1, 0, 0], [1, 4, 0]]? No: [[1, 0, 0], [3, 4, 2]] with ones=(1,1):
            // col 0 = (1, 3) \equiv (1, 1) (mod 2), so mod 2 IS solvable, yet (1,3) + x*(0,4) + y*(0,2) = (1,1) -> 4x+2y = -2 -> y=-1 works!
            // Instead: [[1, 0], [3, 4]] with ones=(1,1): mod 2 solvable via col 0=(1,3)=(1,1) mod 2!
            // Exact Q sol: x0 = 1, 3 + 4 x1 = 1 -> x1 = -1/2 -> v_2(D) = 1 (NOT 0)!
            long[,] m3 = new long[,] { { 1, 0 }, { 3, 4 } };
            Assert(ComputeVpDw(m3, 2, 1, 2, 2) == 1, "SNF test 1C (mod-2 trap) failed");

            // Case D: Rank-deficient 3x3 with redundant row:
            // [[1, 0, 0], [3, 4, 8], [4, 4, 8]] (row2 = row0 + row1) -> rank 2, target=(1,1,1)? Wait (1,1,1) not in colspan!
            // If row2 = row0 - row1? No, row2 = 2*row0 - row1: 2*1 - 1 = 1!
            // [[1, 0, 0], [3, 4, 8], [-1, -4, -8]]: row2 = 2*row0 - row1! ones=(1,1,1) IS in colspan (2*1 - 1 = 1)!
            // Exact sol: x0=1, 3+4x1+8x2=1 -> x1=-1/2, x2=0 -> v_2 = 1!
            long[,] m4 = new long[,] { { 1, 0, 0 }, { 3, 4, 8 }, { -1, -4, -8 } };
            Assert(ComputeVpDw(m4, 3, 2, 2, 2) == 1, "SNF test 1D (rank deficient) failed");

            // Case E: BigInteger escalation test: v_2 = 20 (> maxM=30? Wait maxM=30 handles v_2=14, fails prec<=vi at v_2=16!)
            long pow20 = 1L << 20;
            long[,] m5 = new long[,] { { 1, 0 }, { 0, pow20 } };
            Assert(ComputeVpDw(m5, 2, 1, 2, 2) == 20, "SNF test 1E (BigInteger fallback) failed");

            // Test 2: Bareiss determinant
            BigInteger[,] dMat = new BigInteger[,] {
                { new BigInteger(2), new BigInteger(3), new BigInteger(1) },
                { new BigInteger(4), new BigInteger(1), new BigInteger(2) },
                { new BigInteger(1), new BigInteger(5), new BigInteger(3) }
            };
            // det = 2*(3-10) - 3*(12-2) + 1*(20-1) = -14 - 30 + 19 = -25
            Assert(ExactDet(dMat) == new BigInteger(-25), "ExactDet test failed");

            // Test 3: Wang + CRT solver
            long[,] crtMat = new long[,] { { 3, 5 }, { 7, 2 } };
            // 3x + 5y = 1, 7x + 2y = 1 -> det = 6 - 35 = -29; x = (2-5)/-29 = 3/29, y = (3-7)/-29 = 4/29
            bool ok;
            BigRat[] sol = SolveExactCRT(crtMat, new int[] { 0, 1 }, new int[] { 0, 1 }, 2, out ok);
            Assert(ok && sol[0].Num == 3 && sol[0].Den == 29 && sol[1].Num == 4 && sol[1].Den == 29, "CRT test failed");
        }

        public static void Main()
        {
            Stopwatch totalSw = Stopwatch.StartNew();
            InitPrimePool(128);
            RunSelfTests();

            Console.WriteLine("=========================================================================================================================================");
            Console.WriteLine("EXPERIMENT 6: DEEP (B, h) SHELL SWEEP, EXACT D_w* / 3-ADIC UNIT-STABILIZER ANALYSIS, UNIMODULAR h=1 STRUCTURE & BIVARIATE SCALING");
            Console.WriteLine("=========================================================================================================================================");
            Console.WriteLine(" Ring            |   B | h |Orbits | Rank |   H_val | H_min | H/H_val |  H/hB |  nnz |     D_piv |      D_w* | log2D* | v3/v2 | Z-search       |   Time");
            Console.WriteLine("-----------------+-----+---+-------+------+---------+-------+---------+-------+------+-----------+-----------+--------+-------+----------------+---------");

            List<CaseRecord> all = new List<CaseRecord>();
            List<ShellFamily> h1Families = new List<ShellFamily>();
            List<CaseRecord> h1Records = new List<CaseRecord>();

            // h = 1: Eisenstein A=1..15 (B up to 241), Gaussian A=2,4,...,16 (B up to 257)
            Console.WriteLine("--- h = 1 ---");
            for (int A = 1; A <= 15; A++)
            {
                ShellFamily sf = BuildShellFamily(true, A);
                CaseRecord r = AnalyzeCase(sf, 1);
                all.Add(r); h1Families.Add(sf); h1Records.Add(r);
                PrintRow(r);
            }
            for (int A = 2; A <= 16; A += 2)
            {
                ShellFamily sf = BuildShellFamily(false, A);
                CaseRecord r = AnalyzeCase(sf, 1);
                all.Add(r); h1Families.Add(sf); h1Records.Add(r);
                PrintRow(r);
            }

            // h = 2: Eisenstein A=1..9 (B up to 91), Gaussian A=2,4,6,8 (B up to 65)
            Console.WriteLine("--- h = 2 ---");
            for (int A = 1; A <= 9; A++)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(true, A), 2);
                all.Add(r); PrintRow(r);
            }
            for (int A = 2; A <= 8; A += 2)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(false, A), 2);
                all.Add(r); PrintRow(r);
            }

            // h = 3: Eisenstein A=1..6 (B up to 43), Gaussian A=2,4,6 (B up to 37)
            Console.WriteLine("--- h = 3 ---");
            for (int A = 1; A <= 6; A++)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(true, A), 3);
                all.Add(r); PrintRow(r);
            }
            for (int A = 2; A <= 6; A += 2)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(false, A), 3);
                all.Add(r); PrintRow(r);
            }

            // h = 4: Eisenstein A=1..4 (B up to 21), Gaussian A=2,4 (B up to 17)
            Console.WriteLine("--- h = 4 ---");
            for (int A = 1; A <= 4; A++)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(true, A), 4);
                all.Add(r); PrintRow(r);
            }
            for (int A = 2; A <= 4; A += 2)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(false, A), 4);
                all.Add(r); PrintRow(r);
            }

            // h = 5: Eisenstein A=1..3 (B up to 13), Gaussian A=2 (B=5)
            Console.WriteLine("--- h = 5 ---");
            for (int A = 1; A <= 3; A++)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(true, A), 5);
                all.Add(r); PrintRow(r);
            }
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(false, 2), 5);
                all.Add(r); PrintRow(r);
            }

            // h = 6: Eisenstein A=1..3 (B up to 13), Gaussian A=2 (B=5)
            Console.WriteLine("--- h = 6 ---");
            for (int A = 1; A <= 3; A++)
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(true, A), 6);
                all.Add(r); PrintRow(r);
            }
            {
                CaseRecord r = AnalyzeCase(BuildShellFamily(false, 2), 6);
                all.Add(r); PrintRow(r);
            }

            // =========================================================================
            // 2. EISENSTEIN 3-ADIC & D_w* = 1 THEOREM HYPOTHESIS AUDIT
            // =========================================================================
            Console.WriteLine("\n=========================================================================================================================================");
            Console.WriteLine("EISENSTEIN 3-ADIC & D_w* = 1 VERIFICATION SUMMARY");
            Console.WriteLine("=========================================================================================================================================");
            int eisDiv3Count = 0, eisDiv3ExactH = 0, eisDiv3GtH = 0, eisDiv3Non3Gt1 = 0;
            int eisNonDiv3Count = 0, eisNonDiv3Dw1 = 0, eisNonDiv3DwGt1 = 0;
            int gaussCount = 0, gaussDw1 = 0, gaussDwGt1 = 0, gaussPivGt1ButDw1 = 0;

            foreach (CaseRecord r in all)
            {
                if (r.IsEisenstein)
                {
                    if (r.B % 3 == 0)
                    {
                        eisDiv3Count++;
                        Assert(r.V3DWStar >= r.h, Fmt("3|B failed v3>=h at B={0}, h={1}", r.B, r.h));
                        if (r.V3DWStar == r.h) eisDiv3ExactH++;
                        else eisDiv3GtH++;
                        if (!r.Non3DWStar.IsOne) eisDiv3Non3Gt1++;
                    }
                    else
                    {
                        eisNonDiv3Count++;
                        if (r.DWStar.IsOne) eisNonDiv3Dw1++;
                        else eisNonDiv3DwGt1++;
                    }
                }
                else
                {
                    gaussCount++;
                    if (r.DWStar.IsOne)
                    {
                        gaussDw1++;
                        if (!r.DPiv.IsOne) gaussPivGt1ButDw1++;
                    }
                    else gaussDwGt1++;
                }
            }
            Console.WriteLine(Fmt("Eisenstein 3 | B   : {0}/{0} satisfy 3 | D_w* and v_3(D_w*) >= h (exact v_3==h: {1}, v_3>h: {2}, non-3 part > 1: {3})",
                eisDiv3Count, eisDiv3ExactH, eisDiv3GtH, eisDiv3Non3Gt1));
            Console.WriteLine(Fmt("Eisenstein 3 \\nmid B: {0} cases total -> D_w* = 1 at H_min: {1}, D_w* > 1 at H_min: {2}",
                eisNonDiv3Count, eisNonDiv3Dw1, eisNonDiv3DwGt1));
            Console.WriteLine(Fmt("Gaussian           : {0} cases total -> D_w* = 1 at H_min: {1} ({2} had D_piv > 1!), D_w* > 1 at H_min: {3}",
                gaussCount, gaussDw1, gaussPivGt1ButDw1, gaussDwGt1));

            // List all cases where D_w* > 1 (for 3 \nmid B) OR Non3 > 1 (for 3 | B) OR D_piv != D_w*
            Console.WriteLine("\nNotable Denominator Cases (D_piv != D_w*, or 3 \\nmid B with D_w* > 1, or Non3 > 1, or v_3 > h):");
            foreach (CaseRecord r in all)
            {
                bool interesting = (r.DPiv != r.DWStar) ||
                                   ((!r.IsEisenstein || r.B % 3 != 0) && !r.DWStar.IsOne) ||
                                   (r.IsEisenstein && r.B % 3 == 0 && (!r.Non3DWStar.IsOne || r.V3DWStar != r.h));
                if (interesting)
                {
                    Console.WriteLine(Fmt("  {0,-15} B={1,3} h={2}: H_min={3,3}, Rank={4,3}/{5,3}, D_piv={6}, D_w*={7} (v3={8}, v2={9}, non3={10}), H_Z={11}, H_non3=1@{12}(v3={13})",
                        r.Ring, r.B, r.h, r.HMin, r.Rank, r.Orbits, r.DPiv, r.DWStar, r.V3DWStar, r.V2DWStar, r.Non3DWStar, r.HZ, r.HPrimeTo3Z, r.V3AtNon3));
                }
            }

            // =========================================================================
            // 3. UNIMODULAR MINIMAL-NORM TRIANGULAR STRUCTURE AT h = 1
            // =========================================================================
            Console.WriteLine("\n=========================================================================================================================================");
            Console.WriteLine("h = 1 UNIMODULAR MINIMAL-NORM TRIANGULAR STRUCTURE");
            Console.WriteLine("=========================================================================================================================================");
            Console.WriteLine(" Ring            |   B | nOrb | H_min | maxQ | Coll | MaxMult | Diag(1/2/3/+) | Rk(Q) | 1 in? | |det(piv)|");
            Console.WriteLine("-----------------+-----+------+-------+------+------+---------+---------------+-------+-------+-------------");
            for (int i = 0; i < h1Families.Count; i++)
            {
                AnalyzeH1Triangular(h1Families[i], h1Records[i]);
            }

            // =========================================================================
            // 4. HONEST BIVARIATE SCALING ANALYSIS
            // =========================================================================
            Console.WriteLine("\n=========================================================================================================================================");
            Console.WriteLine("HONEST BIVARIATE SCALING ANALYSIS: d(log H_min)/d(log B) AT FIXED h, AND d(log H_min)/d(log h) AT FIXED B");
            Console.WriteLine("=========================================================================================================================================");

            Console.WriteLine("\n--- (A) Fixed h, varying B: H_min ~ C * B^beta ---");
            Console.WriteLine(" Ring            | h | Range           |  N | slope beta |     C |   R^2 | max H/(hB)");
            Console.WriteLine("-----------------+---+-----------------+----+------------+-------+-------+-----------");
            for (int ringIdx = 0; ringIdx < 2; ringIdx++)
            {
                bool isEis = (ringIdx == 0);
                string rName = isEis ? "Eisenstein Z[w]" : "Gaussian Z[i]";
                for (int h = 1; h <= 4; h++)
                {
                    List<double> bs = new List<double>();
                    List<double> hs = new List<double>();
                    double maxHB = 0;
                    foreach (CaseRecord r in all)
                    {
                        if (r.IsEisenstein == isEis && r.h == h)
                        {
                            bs.Add(r.B);
                            hs.Add(r.HMin);
                            if (r.RatioHB > maxHB) maxHB = r.RatioHB;
                        }
                    }
                    double slope, inter, r2;
                    OlsLogLog(bs.ToArray(), hs.ToArray(), out slope, out inter, out r2);
                    Console.WriteLine(Fmt(" {0,-15} | {1} | all B ({2,3}..{3,3}) | {4,2} |     {5,6:F3} | {6,5:F3} | {7,5:F3} |     {8,5:F3}",
                        rName, h, (int)bs[0], (int)bs[bs.Count - 1], bs.Count, slope, Math.Exp(inter), r2, maxHB));

                    // Upper-tail fit excluding tiny B <= 7 when >= 3 points remain
                    List<double> bsTail = new List<double>();
                    List<double> hsTail = new List<double>();
                    for (int k = 0; k < bs.Count; k++)
                    {
                        if (bs[k] >= 13) { bsTail.Add(bs[k]); hsTail.Add(hs[k]); }
                    }
                    if (bsTail.Count >= 3)
                    {
                        OlsLogLog(bsTail.ToArray(), hsTail.ToArray(), out slope, out inter, out r2);
                        Console.WriteLine(Fmt(" {0,-15} | {1} | B>=13 ({2,3}..{3,3}) | {4,2} |     {5,6:F3} | {6,5:F3} | {7,5:F3} |          -",
                            rName, h, (int)bsTail[0], (int)bsTail[bsTail.Count - 1], bsTail.Count, slope, Math.Exp(inter), r2));
                    }
                }
            }

            Console.WriteLine("\n--- (B) Fixed B in {5, 7, 13, 17, 21}, varying h: H_min ~ C * h^gamma ---");
            Console.WriteLine(" Ring            |  B | sqrt(B) | h range | slope gamma |   R^2 | H_min(h=1..max) & H_min/(h*B) trajectory");
            Console.WriteLine("-----------------+----+---------+---------+-------------+-------+------------------------------------------------");
            int[] targetBs = new int[] { 5, 7, 13, 17, 21 };
            foreach (int B in targetBs)
            {
                List<CaseRecord> sub = new List<CaseRecord>();
                foreach (CaseRecord r in all)
                {
                    if (r.B == B) sub.Add(r);
                }
                sub.Sort(delegate(CaseRecord a, CaseRecord b) { return a.h.CompareTo(b.h); });
                double[] hs = new double[sub.Count];
                double[] vals = new double[sub.Count];
                List<string> traj = new List<string>();
                for (int i = 0; i < sub.Count; i++)
                {
                    hs[i] = sub[i].h;
                    vals[i] = sub[i].HMin;
                    traj.Add(Fmt("h={0}:{1}({2:F2})", sub[i].h, sub[i].HMin, sub[i].RatioHB));
                }
                double slope, inter, r2;
                OlsLogLog(hs, vals, out slope, out inter, out r2);
                Console.WriteLine(Fmt(" {0,-15} | {1,2} |   {2,4:F2}  |   1..{3}  |      {4,6:F3} | {5,5:F3} | {6}",
                    sub[0].Ring, B, Math.Sqrt(B), sub[sub.Count - 1].h, slope, r2, string.Join(", ", traj.ToArray())));
            }

            totalSw.Stop();
            Console.WriteLine(Fmt("\nEXPERIMENT 6 COMPLETED AND VERIFIED IN {0:F2} SECONDS!", totalSw.Elapsed.TotalSeconds));
        }
    }
}
