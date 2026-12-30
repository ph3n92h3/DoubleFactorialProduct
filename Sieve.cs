using System;
using System.Collections;
using System.Numerics;
using System.Threading.Tasks;

// Exhaust all odd a in [3, limit). Bit d-2 represents a possible length d.
public static class OddSieve
{
    static void CheckShortIndices()
    {
        BigInteger w = 1;
        int t = 0;
        for (int a = 3; a < 1000; a += 2)
        {
            w *= a;
            for (int x = a; x % 3 == 0; x /= 3) ++t;
            // Necessarily a^d < w and 3^(t - floor(d/2)) < 2 w^(1/d).
            BigInteger lower = BigInteger.Pow(a, 33);
            for (int d = 33; lower < w; ++d, lower *= a)
            {
                int e = t - d / 2;
                if (e <= 0 || BigInteger.Pow(3, e * d) < (w << d))
                    throw new Exception("unresolved length for a=" + a + ", d=" + d);
            }
        }
        Console.WriteLine("a<1000, d>=33, survivors=0");
    }

    static int NextPrime(int n)
    {
        for (int p = n | 1; ; p += 2)
        {
            int i = 3;
            while (i * i <= p && p % i != 0) i += 2;
            if (i * i > p) return p;
        }
    }

    // Mark x^2 - 1 for x = 0,...,(p-1)/2 by successive differences.
    static byte[] Pairs(int p)
    {
        var image = new byte[(p + 7) / 8];
        int y = p - 1;
        for (int x = 0; x <= p / 2; ++x)
        {
            image[y >> 3] |= (byte)(1 << (y & 7));
            y += 2 * x + 1;
            if (y >= p) y -= p;
        }
        return image;
    }

    static void TestPairs(int p, BitArray alive)
    {
        var image = Pairs(p);
        long f = 1;
        for (int i = 1; i < alive.Length; ++i)
        {
            f = f * (2 * i + 1) % p;
            if (alive[i] && (image[f >> 3] & (1 << ((int)f & 7))) == 0)
                alive[i] = false;
        }
    }

    // For every nonzero starting residue x, extend its product one step at
    // a time. A zero starting residue is impossible because p > a.
    static void TestLong(int p, uint[] alive)
    {
        var product = new int[p];
        var image = new byte[(p + 7) / 8];
        var target = new int[alive.Length];
        long f = 1;
        for (int i = 1; i < alive.Length; ++i)
        {
            f = f * (2 * i + 1) % p;
            target[i] = (int)f;
        }
        for (int x = 1; x < p; ++x)
            product[x] = (int)((long)x * (x + 2) % p);
        for (int d = 3; d <= 32; ++d)
        {
            uint bit = 1u << (d - 2);
            Array.Clear(image, 0, image.Length);
            for (int x = 1; x < p; ++x)
            {
                int y = (int)((long)product[x] * (x + 2 * (d - 1)) % p);
                product[x] = y;
                image[y >> 3] |= (byte)(1 << (y & 7));
            }
            for (int i = d + 1; i < alive.Length; ++i)
            {
                int y = target[i];
                if ((image[y >> 3] & (1 << (y & 7))) == 0)
                    alive[i] &= ~bit;
            }
        }
    }

    static int[] Moduli(int limit, int rounds)
    {
        int[] primes = new int[rounds];
        int p = limit;
        for (int j = 0; j < rounds; ++j) primes[j] = p = NextPrime(p + 1);
        if (p >= 130000000) throw new Exception("modulus out of range");
        return primes;
    }

    static void CheckPairs()
    {
        const int limit = 128000000, workers = 4;
        int[] primes = Moduli(limit, 32);
        var results = new BitArray[workers];
        Parallel.For(0, workers, k =>
        {
            var alive = new BitArray(limit / 2, true);
            alive[0] = alive[1] = alive[2] = false;
            for (int j = k; j < primes.Length; j += workers)
                TestPairs(primes[j], alive);
            results[k] = alive;
        });
        for (int k = 1; k < workers; ++k) results[0].And(results[k]);
        for (int i = 1; i < limit / 2; ++i)
            if (results[0][i]) throw new Exception("unresolved pair a=" + (2 * i + 1));
        Console.WriteLine("d=2, a<{0}, {1} primes [{2},{3}], survivors=0",
            limit, primes.Length, primes[0], primes[primes.Length - 1]);
    }

    static void CheckLong()
    {
        const int limit = 8000000, workers = 6;
        int[] primes = Moduli(limit, 48);
        uint[][] results = new uint[workers][];
        Parallel.For(0, workers, k =>
        {
            var alive = new uint[limit / 2];
            // a = 2i+1 and all d factors exceed a, so d < i.
            for (int i = 3; i < alive.Length; ++i)
                alive[i] = (1u << Math.Min(i - 2, 31)) - 2u;
            for (int j = k; j < primes.Length; j += workers)
                TestLong(primes[j], alive);
            results[k] = alive;
        });
        int count = 0;
        for (int i = 1; i < limit / 2; ++i)
        {
            uint mask = results[0][i];
            for (int k = 1; k < workers; ++k) mask &= results[k][i];
            if (mask == 0) continue;
            for (int d = 2; d <= 32; ++d)
                if ((mask & (1u << (d - 2))) != 0)
                {
                    int a = 2 * i + 1;
                    Console.WriteLine("modular survivor a={0} d={1}", a, d);
                    if (a >= 1000) throw new Exception("unexpected large candidate");
                    BigInteger w = 1;
                    for (int j = 3; j <= a; j += 2) w *= j;
                    if (BigInteger.Pow(a, d) < w)
                        throw new Exception("candidate satisfies the size condition");
                    ++count;
                }
        }
        Console.WriteLine("d=3..32, a<{0}, {1} primes [{2},{3}], rejected by size={4}, survivors=0",
            limit, primes.Length, primes[0], primes[primes.Length - 1], count);
    }

    public static void Run()
    {
        CheckShortIndices();
        CheckPairs();
        CheckLong();
    }
}
