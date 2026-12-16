# Coprime update (read after README_UPDATE.md)

CoprimeWheel.md adds a new theorem to AllNoncoprime.md under exactly
its smooth assumptions. It is a paper argument. check_wheel.py and
verification_wheel.txt check only finite arithmetic identities.
Here theta=eps/400. Inside gcd(m,n)=1 we may discard, in the signed
T-IS discrepancy, all pairs where BOTH m and n have a prime factor
<=theta*log(N)/2, with the same error bounds as in README_UPDATE.md.
The exact wheel identity deduplicates the union. A stronger summable
claim holds over separate tests d|m, e|n, d,e>=2, de<=N^theta.
The coprime residual with AT LEAST ONE side avoiding the small primes
remains open. This is not an arbitrary power-size wheel cutoff.
