# Complete residue orbits, exact signed chain identity, and basepoint obstruction

No smooth approximations or radial averages are used.

## Orbit carry counts

Write a=pi+r, b=pj+s with 0≤r,s<p, N=mp+n with 0≤n<p. Along the full contragredient translation orbit (r,s)→(r+t,s−t) modulo p, write c=(r+s) mod p. Parametrize the orbit by r=t, s=(c−t) mod p. Then r+s=c for exactly c+1 residues, t=0,...,c, and r+s=c+p for the other p−c−1. Thus the averaged hard cutoff is ((c+1)/p)1_{c≤n} on i+j=m, and 1_{c≤n}+((c+1)/p)1_{c>n} on i+j=m−1; it is constant on other block diagonals. This is an exact orbit expectation of the cutoff, not equality of the weighted statistic with its average.

For arbitrary signed W(t), the edge flow restricted to the unwrapped carry interval obeys
[
sum_{t=0}^{c-1}igl[W(t+1)-W(t)igr]=W(c)-W(0).
]
With W(t)=f(pi+t)f(pj+(c−t mod p)), f=Lambda−1, the right side is always anchored at real integer endpoints: at 0 the first coordinate is divisible by p, and at c the second is. This works simultaneously on the entire family of carry chains, with no common fixed point. It estimates a *difference flow*, not the original vertex mass; replacing W by an orbit primitive transfers the right side to cumulative weights and loses anchoring.

## A genuine arithmetic endpoint and orbit-object obstruction

Take p=19 and c=2. Choose even i,j, both large, with pi≡pj≡1 modulo 3 and with pi+1 and pj+1 prime. This is possible by the prime number theorem in a fixed reduced progression. At N=p(i+j)+2, on the unwrapped carry interval t=0,1,2, one has
[
 W(0)=W(2)=1,quad W(1)=(log(pi+1)-1)(log(pj+1)-1).
]
Indeed pi and pj have distinct prime factors 2,p, and pi+2,pj+2 have factors 2,3, so at each endpoint both centered factors equal -1. For the same N choose i'=i+h, j'=j-h with h divisible by 6 and, by CRT, pi'+1 divisible by 5 and 7, and pj'+1 divisible by 13 and 17. A bounded nonnegative representative h works with j originally large. The second block pair has the same carry length and endpoint products, but vertex weights (1,1,1). For i,j of comparable size the difference in vertex sums is of order log²N. Hence even on the true input there is no formula for each original carry sum in terms of just the carry and the two anchored values (or its total difference flow).

Moreover, in the original construction one may force W(3)=W(4)=W(5)=1 by imposing via CRT that each of pi+t and pj+(p+2−t), for t=3,4,5, be divisible by two distinct assigned primes, all assigned primes being distinct and >p+1. These conditions leave pi+1 and pj+1 in reduced fixed progressions: at each assigned prime the residue of the intended prime differs by a fixed nonzero offset of magnitude <p+1. Thus the same complete orbit has two marked length-three arcs, (1,large,1) and (1,1,1); moving the mark by three preserves all rotation-invariant nonlinear orbit statistics and preserves both marked endpoint weights, but changes the marked carry sum by order log²N. The rotation here is a change of mark on the same actual list, not a claim that von Mangoldt weights at fixed integers are rotation-invariant.

These results give a reusable, anchored chain identity for difference flows and show why an unmarked whole-orbit object does not close the active vertex contribution. They do not preclude an estimate using a positional statistic coupling the mark to the true prime weights.
