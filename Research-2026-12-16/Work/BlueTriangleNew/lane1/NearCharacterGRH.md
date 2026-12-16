# Near cofactors: what a uniform Dirichlet-GRH twist does and does not give

This supplementary lemma assumes Dirichlet GRH, not just ordinary RH.
It analyses the actual ordered prime sums, including equal primes.
Neither a fixed-residue condition nor a character average is being
substituted for the full triangle.

Use the separable smooth prime cutoffs of HalfPrimeBridge on a shell
K^delta<=M<=K^(.5-delta). One may multiply either cofactor by a
smooth bounded profile f(d/D) compactly supported on the positive
line or smooth and constant near zero with compact support; 1<=D<=K.
This includes the near-cofactor region. For any modulus q<=K^C and
characters chi,psi mod q put
 B(chi,psi)=integral h(m)e(-m)
   sum_{(d,e)=1,d,e>=2} sum_{p,p' prime}
    f1(d/D1) f2(e/D2) chi(dp) psi(ep')
    omega1(p/P1) omega2(p'/P2) log p log p'
    b(dp/K)b(ep'/K)e(m(dp+ep')/K) dm.
The mask has |h|<=1/M supported on M<=|m|<=2M; pi refers to primes
only through p,p'. Assume P_i>=K^c for fixed c>0. Then
 |B(chi,psi)| <<_{eps,C,c} K^(1+eps).                                  (1)

Indeed expand coprimality with mu(g), d=ga, e=gb'. For one side set
X=K/g and suppress the bounded factor chi(g). First omit f1. The
Mellin formula of HalfPrimeBridge §1, (3), replaces zeta(s) by
L(s,chi) and A(s) by the same prime polynomial twisted by chi(p).
To include f1 insert its Mellin transform on Re w=eta>0, yielding the
additional factor (D1/g)^w and L(s+w,chi) in place of L(s,chi).
The transform decreases rapidly in Im w. On moving s to 1/2+eta
a principal pole at s=1-w could appear. Its residue is negligible:
for |Im w|<=c_b M the kernel B_m(1-w) decays to arbitrary order by
nonstationary phase, and for larger |Im w| the outer transform absorbs
all polynomial costs. On the new line |Im s| outside a fixed enlarged
annulus about M is likewise negligible. Inside, the twisted prime
polynomial is O_{C,c}(log^2(2K)) by the same smooth dyadic explicit
formula as HalfPrimeBridge §1: the primitive unit zero count costs
O(log(q(2+|Im s|))), imprimitive missing primes cost O(log q), and
the principal pole is rapidly small. GRH gives the subpower bound for
L(s+w,chi) there, with removed Euler factors bounded by q^o(1).
Applying the same two Plancherel identities before integrating the
rapidly decreasing w-transform yields normalized shell L2 at most
 K^eps sqrt(K/g).
For g=1 remove d=1 at cost O(K^(.5+eps)) by the twisted explicit
formula and Plancherel of QuarterPrimeBridge (4), using the primitive
unit zero bound, or directly invert the twisted prime polynomial
without the L-factor. The identical argument applies on the right.
Cauchy and the harmonic g sum give (1).

For instance restrict dp and ep' to units and dp+ep'=0 mod q. The
sum is exactly
 1/phi(q) sum_chi conjugate(chi(-1)) B(chi,conjugate(chi)).
For any fixed 0<rho<1/2 all characters induced by conductors at most
q^(.5-rho) contribute O_eps(K^(1+eps) q^(-2rho)) even by summing
over every possible conductor, since the count is O(q^(1-2rho)).
Using the fact that the conductor divides q improves this count to
q^(.5-rho+o(1)). This only controls a proper subset of modes in that
restricted congruence problem. Summing all the modes by (1) gives no
saving in K. In the unrestricted problem summing over every possible
unit ratio eliminates every nonprincipal character and leaves exactly
B(chi0,chi0), with no factor 1/phi(q). Taking q>K prime avoids any
excluded nonunits. Thus this argument cannot infer a gain for the
original packet from the number of nonprincipal characters.

For a second check, if d<=CM, a nonzero rational a/q on the natural
prime-sum scale |md/K-a/q|<=C' d/K must have q>=K/((2M+C')d).
In particular q is at least a constant times K^(2delta). The direct
Gauss-character expansion with individual GRH errors at this scale
has envelope sqrt(q K/d) times logarithms (by the character l2 norm
of the additive phase and Cauchy), worse than the untwisted shell
norm sqrt(K/d) up to logarithms. Vanishing a merely returns the original
oscillation. These comparisons describe limitations of these two
specific arguments; they are not lower bounds for the true discrepancy.
