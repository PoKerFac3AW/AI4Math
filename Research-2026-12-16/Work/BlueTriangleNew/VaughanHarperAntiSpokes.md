# Arbitrary arithmetic masks: removing the signed large-gcd charges

A direct physical counterpart of VaughanHarperPhysicalSpokes.
Use the original signed smooth doubled shell m=X alpha~T of
BlueMirrorAssembly and H=X/T. Assume X^ε<=T<=X for fixed ε>0
and write g=(q,q'). For arbitrary separate bounded masks on
2<=q,q'<=3X and an arbitrary bounded multiplier of g supported
on g>=D, the actual signed integral is
                       << X^(1+o(1)) H/D.                        (1)
Absolute values are taken OUTSIDE the pairing. The same holds
if one also requires lcm(q,q')>X, or >X L^.05, or an interval
condition on that lcm. Thus D>=H X^δ for fixed δ>0 suffices for
power saving, even for completely discontinuous independent
masks on q and q'. This can also be used for the long tail in
the positive-vector expansion for gcd one, but only BEFORE
the two-sided signs and the original e(X alpha) are discarded.
This does not replace estimates that handle much smaller gcds
under extra regularity assumptions.

## 1. Congruence average for an exact radial displacement

Let f(g) be the indicated multiplier, |f|<=1. Write
        f(g)=sum_{d|g} λ(d),  λ(d)=sum_{r|d} μ(d/r) f(r).
Then λ vanishes for d<D and |λ(d)|<=tau(d). In fact we may
take arbitrary such λ directly. Given the first mask ω and
each d, restore the periodic Ramanujan expansion of its sum
over d|q. The theta tails are negligible uniformly in d,
also after summation with subpower weights, since the
BlueMirrorAssembly kernel tail per numerator is O(X^-9)
on the removed support. The arithmetic coefficient satisfies
       |A_d(n)|=|sum_{d|q} b_q ω(q)c_q(n)|
                       << X^o(1) (d,n)/d
for 1<=n<=2X. This follows by squarefree multiplicativity,
|c_d(n)|<=(n,d), and the divisor estimate of section 1 of
VaughanHarperPhysicalSpokes. The same bound holds on the
other side independently.

Open the product and retain e(X alpha). After removing the
normalized multiplier H and changing variable m/T, the
integrated kernel at n,n' costs
             O_B((1+|n+n'-X|/H)^(-B))
for each fixed B by scaled smoothness of the shell. Set
h=n+n'-X and M=X+h; M>=2 and M<=4X on nonempty terms.
At this fixed displacement
  sum_{n<=2X} (n,d)(M-n,d)
    <= sum_{a,b|d, (a,b)|M} φ(a)φ(b) (2X/[a,b]+1)
    << X tau(d)^2 (M,d).
Indeed the two conditions n=0 mod a and n=M mod b are
compatible exactly when (a,b)|M. Since [a,b] divides d<=3X,
the extra endpoint 1 is absorbed, and a b/[a,b]=(a,b).
No averaging over the center X has occurred.

The d sum at this M now costs, apart from X^(1+o(1)),
       sum_{D<=d<=3X} (M,d)/d² << tau(M)/D.
For each doubled interval Y<=d<2Y expand (M,d) by divisors
r|M; each r<=2Y has at most 2Y/r multiples and φ(r)<=r.
Sum the resulting O(tau(M)/Y) geometrically. Since M is
nonzero and polynomially bounded, the remaining cost is
subpower. The h sum costs O(H). This proves (1).

## 2. Hard lcm and the physical significance

Write the lcm as q q'/g. An interval indicator on this integer
can be separated using the elementary truncated Perron integral
at half-integer endpoints, real part 1/log X, and polynomial
height X^40. The nonconstant pieces multiply the two masks by
q^s and q'^s and f(g) by g^(-s), or the opposite signs; all
have bounded modulus uniformly. The L1 cost is logarithmic,
and the endpoint error O(X^(-35)) is negligible by the crude
polynomial bounds (lcm<=9X²). This proves the version with
hard cuts. The same separation handles a fixed order test
between q and q', if wanted.

For example take T in [X^.99,X^.995], D=T^.04, and all q,q'
in [T^.57,T^.60]. The very d range giving the positive lower
bound in VaughanHarperPhysicalSpokes costs now O(X^.98) or
less with the signed carrier, even when λ is arbitrary bounded
and supported there. The spikes near n=d p cannot be counted
against themselves: the companion is at X+h-n, not n+h.
Their simultaneous divisibility charges a divisor of X+h.

For a second consequence take both denominators in arbitrary
subsets of [c T^(4/7),C T^(4/7)] on T>=X^.96, with fixed
positive c,C. The unrestricted signed product costs O(X L)
by VaughanHarperWindows. If the lcm cutoff changes any pair
then g>>T^(8/7)/(X L^.05), exceeding H times X^.04 for
large X since .96*(15/7)-2>.05. Hence (1) removes
the shallow part with power saving. The diagonal is included
in those shallow terms. Thus on T>=X^.96 this handles arbitrary
subsets on the two sides with the exact deep lcm cutoff and
all smaller gcds kept together. It is not an isolation of g=1.
