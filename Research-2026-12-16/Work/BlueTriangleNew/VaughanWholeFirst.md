# The complete averaged Vaughan first term: a physical energy bound

This removes the lower restriction R0>U1 and includes all prime powers,
the logarithm term and the unweighted background. It retains the same
logarithmic averaging of U in the exact Vaughan identity. This is a
paper argument, with no RH, PCC or GRH needed and no Lean claim.

Let K^delta<=M<=K^(1-delta), L=log K, H=K/M, U0>=K^delta0 and
U1/U0>=K^delta0, where delta,delta0>0 are fixed. Let V>=1 and put
 A=max(U1,V), B=min(U1,V). Assume for some fixed eta>0
 A<=M^(.4-eta), B<=M^(.2-eta).
Define lambda as in VaughanSharpEnergy section 1, w=Lambda 1_{r<=V},
f=Lambda-1 and
 I=lambda*log-lambda*w*1-1,   T=(mu-lambda)*(Lambda-w)*1.
Here * is Dirichlet convolution and 1 is the constant sequence.
For positive n on the smooth interior support f=I+T exactly, since
the short Lambda correction vanishes. For any such fixed profile b,
write E(a)=integral_{M<=|m|<=2M}|S_a(m)|^2 dm/M. Then
                          E(I) << K L.                                  (1)
All products up to U1 V are allowed under the separate power bounds.
The same conclusion holds when A,B are outside these exponents if
U1 V<=sqrt K, U1^2 V<=K^(1-epsilon) and V<=K^(1-epsilon).
At scales with U1 V>sqrt K we use the published Deshouillers--Iwaniec
bound as in VaughanFactoredEnergy. No average over K is used.

## 1. Logarithm and constant

S_1 is negligible by Poisson since M and K/M are fixed positive powers.
For lambda*log write log(n/d)=log(K/d)+log(n/K) in each free multiple.
The second summand changes the smooth interior mask only. For the first
the coefficient of the reduced fraction a/v after Poisson is
  log K F_v-G_v,
with F_v and G_v given by (4) of VaughanSharpEnergy. Hence it is
O(1/phi_E(v)); for the second use F_v itself. Since U1<=sqrt K,
section 2 of VaughanPhysicalEnergy and
sum_{v<=U1}v/phi_E(v)^2<<L give normalized energy O(K L).
In the alternative case U1 V<=sqrt K the same proof applies.

## 2. The complete short Lambda convolution

Put alpha=lambda*w. For the coefficients C_v after reduction of
fractions in VaughanPhysicalEnergy the condition v|xr is equivalent
to v/(v,r)|x. Consequently
 C_v=sum_{r<=V} Lambda(r) F_{v/(v,r)}/r.
For d|v one has phi_E(v)/phi_E(v/d)<=d. Thus
 |C_v| << 1/(phi_E(v) L) sum_{r<=V} Lambda(r) (v,r)/r << 1/phi_E(v).
Indeed write r=p^a. The exponents a<=ord_p(v) pay at most log v in
total, and those above pay at most sum_{p<=V} log p/(p-1)<<L by
Chebyshev. No coprimality of r and x has been assumed.
This proves
 sum_{v<=U1 V} sigma_1(v) |C_v|^2 << L
by the same divisor sum as in VaughanPhysicalBeyond. It is sufficient
by itself for U1 V<=sqrt K using rational separation. For U1 V>sqrt K
it handles the D=0, l nonzero term in that note.

For the physical diagonal put z=lambda*1. At each n the identity
sum_{r|n}Lambda(r)=log n and Cauchy give
 |(alpha*1)(n)|^2 <= log n sum_{r|n,r<=V} Lambda(r) |z(n/r)|^2.
As U1^2 V<=M^(1-3eta)<=K^(1-3eta), the elementary floor estimate
 sum_{m<=X}|z(m)|^2 = X Q(lambda)+O(U1^2)<<X/L
holds uniformly for X>=K/V. Summing the previous display over n<=K
costs O(K sum_{r<=V} Lambda(r)/r)=O(K L). This handles l=0 for every
prime-power input at once, including small bases.

The remaining lD nonzero term, whenever U1 V>sqrt K, satisfies the
proof in VaughanFactoredEnergy sections 2-3 verbatim. If U1>V, assign
the longer variable to w there and the shorter one to v, using the
symmetric convolution and factoring g1 as the gcd with the shorter
variable. There is no need for a prime cutoff from below or for any
coprimality of the original two variables in that argument.
The physical freezing error is negligible since M>K^(5/6).
These estimates prove (1).

## 3. Interface to the remaining Type II convolution

By the triangle inequality,
 |sqrt(E(f))-sqrt(E(T))| <= sqrt(E(I)) << sqrt(K log K).
Thus the positive-energy target E(f)<<K log K is equivalent on these
shells to E(T)<<K log K, with the enlarged Vaughan cutoffs. The same
implication holds for an aggregate O(K log^2 K) over O(log K) shells,
using the direct sum Hilbert norm and uniform fixed margins.
For the signed form B one has
 |B(f,f)-B(T,T)| << K log K + sqrt(K log K) sqrt(E(T)).
In particular E(T)<<K log K suffices to handle all signed products;
without that estimate, the mixed term cannot be dropped from the
signed identity. Equivalently, without any further hypothesis,
 B(f,f)=B(T,T+2I)+O(K log K)
for symmetric input masks. This is not an estimate on that last product.
Neither the complete tail nor the passage from all smooth packets
to the frozen sharp triangle has been proved here.
