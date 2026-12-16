# A curved pointwise minor-arc region via a conductor GCD norm

Paper proof; not Lean. This extends lane1/GridMajorArcs.md and
lane1/GridMajorSigned.md. Their symbols E_X, eta, e(t), lambda=1+log X,
L=log(2lambda) are used throughout. It also applies if the original
small-denominator region is removed, giving a pointwise result on
a genuine subset of its minor arcs, not an RMS or almost-all assertion.

Fix 0<delta<1/10, X sufficiently large, write
  Q0=X^((2-delta)/7.4),  W(q)=X^((2-delta)/4.9) q^(-7.4/4.9).
Let C be the disjoint union of |t-a/q|<=W(q)/X for reduced a/q,
2<=q<=Q0, in centered coordinates. The claim for all integers
X/2<=n<=5X/2 and real R>=4 is
  | integral_{C, |t|<=1/R} E_X(t)^2 e(-nt)/(1-e(t)) dt |
       <<_delta X lambda^2.                                          (1)
No RH is needed in this part. The region contains every nonzero arc
A of GridMajorSigned.md for P=X^(1/4-epsilon), since qW(q) decreases
to Q0>P. Thus (1) holds also with C replaced by C minus A, by subtraction.
The radius on fixed q reaches X^(-1+(2-delta)/4.9) times a constant,
and denominators reach X^(10/37-o(1)) in the sense of any fixed
smaller exponent. No limiting constant uniform as delta tends to zero
is asserted. The origin and the minor arcs beyond C are NOT covered.
Difference of any two low-pass cutoffs gives the corresponding band.

## 1. Masses of primitive conductors

Use the same A_d,C_d as in GridMajorArcs.md, including the pole at d=1,
but now d<=Q0 and all zeros of each primitive inducer are taken through
  B_d=X^((2-delta/2)/4.9) d^(-7.4/4.9).
Thus B_d>=X^(delta/9.8) W(q) whenever d|q. Put
  K(d,e)=gcd(d,e)/sqrt(de)=sqrt(de)/lcm(d,e).
The needed replacements for (3) of that note are
  sum_{d,e} K(d,e) A_d A_e <<_delta 1,
  sum_d C_d^2 <<_delta X^(-c_delta),  c_delta>0.                       (2)
For clarity A_d is the sum of X^(u-1) over u=Re rho>4/5 plus the pole
indicator. C_d is the sum of lambda X^(max(u,1/2)-1) over the other
nontrivial zeros. Multiplicities are always included.

Take v=delta/100. Partition d into O_delta(1) boxes U<=d<=Z,
Z=min(U X^v,Q0) with successive U=X^(iv) and endpoints assigned once.
Take T=B_U. For 1/2<=sigma<=4/5 the number of zeros with u>sigma in
this box is << lambda^13 (Z^2 T)^(2.5(1-sigma)) by Montgomery
as stated in https://arxiv.org/pdf/1906.07717 (1.5). For sigma>=4/5
use instead Jutila (1.6) there: <<_v (Z^2 T)^((2+v)(1-sigma)),
**no log loss**. For an individual d in both cases the bound is
<<_v (Z T)^((2.4+v)(1-sigma)) by Thorner-Zaman
https://arxiv.org/pdf/2108.10878 (2.1); for zeta induce to modulus 2.
An exceptional zero, if present, is included. Uniformly
  (Z^2 T)^2.5 (Z T)^(2.4+v) <= X^(2-delta/3),
since U^7.4 T^4.9=X^(2-delta/2), Z/U<=X^v and ZT<=X.

For 1/2<u<=4/5 divide at steps 1/log X from sigma=1/2, intersect
with the designated range, and bound each squared l^2 norm by the
product of the total and the largest individual count times
O(lambda^2 X^(-2(1-sigma))). This is <<_delta
lambda^15 X^(-delta/15) per bin. Add norms by Minkowski. For u<=1/2
the elementary zero count O(d B_d lambda) gives squared mass
  << lambda^4 X^(-1) sum_{d<=Q0} d^2 B_d^2
  << lambda^4 X^(-1+2(2-delta/2)/4.9)
since 2-14.8/4.9 < -1. This proves the second assertion of (2).

For u>4/5 write k=floor((1-u) log X), intersecting each bin with
this range, and set sigma=max(4/5,1-(k+1)/log X). In one conductor box,
write F for its vector of masses in this bin, excluding the pole.
As above the total times maximum count gives
  ||F||_2^2 <<_delta exp(-delta k/3);
its support size is at most C_delta exp(4(k+1)) by Jutila.
Use Bondarenko-Seip https://arxiv.org/pdf/1402.0249 §7 (18)-(19):
on any M distinct integers the largest eigenvalue of K is
<<_a M^a for every a>0. Indeed their multi-index is the vector of
prime exponents and their t_j is p_j^(-1/2); this is the all-integers
spectral estimate, not the squarefree corollary. Taking a=delta/48
gives F^t K F <<_delta exp(-delta k/4). The matrix is positive
semidefinite by gcd(d,e)=sum_{r|d,r|e} phi(r), so add square roots
over bins and boxes and add the isolated pole of norm 1. This proves
(2). Bounding the GCD kernel by 1 before summing would not suffice.

## 2. Character expansion and rejection of low zeros

The arcs are disjoint since W(q)<=X^.409 and Q0<=X^.271, with
.409+2(.271)<1. On q use I_q=[-W(q)/X,W(q)/X]. As in (4) of
GridMajorArcs.md, E_X(a/q+beta) is a sum over primitive characters of
conductors d|q, each with coefficient of modulus <=sqrt(d)/phi(q)
times a character of a. The pole and u>4/5 parts Z_chi(beta) have
whole-line L^2 norm <=C sqrt(X) A_chi, independent of q. For each
conductor the sum of the analogous norms for remaining zeros is
<=C sqrt(X) C_d. These estimates follow by Plancherel after dyadic
partition in the original positive variable; all height caps depend
only on d. The pointwise leftover on I_q is
  <<_delta lambda^C X^.409.
Indeed geometric sums cost O(q), induced-character and nonunit errors
O(sqrt(q) lambda^2), and shifted vertical lines and residues at zero
cost O(lambda^C sqrt(q)(1+W(q))) by the same Mellin transform on each
piece. Here W(q)>=1 and sqrt(q) W(q)<=X^.409. Integrating by parts
above B_d costs arbitrarily small powers since (1+W(q))/B_d
<<X^(-delta/9.8); the number of characters and zero density per
unit height in that tail grow at most polynomially in X and height.

Summed over all nonzero numerators, the integral weight |1-e(t)|^(-1)
costs O(q lambda) at a fixed beta (sum q/|a|). Thus the squared
leftover costs << lambda^C X^(3(.409)+2(.271)-1)=o(X^.8).
For any conductor masses F the weighted square of its corresponding
character expansion costs at most
  C X lambda L^2 sum_{q<=Q0} (sum_{d|q} sqrt(d/q) F_d)^2
  <= C X lambda^2 L^2 F^t K F,                                      (3)
by q/phi(q)<<L and summing 1/q on multiples of lcm(d,e).
For F=C use instead Cauchy on the inner divisor sum and the bound
  sum_q (sum_{d|q} sqrt(d/q) C_d)^2
    <= max_{q<=Q0} tau(q) lambda sum_d C_d^2.
This gives a power saving over X after including the prefactor.
For F=A use (2)-(3). Cauchy now removes all mixed terms with the
discarded part for o(X), including the complex e(-nt) factor.

## 3. Keep the factor sqrt(de)/lcm(d,e) in the signed sum

For a pair of retained primitive characters put l=lcm(d,e), q=lm.
As in GridMajorSigned.md §1, use the approximation -q/(2 pi i a)
and replace the cutoff by |a|<=q/R. The kernel replacement costs
O(1+q^2 W(q)/(X a^2)) per numerator, hence O(q) summed; a possible
single boundary numerator on each side costs O(q). This uses
qW(q)/X=o(1); empty arcs cause no issue. The beta interval I_q depends
on m but not a. Its signed beta integral is bounded by
C X A_chi A_chi' by Cauchy. After summing the numerators first, the
remaining absolute sum for that pair, apart from this last factor, is
  <= C K(d,e) sum_{m<=Q0/l} m^(-1)(q/phi(q))^2 (1+|S(m)|),            (4)
where S(m)=sum_{1<=a<=lm/R,(a,m)=1} z(a)e(+-na/(lm))/a for a fixed
|z(a)|<=1, zero if (a,l)>1. Crucially no dependence on m remains in
z. Both signs are treated separately.

The sum after K in (4) is O(lambda^2) by GridMajorSigned.md §§2-3.
To check the extension: small m<=exp(100 lambda/L) uses only
q<=X. For a large dyadic m block M, v=m/r, r<=lambda^8, V=M/r,
and 1<=|h|<=2lM the reciprocal phase scale F=|nh|/(l M) still
satisfies X^.7<=F<=5X since l M<=Q0<=X^.271.
For k=ceil(2 log F/log V), H=floor(V(V/F)^(1/k)), we still have
k<=.04L, V^.49<=H<=V^.9, because log F/log V>=.7/.271>2.5.
Consequently the same k differences and second derivative estimate
yield arbitrary log savings on every v subinterval. The numerator
Cauchy argument and its diagonal cut a<=lambda^12 are unchanged.
Finally sum (4) times X A_chi A_chi' using (2), proving (1).
The GCD coefficient retained in (4) is what permits the extension.

