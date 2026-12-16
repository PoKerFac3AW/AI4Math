# Sharp interval lengths in the signed four-sevenths join

Ordinary RH. Inputs: VaughanHarperAntiSpokes (VAS), the signed
deletions of BlueHarperPrimeCharge (BPC), VaughanHarperWindows,
and SharpMirrorSmallMass (SMS) **only at a fixed threshold**.
No quantitative dependence on the epsilon in a dispersion
theorem is needed here. All X powers below refer to the actual
shell and original arithmetic weights, not a different center.

Let X^.91<=T<=X on one smooth middle shell, R=T^(4/7),
L=log(2X), J=log L. On the two sides take independently any
intervals I,I' within [R,2R]. Put
    w=max(L^-10, length(I)/R),  w'=max(L^-10, length(I')/R).
If B denotes the signed integral with gcd(q,q')=1 as in
BlueHarperJoin (including the carrier e(X alpha)), then

    |B| << X L sqrt(w w') (1+delta J) + O_delta(X L^-12)       (1)

for every FIXED 0<delta<=.05. The first implied constant is
absolute for the given shell family. In particular the estimate
is o(X L J sqrt(w w')) uniformly in both endpoints, and gives
O(X L) when w w' <= J^-2. More sharply there is some function
A(X) tending to infinity for which w w' <= (A(X)/J)^2 suffices,
without identifying its rate. The assertion o(...) is not
O(X L) for arbitrary whole doubled intervals. If the uniform
moving-threshold SMS treatment becomes available, the same
proof gives O(X L sqrt(w w')) for the full range by taking
delta=C/J, provided its off-axis error is O(X L^-12) or better.

## 1. Matching the signed tail to its positive obstruction

Write P_D=sum_{q in I,D|q} Zq and similarly with I'. For
ANY independent bounded arithmetic masks inside the intervals
VAS, applied to a multiplier directly on D in the divisor
expansion, bounds the signed sum over any subset of D>=D0 by
   X^(1+o(1)) (X/T)/D0,
even after replacing mu(D) by arbitrary bounded coefficients.
For D0=X^.1 this is O(X^.991). The same bound is valid with
the sum of the absolute values of the individual shell integrals
over these D: choose their unimodular factors AFTER integration.
This is not a sum of integrals of absolute values.

For precision the positive obstruction in
VaughanHarperPhysicalSpokes uses the wider interval
[T^.57,T^.60], T in [X^.99,X^.995], T^.04<=D<=T^.05.
Use there the same P_D on both sides and the SAME nonnegative
smooth Phi(m/T) dm/T as in its lower bound. Its sum of positive
energies is >>X L^2. Replacing only conjugation by the signed
pairing with carrier e(m), the sum of absolute individual
integrals is O(X^.98): VAS uses only scaled smoothness of the
weight and .01-.99*.04<-.029. At each displacement h its
integer M=X+h is nonzero, hence the common divisibility of
the two large spikes forces D|M; the complete gcd majorant
handles all other points. This is a statement about the whole
signed sum at that D, not just spike locations. The wide-box
lower bound is NOT asserted for I contained in [R,2R].

For (1), first apply the BPC deletions to the uncut intervals
at requested precision L^-20, using P0=X^.1. In the notation
of BlueHarperJoin section 1 the surviving projections have
D=d E. Remove all E>1 using the preceding absolute sum over
D>=X^.1, since their prime factors exceed P0. Each D occurs
once. This VAS step can also be performed before BPC if the
full BPC deletion sum is corrected by its intersection with
the VAS set. The remaining D are the squarefree integers

    D<=exp(C1 L^(2/3) J^(1/3)),   p|D implies p<=L^C.           (2)

There is no subtraction of positive estimates for discarded D.
In particular we do not appeal to a bound on the positive norm
of a full wide interval over large D.

## 2. Uniform leading constant in the fixed-threshold SMS step

Use the SMS splitting Y(q) at primes <=T^.13. For Y(q)>=T^delta
the full square of the divisor-vector norm satisfies
    sum_D int Phi(m/T)|P_D^high|^2 dm/T
          << X L w + O_delta(X^(1-c(delta)))                    (3)
for some c(delta)>0, with absolute first constant. To see this,
all off-both-axis estimates in SMS are power savings for fixed
delta, uniform in I. The smoothing error and the unmasked
physical-diagonal Mertens error in SharpMirrorDyadicDivisor
(SDD) likewise save a power. The only size terms are:
(a) the zero shift axis plus intersection using SDD (3);
(b) the physical diagonal of the full interval by that same
estimate, and of the low-Y mask by the rough-part large sieve
in SMS section 1. The latter uses primes >T^.13 with a fixed
cutoff exponent, bounded multiplicity and
q/Y(q)>=T^(4/7-.05). Its constants are independent of delta.
In each case the charge is bounded by an absolute multiple of
 X sum_{q in I,squarefree} tau(q) sigma_1(q)/phi(q)^2.

Indeed this sum without X is O(w L+R^(-1/2)). Majorize by
 R^-1 sum_{q in I} tau(q) prod_{p|q}(1+C2/p)
and expand the product over squarefree l|q. Write q=l m,
tau(q)<=tau(l)tau(m). The divisor hyperbola bound
 sum_{m in I/l} tau(m) << w (R/l) L + sqrt(R/l)
follows by counting the smaller divisor up to sqrt(2R/l).
After multiplying by C2^omega(l) tau(l)/l both series converge
with the additional 1/l or 1/sqrt(l), respectively. This
proves (3), including its uniformity claim. Restrict the
positive norm to (2) only after obtaining (3).

## 3. Short intervals with very little small-prime mass

For Y(q)<T^delta write q=x b, x=Y(q), b rough at T^.13.
The squared positive norm over (2) by VaughanHarperWindows
is at most an absolute constant times
   X L sum_{x<T^delta,squarefree} tau0(x)/phi(x)
                        sum_{b in I/x,rough} 1/phi(b)
plus a fixed power-saving error. As in BlueHarperJoin,
tau0 counts divisors on primes <=L^C and the x sum alone is
O(J(1+delta L)). The b sum is O(w/L) uniformly: its interval
is at scale M=R/x>=T^.52 with length <=w M, b/phi(b) bounded,
and it has O(w M/L) rough integers.

Here is an elementary verification of the last count to avoid
a possible loss at short endpoints. Set Z=T^.01,
G=sum_{r<=Z} mu(r)^2/phi(r) >> L by the squarefree harmonic
sum. Define y_r=mu(r)/(G phi(r)) for r<=Z. Choose coefficients
lambda_d/d=sum_{r<=Z,d|r} mu(r/d)y_r. Then lambda_1=1,
|lambda_d|<=d, and sum_{d<=Z,r|d} lambda_d/d=y_r by inversion.
Majorize the rough indicator by (sum_{d|b,d<=Z} lambda_d)^2.
Counting multiples of lcm(d,e) gives at most
 w M sum_r phi(r)y_r^2 + O(Z^4) = w M/G+O(Z^4)
since gcd(d,e)=sum_{r|d,r|e} phi(r). This proves the count.
Thus the low-Y vector costs O(X L w J(delta+1/L)) plus
a power-saving error. All low and high terms, including their
mixed pairings, are now controlled by adding the norms inside
the same surviving coordinates and applying Cauchy to the
original signed integral. This proves (1).

For the little-oh assertion divide by X L J sqrt(w w'), take
limsup at fixed delta, then let delta decrease. Equivalently
if the supremum of this quotient is r(X)=o(1), use
A(X)=min(sqrt(J),1/(r(X)+1/J)). There is no implicit exchange
of a moving delta with an unknown power-saving constant.
