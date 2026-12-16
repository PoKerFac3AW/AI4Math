# A physical Mobius bridge for the coprime mirror

Companion to BlueMirrorRegulator, still a paper argument under RH.
All normalizations and the smooth lower band cutoff are as there.
This exhibits a precise obstruction to treating g=1 as automatically
off-diagonal. The literal prime-prime component survives at positive
constant density. No pointwise triangle estimate is asserted.

For any fixed A, choosing B and C large enough, put
  H=exp(C L^(2/3) (log L)^(1/3)),   n_d=n/prod_{p|d} p^v_p(n).
In the regularized g=1 component, replace the integrand after
differentiation by
  sum_{d<H} mu(d) [ sum_{n>=1} chi(n) t^n e(-n alpha) c_d(n) ]^2,
  c_d(n)=d^-1 prod_{p|d}(1-p 1_{p|n})
                     [Lambda(n_d)-1_{n_d=1} log d].             (1)
The integrated error against W(alpha)e(X alpha) is O_A(X L^-A).
Here Lambda(1)=0. In particular the part where BOTH n,m are
prime equals 1/zeta(2) times the original prime-only middle
integral with the same error. This is an equality about that
subsum, not an upper bound for the parts involving composites.

## 1. Exact identity

For Re z>1 keep exactly primitive reduced denominators divisible
by squarefree d in Z_z. The Fourier coefficient multiplier at
n nonzero becomes
  prod_{p|d} (p^(-1-z)-p^-z 1_{p|n})
                prod_{p|n,p not dividing d} (1-p^-z).
Indeed locally retaining denominator p subtracts the imprimitive
a=0 mod p term from the full divisor average; equivalently use
the primitive Ramanujan factor p 1_{p|n}-1. The expression for
fixed d is entire after summing against k_n, by rapid decay.
Its derivative at zero is c_d(|n|). For d<H the replacement of
k_n by chi(n)t^n in (1) costs O(X^-10) even summed over d:
|c_d(n)| <= log(2nd), and H=X^o(1), so use the uniform small
error up to X^3 and the rapid bound thereafter.

In Mellin coordinates the condition d|q on a single side inserts
prod_{p|d}D_p(s,z) beside R(s,z), since the local normalized
coefficient is b/(1+b). Consequently g=1 admits Mobius inversion
into these squares: expand prod_p(1-D_p D'_p). This is absolutely
convergent on the displaced lines of BlueMirrorRegulator, locally
uniformly for the Cauchy circles. Thus it remains to discard the
d>=H tail BEFORE the physical Fourier replacement.

## 2. A reciprocal Mobius kernel

The operator proof in BlueMirrorRegulator sections 3-5 applies
verbatim with g replaced by d, except for the following changes:
the arithmetic weight is mu(d), and the remaining primes have
factor 1+1_{p|d}(E_p E'_p-1). The same separated norms hold.
On d~G, l|d, we need its section 4 estimate with mu, not mu^2.
For G>exp(L^2) use trivial summation, since the summed geometric
tail of G^(-1/L) is exponentially small. For smaller G retain
only l<=G^.1 as before. Set d=l n, M=G/l. The surviving sequence
is mu(l)mu(n)1_{(n,l)=1}. Expand the latter without mu(l) as
  sum_{a|n, p|a implies p|l} mu(n/a)
by Euler factors. Terms a>sqrt(M) cost
  << M^(3/4) prod_{p|l}(1-p^(-1/2))^-1 << M^(3/4) l^.25,
since all sufficiently large p satisfy (1-p^(-1/2))^-1<=p^.25.
For the remaining terms m=n/a~P=M/a >= G^.45. It suffices to prove
  sum_{m in I} mu(m) e(Q/m) <<_J P L^-J,   Q comparable to T P,    (2)
for every subinterval of this doubled range. Then sum 1/a with
the same Euler bound and use partial summation as before.

For (2) put U=P^.2, b=mu 1_{[1,U]}, c=mu-b. The exact convolution
identity mu=2b-b*b*1+c*c*1 follows from mu*1=delta_1; here 1 is
the constant sequence. The 2b term vanishes. For b*b*1 the free
variable has length scale >=P^.6; apply Suzuki Lemma 3 as before
and sum the two short variables harmonically. For c*(c*1) both
variables are >U, coefficients bounded by the divisor function.
Split into doubled intervals and apply Y. Suzuki,
https://arxiv.org/pdf/1811.02556 Lemma 5, pp.9-10, with the
product restricted to I. The bound per rectangle divided by P is
  << ((log Q)^(-D)+T^(-1/2)) (log Q)^(.5) (log(2P))^3
by the elementary second moment of the divisor function. Here
log Q << L+log G << L^2, log Q >> L^.6, and both variables
exceed exp(B_D (log Q)^(2/3)(log log Q)^(1/3)) after choosing C:
for log G<=L use the definition of H, and for log G>L use
log P >= .45 log G. The interval endpoints can be adjusted by
constant factors to meet the doubled-interval convention. Hence
choose D, B and C sufficiently large for all log costs including
the rectangles. This proves (2), and the rest of the operator
argument is unchanged.

## 3. The literal prime component

For large X, every prime in the physical support exceeds H.
Thus c_d(p)=log(p)/d for all d<H. Its paired coefficient is
sum_{d<H}mu(d)/d^2=1/zeta(2)+O(1/H). For precision, the
prime-only middle integral is O(X L^O(1)): the full centered
one in absolute-energy norm follows from BlueMirrorAssembly
section 1, K is negligible there, and prime powers exponent >=2
cost O(sqrt(X) L^2) pointwise against a weight of L1 norm O(L).
This pays the O(1/H) discrepancy. In particular a proof that
replaces the coprime condition by dropping all literal prime pairs
would erase a nonzero multiple of the unknown prime-only integral.

