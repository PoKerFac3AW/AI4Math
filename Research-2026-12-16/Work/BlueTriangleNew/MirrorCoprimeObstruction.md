# Failure of sign-blind estimates after the full coprime cancellation

This is an unconditional counterexample for an enlarged coefficient
class, not for the true Mobius input or the frozen statement.

Retain every weight, shell and support condition of the first
physical formula in MirrorCoprimeParity. For each large X replace
mu(m) by epsilon_m mu(m)^2 on BOTH sides, with the same real
epsilon_m in {-1,1}. Retain coprimality and p/(p+1), the log slots,
the tapers, W and the signed e(X alpha) phase. For every fixed
0<delta<1/4 and X^delta <= T <= X^(1-delta) there are such signs
with real part of the resulting integral
                           >> X^2/T.
Here the smooth shell mask phi(z), z=X alpha/T, is nonnegative
supported inside (1,2) and positive at z0=3/2. In particular this
is polynomially larger than X log^2 X. There is no free choice
of a sign for each pair. The example does not preserve
multiplicativity of mu.

## 1. The single genuinely resonant log slot

Take a real smooth bump b between zero and one, supported in
(.24,.26) and positive near .25. Choose independent signs of mean

   b(m/X) cos(2 pi z0 T (2m/X-1/2) + pi/4).

No diagonal survives expectation: m=n>1 violates coprimality;
m=n=1 cannot reach the taper since 2K=o(X/log^2 X). Thus the
expected integral simply uses the displayed means on each side.
On their supports only bounded k,j occur and the log requires
k,j>=2. If k+j>=5 then (km+jn)/X>=1.20, so arbitrary integrations
by parts in z cost O_A(X^2 T^-A). Indeed the actual shell weight
  Phi_X(z)=phi(z) (T/X)/(1-exp(-1/X)e(-Tz/X))
has uniformly bounded derivatives of every fixed order and
converges smoothly to Phi(z)=phi(z)/(2 pi i z). Here e(t)=exp(2 pi i t).
For k=j=2 the taper factors are exactly exp(-2m/X), exp(-2n/X);
also w(2/K)=1. Put B(u)=b(u)exp(-2u) and
  F_X(t)=int Phi_X(z)e(-z t) dz.
These kernels are uniformly Schwartz. Write
  t=T(2m/X+2n/X-1).
Apart from (log 2)^2/zeta(2), the expected main sum is

 sum_{m,n} B(m/X) B(n/X) F_X(t) cos_m cos_n C(m,n),
 C(m,n)=mu(mn)^2 prod_{p|mn} p/(p+1),                         (1)

where cos_m is the cosine in the displayed mean.

## 2. Arithmetic density in this strip

In (1) one can replace C by its positive mean
  c=prod_p [(1-1/p)^2 + 2(1/p-1/p^2)(1-1/p) p/(p+1)]
with error o(X^2/T). Here are details avoiding any equidistribution
postulate for primes in short intervals.

Keep just the factors through a fixed P. These are periodic modulo
prod_{p<=P} p^2 in each coordinate, with mean the corresponding
finite product by CRT. The tail is bounded above in absolute
difference by the sum for p>P of
  1_{p^2|m}+1_{p^2|n}+1_{p|m,p|n}+(1_{p|m}+1_{p|n})/p.
On |t|<=D for D>=1 put H=X/T. For each fixed m there are
O(DH) possible n. The squares and the last terms therefore cost
O(XDH/P) using the count floor(X/l) for multiples of l,
interchanging coordinates where appropriate. The common-prime
term costs O(sum_{P<p<=X} (X/p)(DH/p+1))
=O(XDH/P+X log X). Summing dyadic D against Schwartz decay
gives O(XH/P+X log X). On any fixed |t|<=D the mesh of each
fixed residue class after rescaling by X is o(1/T).
Specifically replacing the sum by the corresponding density
times the continuous X^2 integral incurs O_{P,D}(X):
on each mesh cell the oscillating weight varies by O_P(T/X)
and the boundary cells number O_P(X). Exterior strips are
uniformly negligible as D tends to infinity. First let X grow,
then P and D; this proves the assertion, since each positive
Euler factor is 1+O(1/p^2).

## 3. Real part and size

In the continuous integral change variables to u=m/X and
t=T(2u+2n/X-1); the Jacobian in these coordinates is 1/(2T).
The cosine product is half the sum of
  cos(2 pi z0 t + pi/2)
and a difference-phase cosine of frequency 4 z0 T in u.
The latter is negligible by integration by parts in u.
By dominated convergence and Fourier inversion the sum (1)
divided by X^2/T tends to

  (c/4) int B(u)B(1/2-u) du * [ i Phi(z0)/2 - i Phi(-z0)/2 ].

This is strictly positive and real because Phi has positive
frequency support and i Phi(z0)=phi(z0)/(2 pi z0)>0.
Thus some realization of the real signs attains the claimed
lower bound. In particular a proof relying only on boundedness
of the signed squarefree weights, even after all exact local
coprimality cancellations, cannot close this particular shell.
The multiplicative or other genuinely arithmetic information in
mu is essential to distinguish this example.

## 4. Stronger obstruction: even the signs may be multiplicative

Under the same ordinary RH as the shell reduction, the real
part can still reach >>X^2/(T log^2 X) if the signs epsilon_m
are required to be **completely multiplicative**, including
epsilon_1=1. Thus even a generic real multiplicative sequence
restricted to squarefree integers need not obey the target.
This is not a counterexample for the particular assignment
epsilon_p=-1 at every prime (the Mobius input).

Independently choose epsilon_p at primes with mean
    b(p/X) cos_p log p / log X
and extend completely multiplicatively. With the squarefree
and coprime weights every surviving prime occurs only once
across both sides. As before 1 is outside the taper; a product
of two primes in (.24X,.26X) exceeds 2X. Thus expectation
leaves only two distinct primes in this interval. Retain
the factor (log X)^(-2) outside. Terms k+j>=5 are negligible
as before. For k=j=2 remove p/(p+1) at both primes and restore
the diagonal at a cost O(X log^2 X) before the outside factor:
the weights are bounded by log X on each side and the
correction is O(1/X) off the diagonal. This is o(XH),
H=X/T. Hence (1) now has C(m,n) replaced by
  Lambda_pr(m) Lambda_pr(n),   Lambda_pr(p)=log p,
with Lambda_pr zero off the primes.

We can replace each Lambda_pr by 1 with error o(XH), even
when H is below sqrt X. Write the remaining smooth weight
B(m/X)B(n/X)F_X(t)cos_m cos_n as E(m,n). Its modulus and
H times either first partial derivative are
  << (1+|t|)^(-3).
Choose V=floor(sqrt H). Replace Lambda_pr(n) by
  V^(-1) sum_{0<=r<V} Lambda_pr(n+r).
Shifting E instead shows an error O(XH log^2 X V/H),
by the derivative bound and the sum over n of the envelope
being O(H) uniformly in m. On n in the support, the mean of
Lambda-1 over these intervals has l1 norm
   << X log X / sqrt V
by the RH short-interval estimate BlueMirrorAssembly (2)
on a smooth plateau (or RH_all_D), followed by Cauchy.
Removing prime powers costs O(sqrt X log^2 X) in l1 by
counting them, as the averaging operator is l1 contractive.
For each n the sum over m of |E(m,n)| times the remaining
prime weight is O(H log X). All errors are therefore o(XH)
uniformly in the power range. Repeat for the other coordinate.
The same continuous calculation as in section 3, now with
c=1, proves a positive main term. The fixed outside factors
are (log 2)^2/(zeta(2) log^2 X), proving the claim.

The signs used here may depend on X,T. As in section 1 this
obstructs estimates uniform over a coefficient class, and
does not assert a fixed arithmetic sequence with infinitely
many large shells.

## 5. Localization: only the primes near X/4 must be varied

In fact there is an absolute-real-part obstruction of the same
size while fixing epsilon_p=-1 for **all** primes outside
(.24X,.26X), in particular every small prime. For primes inside
use the mean from section 4 times a parameter r in {-1,0,1}.
The expected real part is a polynomial in r of degree at most
two: each cofactor contains at most one of these large primes,
and none is shared. In its quadratic coefficient write m=a p,
n=b q with both large primes marked. If a or b exceeds one
then k a+j b>=6, so the corresponding integral is negligible
by the same integration by parts as in section 1. The quadratic
coefficient is therefore exactly the main term of section 4
up to o(XH/log^2 X). If this coefficient is c2 then
  E(1)+E(-1)-2E(0)=2 c2.
At least one attainable real part consequently has modulus
>= |c2|/2. This step is about the modulus of the real part;
it does not force its sign in the presence of the fixed input.

More generally choose the mean inside the interval as
   -(1-theta)+theta r b(p/X) cos_p log p/log X,   0<theta<=1.
The same calculation multiplies the quadratic coefficient by
theta^2 without introducing a relative error. With theta=X^(-delta/4)
the obstruction is still polynomially larger than X log^2 X.
For each r the number of primes changed from -1 has expectation
at most X theta and exceeds 3X theta with probability at most
exp(-(3 log 2-1) X theta), by Markov applied to 2^(number changed)
and independence. Such outcomes contribute negligibly by the
trivial O(X^2 log^C X) bound. Thus it suffices to change at most
3 X^(1-delta/4) prime signs in that one interval. In particular
even uniform agreement to o(1) in prime harmonic distance
sum_{epsilon_p=1} 1/p does not control the physical shell.
