# Actual separated prime-pair discrepancy, with a power-saving local term

Paper theorem, ordinary RH only. This uses ExactWeightDilation,
SeparatedCoprimeTransfer and the smooth left weights of lane5/DilationDistribution.
The local-model cancellation in §3 below is unconditional. It does not use
a conjectured asymptotic for the number of prime pairs. All statements are
at a fixed large integer K.

## 1. The precise remaining arithmetic problem

Fix a smooth envelope b compactly supported inside (0,1). In the packet
B(X,Y) take h(m) to be a sum of dyadic smooth bands M^(-1) H_M(m/M)
supported on M<=|m|<=2M, with profiles uniformly smooth of every fixed
order, contained in K^.001<=|m|<=V=K^.02. Set
 G(u)=(b*b)(u) integral h(m) e(m(u-1)) dm,
where the convolution is continuous and e(t)=exp(2 pi i t).
Thus the signed odd bands are included. Use
 R=K^.05, D1=8RV<K^.071, U=K^.09, R2=K^.12,
 D2=8VR2D1<K^.211.
In SeparatedCoprimeTransfer take the smooth left weights a_d
from DilationDistribution §3-4 with flat part to .1 and beta=.4;
the harmonic square cost is less than .86. Only the bound O(1)
and a_1=1 are needed below. The right weights c_e remain exactly as
in SeparatedCoprimeTransfer and have harmonic square cost O(1).
The multiples identity does not require V<=R^.01; that restriction
was only for the original left contraction proof. Indeed
R2 D1 V^2 <= K^(1-.001) for large K. Consequently (1) there holds
with the present parameters. All sums over d,e below have
  2<=d<=D1, U<e<=D2, (d,e)=1.

For a positive integer r define the genuine weighted count
 P_de(r)=sum_{p,p' prime, d p+e p'=r}
       (log p)(log p') b(dp/K)b(ep'/K).
Use c_q^Ram(n) for the ordinary Ramanujan sum. Set
 S_de(r)=sum_{q>=1} c_q^Ram(r)c_q^Ram(d)c_q^Ram(e)/phi(q)^2 .
Only squarefree q contribute to this last display: for
(d,e)=1 at least one of c_q^Ram(d),c_q^Ram(e) vanishes at every
nonsquarefree q. This is the same local factor as LongPairLocal,
but not the same range or the same envelope.

Then
 B(K,K)=sum_{d,e} a_d c_e sum_{r>=1} [P_de(r)
        - S_de(r) (K/(de)) (b*b)(r/K)]
                   integral h(m)e(m(r/K-1)) dm + O(K^.99).                  (1)
Both the prime-power deletion and the whole displayed local prediction
are individually within the error. The signed discrepancy on the right
is not estimated. In particular (1) is not a statement of agreement
with the local prediction. The gain here is the rigorous removal of
the prime powers, linear terms and all local effects in an off-diagonal
geometry with different arithmetic scales and coprime dilations.

## 2. From actual centered inputs to genuine primes

Uniformly for X=K/d or K/e and m on the support, the centered sum
S_m(X) and its prime-only version have magnitude O(sqrt(X|m|) log K).
Their difference costs O(X^(1/4) sqrt(|m|) log K).
Here are details. The unweighted part costs arbitrary negative powers
of K by Poisson because X>=K^.789 and K^.001<=|m|<=K^.02.
For j=1,2,3 apply the smooth RH explicit formula to
 sum_n Lambda(n) b((n/Y)^j) e(m(n/Y)^j),    Y=X^(1/j).
The pole integral decays rapidly in m. For |gamma|<=C_j |m|
the zero integral is O(sqrt(Y/|m|)): in log(n/Y) coordinates the
second derivative of the phase is comparable in magnitude to |m|,
on the fixed compact support. The larger ordinates give arbitrary
decay by repeated integration by parts, and the trivial correction is
negligible. The unit zero count gives O(sqrt(Y|m|) log K).
For j=2,3 removal of higher prime powers from these auxiliary sums
costs O(sqrt Y) by Chebyshev. The part of the original sum with
exponents >=4 costs O(X^(1/4) log K) directly. Together these prove
the two assertions. Only ratios with |m| polynomially large were used.

For either coefficient vector w supported to D with bounded harmonic
square cost, Cauchy yields
 sum |w_d| d^(-s) << D^(1-s),  s=1/4 or 1/2.
Since integral |m h(m)| dm << V, the total replacement costs
 O(K^(.75) V log^2 K (D1^(.75) D2^(.5)+D1^(.5)D2^(.75)))
   << K^.97.
Grouping the remaining prime terms by r gives the first term of (1).

## 3. Cancellation of the full singular series, including large divisors

We prove uniformly for the above pairs
  sum_{r>=1} S_de(r) G(r/K) <<_epsilon K^(-.02+epsilon).                    (2)
At each prime p dividing de the local factor is
  1-c_p^Ram(r)/(p-1)=(p/(p-1)) 1_{p not dividing r}.
For p not dividing de it is 1+c_p^Ram(r)/(p-1)^2.
The product is absolutely convergent for fixed r (ignore the possible
zero local factors). Thus with P=2de,
 S_de(r)=C_de 1_{(r,de)=1} E_de(r)
             sum_{l|r} g_P(l)/l,
 E_de(r)=1 if 2|de, and 1_{2|r} otherwise,
 C_de=(de/phi(de)) times (1 if 2|de, 2 otherwise)
            times prod_{p not dividing P}(1-1/(p-1)^2),
 g_P(l)=1_{(l,P)=1} mu(l)^2 prod_{p|l} p/(p-2).
In particular C_de<<log log(3de). This identity pays attention to the
prime 2 even when neither dilation is even.

Let Z=K^.68, theta a fixed smooth cutoff equal to one through 1 and
zero from 2 on. On the part theta(l/Z), expand the coprimality condition
over divisors a|de by Moebius inversion. Including possible evenness,
r runs over multiples of an integer H<=(2a)l<< K^.962.
Poisson summation gives
 sum_{H|r} G(r/K)=(K/H) sum_{j integer} G_hat(jK/H),                        (3)
with Fourier transform in cycles; G vanishes outside a fixed compact
subset of (0,2). Since G is a convolution-envelope times a modulation
integral, |G_hat(v)|<=integral |h(m)| |(b*b)_hat(v-m)| dm.
For j=0 this is rapidly small in K^.001 and for j!=0 rapidly small
in |j|K/H, as K/H>>K^.038 exceeds 2V. Thus (3) is negligible to any
fixed power even after the polynomially many divisor choices.

For the rest put r=k l. Now k<=2K/Z and, on the support of g_P,
(r,de)=1 and the parity condition depend only on k. The elementary
summatory estimate
 sum_{l<=Y}g_P(l)=C_P' Y+O_epsilon(P^epsilon Y^(.5+epsilon))                (4)
is uniform in P for 0<epsilon<1/4. Indeed write g_P=1*v_P in Dirichlet
convolution. At primes not dividing P the local factor for v_P is
 1+(2/(p-2))p^(-s)-(p/(p-2))p^(-2s),
and at primes dividing P it is 1-p^(-s). Hence
sum |v_P(n)| n^(-.5-epsilon)<<_epsilon P^epsilon, by absolute
convergence off P and the finite product over P (for large primes
1+p^(-.5-epsilon)<=p^epsilon). Expanding the convolution, rounding
and bounding the missing tail proves (4) with C_P'=sum v_P(n)/n.

For each k use (4) on
 W_k(l)=(1-theta(l/Z)) G(kl/K)/l,
supported on l comparable to Y=K/k. The supremum plus total variation
is O(log K/Y): each band of G is a uniformly Schwartz function of
M(u-1) times the smooth envelope, so has bounded variation, and
there are O(log K) bands. The extra cutoff also has bounded variation.
The continuous term after l=Ku/k is
 C_P' integral (1-theta(Ku/(kZ))) G(u) du/u .
This is negligible by integration by parts against e(mu), since
u stays in a fixed compact subset of (0,2), and the derivatives
of the remaining amplitude, including the transition, are uniform.
The cumulative error over k is
 <<_epsilon K^epsilon sum_{k<=2K/Z} (K/k)^(-1/2)
 <<_epsilon K^epsilon K/Z^(3/2)=K^(-.02+epsilon),
renaming epsilon to absorb all polylogarithms. This proves (2).
Finally sum against K|a_d c_e|/(de). Each sum of absolute weights
divided by its index is O(sqrt(log K)) by Cauchy; hence the aggregate
local term is O(K^.99). This completes (1).
