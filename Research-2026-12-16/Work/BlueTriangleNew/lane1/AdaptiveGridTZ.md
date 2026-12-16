# Adaptive-grid high-frequency theorem via exact lattice coincidences
Paper proof under RH; the exponential-sum lemma is unconditional.
This version supersedes AdaptiveGridRMS.md. It also strengthens the
unrestricted high-frequency mean in HighQuarterRMS.md.
The two source papers used for the analytic inputs are indicated below.

Let lambda=1+log X, E_X(t)=sum_{m>=1}(Lambda(m)-1) eta(m/(3X)) e(mt)
as in AdaptiveSpectralPeak.md. Take 0<epsilon<1/20 fixed, X large,
R=ceil(lambda^2) 2^j, D=ceil(lambda^2) 4^j, j>=1 integral,
D<=X^{1/3-epsilon}. For any measurable |b|<=1 supported on
  X^{-2/5+epsilon} <= |t| <= 1/R,
put
  H_b(n)=integral b(t) E_X(t)^2 e(-nt)/(1-e(t)) dt
over the circle. For G the points in [X/2,5X/2] in any fixed
integer residue class a modulo D, including the actual a=0, we have
  RMS_G H_b <<_epsilon X log(2lambda)
      [lambda^{3/2} + (1+j) lambda sqrt(tau(D))].            (1)
In the alias band |t|>=1/D alone the first term is unnecessary.
In particular (1) is o(j X lambda^2) uniformly, since
tau(D)<=(2j+1)tau(ceil(lambda^2)) <<_eta (1+j)lambda^eta
for every eta>0 and j=O(lambda). For every fixed c>0 the fraction
of grid points exceeding c j X lambda^2 is O_{epsilon,eta,c}
(lambda^{-1+eta}). This is not an estimate of the maximum.
The multiplier may vary with X,j,a but must be common to the
centers in the specified grid.

We also prove for any |b|<=1 supported on
X^{-2/5+epsilon}<=|t|<=1/2, with no grid restriction,
  sum_{n in Z}|H_b(n)|^2 <<_epsilon X^3 lambda^3 log^2(2lambda). (2)
The remaining band |t|<X^{-2/5+epsilon} is not covered.

## 1. Uniform rational estimate including modulation
Suppose P<=X^{2/5-epsilon}, Q<=P, and
1/(2Q)<=|alpha|<=1/Q in circle coordinates with |alpha|<=1/2.
Put M=floor(X/(P lambda^{24})), choose a reduced approximation
alpha=a/q+beta with q<=M, |beta|<=1/(q M).
Since M/Q tends to infinity, a is nonzero and q>=Q/2.
For q>P lambda^{24} the classical Vaughan estimate gives
  |E_X(alpha)| << X/sqrt(P).
Indeed at endpoints q<=y<=6X use
  O((X/sqrt(q)+sqrt(X q)+X^{4/5}) lambda^4)
for the prime sum; see Tao https://arxiv.org/pdf/1201.6656,
formula (1.3) and the classical Vaughan estimate there. The three
terms fit by the lower bound on q, q<=M, and the fixed epsilon
margin. For y<q Chebyshev costs O(q), acceptable since M<=X/sqrt(P).
Transfer to the smooth cutoff by partial summation. The constant
part costs O(Q) by geometric summation.

For q<=P lambda^{24} we claim
  |E_X(alpha)| <<_epsilon X log(2lambda)/sqrt(q).            (3)
If q=1 use Chebyshev. Otherwise define
  B=(1+P/q) X^{epsilon/50}.
Then qB< X^{2/5-0.9epsilon}, |beta|X<=2P lambda^{24}/q.
The essential input is Thorner-Zaman,
https://arxiv.org/pdf/2108.10878, Theorem 2.1 **(2.1)**.
For q>=2, T>=1, 0<=sigma<=1 and any nu>0 it bounds the number
of zeros with real part >=sigma and height <=T summed over
all characters modulo this fixed q by
  O_nu((q T)^{(12/5+nu)(1-sigma)}).
No exception is removed. In particular we do not use the different
bound (2.2) conditional on the existence of an exceptional zero.
Every primitive inducer zero of positive real part is a zero of
the induced full character, with the same multiplicity. Taking
nu=1/100, (qB)^{12/5+nu}<=X^{0.97} for X sufficiently large.
Grouping by intervals of length 1/log X in 1-Re rho therefore gives
  sum_{chi mod q} sum_{rho of chi*, Re rho>=1/2, |Im rho|<=B}
                     X^{Re rho-1} << 1,
by a geometric sum. Here chi* denotes the primitive inducer.
The remaining zeros below real part 1/2 through height B cost
O(q(B+1)lambda/sqrt(X)) by the ordinary unit-interval zero count.

Split the smooth weight into smooth dyadic pieces m~Y with scaled
derivatives bounded independently before modulation, discarding
m<<X^{0.78} at cost O(X^{0.78}) by Chebyshev. This is acceptable
even at the largest small q. We verify
  sum_Y sum_{chi mod q}
    |sum_m Lambda(m) chi*(m) g_Y(m/Y) e(beta m)| <<_epsilon X.
For the Mellin transform of g_Y(v)e(beta Y v), the modulus is
bounded on 0<=Re s<=1 and on -1/2<=Re s<=2 is at most
  C_r min(1,((1+|beta|X)/(1+|Im s|))^r)
for every fixed r by integration by parts in log v. Apply Mellin
inversion to -L'/L(s,chi*) and shift from 2 to -1/2. Horizontal
limits may be taken avoiding zeros by the standard local partial
fraction formula. The principal pole occurs once and costs O(sum Y).
For the zeros of real part >=1/2 through height B use
sum_Y Y^{Re rho}<<X^{Re rho} and the preceding density bound.
Below 1/2 use O(lambda sqrt X) per zero with the unit-interval
count. Beyond B the total cost divided by X is
  O_r(q B log(2qB) lambda ((1+|beta|X)/B)^r),
which is o(1) by choosing r large in terms of epsilon. On the
left line the primitive functional equation bounds the logarithmic
derivative by O(log(2q(2+|Im s|))). Thus its total after integration
is O(q X^{-0.39}(1+|beta|X) lambda^C)=o(X), since
q(1+|beta|X)<<P lambda^{24}. A zero at 0 costs O(q lambda).
This proves the claimed sum over the blocks.

On units modulo q the character coefficients of e(am/q) have
modulus <=sqrt(q)/phi(q) by primitive Gauss sums and induction
(the induced sum is zero or a unit times a primitive Gauss sum).
For prime powers at nonunits and in changing a character to
its primitive inducer, each exceptional prime divides q and
contributes O(lambda) in log weight, so O(lambda^2) per character
suffices, or O(lambda^3) allowing the block count. We obtain
  O_epsilon(X sqrt(q)/phi(q)+sqrt(q) lambda^3+X^{0.78}+Q)
       <<_epsilon X log(2lambda)/sqrt(q),
using q/phi(q)<<log log(3q), proving (3). All these arguments
are uniform in the stated modulation.

## 2. Ordinary high-frequency energy
Use P=Q in section 1. It gives
  sup_{|t|~1/Q} |E_X(t)| << X log(2lambda)/sqrt(Q)
on the shell 1/(2Q)<=|t|<=1/Q, Q<=X^{2/5-epsilon}.
Under RH the local estimate in MicrolocalRH and AdaptiveSpectralPeak
gives integral over such a shell of |E_X|^2 << (X/Q) lambda^2
(use Parseval on the whole circle for bounded Q).
Thus Parseval for H_b costs at most
  O_epsilon(Q^2 X^2 log^2(2lambda)/Q * (X/Q) lambda^2)
per shell. Use the dyadic shells with Q starting at 2 and truncate
the last if necessary. There are O(lambda) of them, giving (2)
by disjoint frequency integration.

## 3. Folding and the arithmetic of the actual aliases
Set F=b E_X^2/(1-e). By Parseval on the folded circle,
  sum_{n in a+D Z} |H_b(n)|^2
    = D^{-1} integral_0^{1/D}
        |sum_{l=0}^{D-1} F(t+l/D) e(-a(t+l/D))|^2 dt.       (4)
At |t|<1/D in circle coordinates at most three aliases occur, so
the contribution of this band alone costs at most the bound (2)
times 3/D. For 1/D<=|t|<=1/R take the dyadic shells
1/(2Q)<=|t|<=1/Q, R<=Q<=D, truncating at either edge if needed.
There are at most 1+j shells. We claim at each folded t
  sum_{l in shell} |E_X(t+l/D)|^2
        <<_epsilon X^2 log^2(2lambda) tau(D)/Q.              (5)
Only O(D/Q) aliases are present. Use P=D in section 1. Those with
q_l>D lambda^{24} contribute O(X^2/Q) collectively.

For two remaining approximations, write alpha_l for the centered
representative of t+l/D. The difference of the rationals is
EXACTLY alpha_l-alpha_{l'}: after multiplication by D q_l q_{l'}
the error has absolute value <=D(q_l+q_{l'})/M
<<D^3 lambda^{48}/X=o(1) and is integral. Thus all these rational
numbers are translates of one a0/q0 by (l-l0)/D modulo 1.
Set g=gcd(q0,D), q'=q0/g, D'=D/g. Their denominators satisfy
  q_l=D q'/gcd(a0 D'+(l-l0)q',D)
because the numerator is coprime to q'. For each k|D dividing
that numerator, (k,q')=1 is necessary, and there is at most
one residue class of l modulo k. The shell is a bounded union
of intervals in l of total length O(D/Q). Moreover the actual gcd
is at most 2D q'/Q since q_l>=Q/2. Charging each gcd to that divisor,
  sum_l 1/q_l <= (D q')^{-1}
       sum_{k|D,k<=2D q'/Q} k O(D/(Q k)+1) << tau(D)/Q.
Together with (3) this proves (5).

Cauchy bounds the squared folded integrand on a shell by
  O(Q^2) [sup_t sum_l |E_X(t+l/D)|^2] sum_l |E_X(t+l/D)|^2,
where both sums are on the shell. Integrating the last sum unfolds
one ordinary shell. Apply the local RH energy again; (4) then costs
at most O_epsilon(X^3 log^2(2lambda) tau(D) lambda^2/D) per shell.
Since #G=2X/D+O(1), Minkowski over at most 1+j shells and the
non-alias band gives (1). This arithmetic folding does not assume
random signs or statistical independence between rational translates.
It gives no bound on exceptional individual grid centers.
