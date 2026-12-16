# Pointwise arithmetic arcs on every adaptive grid, and power-sparse alias tails

Paper argument, not a uniform bound on the minor arcs. Use the notation of
AdaptiveGridTZ.md; write lambda=1+log X, L=log(2lambda), and 0<epsilon<1/20.
Set P=X^(1/4-epsilon). In centered coordinates |t|<=1/2 let A be the union of
  |t-a/q| <= P/(qX),  2<=q<=P, (a,q)=1.
The zero arc is **not** included. For every real Q>=2,
  integral_{1/(2Q)<=|t|<=1/Q, A} |E_X(t)|^2/|1-e(t)| dt
      <<_epsilon X lambda L^2.                                   (1)
Hence in the alias band 1/D<=|t|<=1/R, the part on A costs
O(j X lambda L^2)=o(j X lambda^2) at **each** n, even for a different
bounded multiplier at each n. When D<=X^(1/4-2epsilon), the remaining
alias band, with a common multiplier |b|<=1, satisfies
  RMS_G H_{b 1_{alias\A}} <<_epsilon j X lambda^5 X^(-epsilon/2).   (2)
In particular, on any of the progressions G, for fixed c>0 the proportion
where the full alias term exceeds c j X lambda^2 is O_c,epsilon(X^(-epsilon/2)).
Only (2) uses the RH local energy bound. Neither estimate addresses |t|<1/D.

## Primitive zero masses
Let chi* run through primitive characters of exact conductor d<=P, including
zeta for d=1. Put B_d=P X^(epsilon/10)/d. Include all nontrivial zeros
rho=u+i gamma with |gamma|<=B_d, counted with multiplicity. Define
  A_d = 1_{d=1} + sum_{chi*} sum_{u>4/5} X^(u-1),
  C_d = lambda sum_{chi*} sum_{u<=4/5} X^(max(u,1/2)-1).
Then
  sum_d A_d <<_epsilon 1,          sum_d C_d^2 <<_epsilon X^(-.02). (3)
Use Montgomery and Jutila as stated in Thorner-Zaman
https://arxiv.org/pdf/1906.07717 (1.5),(1.6) for primitive conductors
at most Z and heights through T. Their family size is O(Z^2). Group d into
O_epsilon(1) boxes U<=d<=Z=min(P,U X^(epsilon/10)), U successive powers
of X^(epsilon/10), assigning endpoints once. Take T=P X^(epsilon/10)/U;
Z^2 T<=P^2 X^(.2 epsilon)<=X^(1/2-epsilon).
For u>4/5 Jutila gives count
  # {u>sigma} <<_epsilon (Z^2 T)^((2+epsilon)(1-sigma))
for sigma>=4/5. Slicing 1-u at intervals of width 1/lambda gives the first
claim by a convergent geometric sum (the exponent on X is strictly less
than 1 times 1-sigma). This does not discard a possible exceptional zero.

For 1/2<u<=4/5, Montgomery gives count over all d for u>sigma
  <<_epsilon lambda^13 X^(1.25(1-sigma))
since 3/(2-sigma)<=2.5. At fixed d>=2 use Thorner-Zaman
https://arxiv.org/pdf/2108.10878 Theorem 2.1 (2.1) with nu=.01,
bounding this count for the primitive subset by
  << (d B_d)^(2.41(1-sigma)) <= X^(.6025(1-sigma)).
Treat d=1 separately by the ordinary O((B_1+1)lambda) zero count
for u<=1/2 and RH above 1/2, or use the same fixed-modulus bound
by inducing to modulus 2, since all zeta zeros in the open strip
are preserved (the extra constant factor is harmless). For each bin
sigma<u<=sigma+1/lambda intersected with this range, sigma>=1/2,
the sum over d of the squared counts is at most the product of these
bounds. Multiplying by O(lambda^2 X^(-2(1-sigma))) leaves
O_epsilon(lambda^15 X^(-.1475(1-sigma))), and 1-sigma>=.2.
Summing O(lambda) bins by the triangle inequality in l^2 proves the
stated power margin. Zeros with u<=1/2 cost at most
O(lambda^4 X^(-1) P^3 X^(.2 epsilon)) in squared mass, by the
ordinary O(d(B_d+1)lambda) count for each d.

## Modulation in mean square
Write I_q=[-P/(qX),P/(qX)]. Uniformly over each reduced a/q as above,
  ||E_X(a/q+beta)||_{L^2(I_q)}
   << sqrt(X)/phi(q) sum_{d|q} sqrt(d) (A_d+C_d)
       + P lambda^C sqrt(P/(qX)).                                  (4)
Indeed, constant subtraction costs O(q) by geometric summation. Nonunits
in the prime sum cost O(lambda^2) by prime powers. Expand e(am/q) on
the units by characters modulo q; for primitive inducer chi* of conductor
d|q its coefficient is at most sqrt(d)/phi(q), by the induced Gauss sum
formula (zero unless q/d squarefree and coprime to d). Each inducer
occurs once. Replacing induced characters by chi* costs O(sqrt(q)lambda^2)
after summation, again by prime powers.

Split the smooth weight eta(m/(3X)) into smooth dyadic pieces g_Y(m/Y)
on compact subintervals of the positive axis, 1<<Y<<X, down to and
including m=1, with uniformly bounded scaled derivatives. Mellin inversion
and shifting -L'/L(s,chi*) from 2 to -1/2 as in AdaptiveGridTZ.md §1
give the pole if d=1 and the signed nontrivial-zero terms
  Y^rho integral g_Y(v) e(beta Y v) v^(rho-1) dv.
The residue at zero, if present, is O(1) per piece. The new vertical
integral is O(Y^(-1/2) (1+P/q) lambda^C) uniformly: apply the functional
equation on -1/2 and integrate by parts in log v above twice the
modulation scale, or bound the transform by
C_r min(1,((1+|beta|Y)/(1+|Im s|))^r). The same decay makes all zeros
above B_d negligible after all summations by taking r large depending on
epsilon, since (1+|beta|Y)/B_d << X^(-epsilon/10). Thus pointwise errors
cost O(P lambda^C) using sqrt(q)(1+P/q)<<P. For each remaining zero,
Fourier Plancherel in beta gives L^2 norm on the whole line O(Y^(u-1/2)),
also valid for the pole u=1. Summing over Y costs O(X^(u-1/2)) for
u>4/5, and O(lambda X^(max(u,1/2)-1/2)) otherwise. This proves (4)
without losing a factor sqrt(P/q) on the principal or near-one terms.

## Summing the rational incidences
For an arc meeting the shell one has q>=Q/2 and O(q/Q) possible signed
numerators, by |a|<=q/Q+P/X. Also 1/|1-e(t)|<<Q there. Thus it suffices
to sum q times the square of (4). The final error costs
O(P^4 lambda^(2C)/X). Using q/phi(q)<<L reduces the main sum to
  O(X L^2) sum_{q<=P} (sum_{d|q} sqrt(d/q) (A_d+C_d))^2.
For C_d the sum without prefactor is o(1) by Cauchy, (3), and
  max_{q<=P} tau(q) sum_{d<=P} C_d^2 sum_{m<=P/d} 1/m = o(1).
For A_d expand the square: the incidence coefficient at d,e is
  sqrt(de) sum_{[d,e]|q, q<=P} 1/q <= lambda sqrt(de)/[d,e] <= lambda.
This proves (1).

## Remaining aliases
Take M=ceil(X/P) and reduced Dirichlet approximants q<=M,
|t-a/q|<=1/(qM). Since D<=P X^(-epsilon), the zero arc does not meet
the alias band. Outside A one necessarily has q>P. Vaughan's estimate
as in AdaptiveGridTZ.md §1 gives |E_X(t)|<<X lambda^4/sqrt(P).
For one shell R<=Q<=D there are O(D/Q) aliases t+l/D in it at each t.
Cauchy in these aliases and folded Parseval on a+D Z give
  sum_{n in G}|H_{shell\A}(n)|^2
    << (1/Q) Q^2 (X^2 lambda^8/P) integral_{|t|<=1/Q}|E_X(t)|^2 dt
    << X^3 lambda^10/P,
using the local RH energy in AdaptiveGridTZ.md. Divide by #G asymptotic
to 2X/D, take square roots, then sum the j dyadic shells to get (2).
Chebyshev yields the asserted exceptional fraction. The power saving
is in an average; even one possible exceptional point remains an issue.
