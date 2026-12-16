# Microlocal RH bound for the **full true coefficient** window
Paper result. Use ShortNumerators.md for the window convention, not the
alternative centered variant. The proof uses no negative-moment hypothesis.

## Statement
Let λ=1+log N. Use dyadic h≤H, H comparable to N/λ², X≥2H+1 comparable to H (in the project H=2^{L−1}, X=cutoffH(L)=4H for L≥1),
l=2⌈log₂ N⌉, J=⌊X/l⌋, a=l(J−1), Y=X+∑_{j=1}^l s_j with the s_j
independent uniform on {0,...,J−1}. For each h and M=N,N−h,N−2h set
  d=M−X−a,   u(i)=Pr[Y<i≤Y+d],
  W(t)=∑ u(i)e(it)=e(Xt)∑_{j=1}^d e(jt)(J⁻¹∑_{j=0}^{J−1}e(jt))^l.
Here e(t)=exp(2πit). Take N large so M>2(X+a)+2 and J≥1. We have
0≤u≤1, supp u⊆[X+1,M], and u(i)u(M−i)=Pr[Y<i and Y<M−i].
Indeed for i≤M−X the upper cutoff Y+d is automatic, and at most
one reflected endpoint can be ≤X+a. If one endpoint is ≤X both
sides are zero.

Use D_h(v)=∑_{0≤j<2h} ε_j e(jv), ε_j=1 then −1 on the two halves.
For an interval I⊆[1,N] let
  Z_I(t)=∑_{q∈I} b_q ∑_{−q/2<k≤q/2,(k,q)=1} D_h(k/q) W(t−k/q),
  b_q=∑_{m≤N/q} μ(mq)log(N/(mq))/(mq).
Write Z for the full interval [1,N]. All these objects depend on h,M.
The common-clipped complete square is exactly ∫ e(−Mt) Z_I(t)^2 dt on
the unit circle. All frequency intervals below are in [−1/2,1/2].

**Theorem.** Assume RH. For 1≤T≤N/8 with R=T+32N/J≤N/4, and any one of
the three choices M=M(h),
  ∑_{h≤H dyadic} h⁻¹ ∫_{|t|≤T/N} |Z(t)|² dt ≪ N log³(2R).       (1)
In particular this controls the actual signed integral there, with the
11,8,2 weights and 12h normalization, including every common-Y boundary.
At T≈N/H this is O(N(log log N)³); it remains O(N log² N) through
T=exp((log N)^{2/3}). It is NOT an estimate of the isolated q>N/2 square.

For that latter choice of T, (1) still yields O(N log² N) when the
denominators are restricted to I=(P(h),N−D], under P(h)³≤Nh,
2D≤N, D⁴≤N³. On this arc all |k|>R and all q<N/R (except the zero
frequency, whose response vanishes) are negligible. Thus the theorem
bounds the genuine signed aggregate of only very large denominators and
low numerators. It does not say that summing absolute values of individual
denominators, or isolating a subsquare or coprimality class, is permissible.

## 1. Exact replacement by a smooth extension, not a sharp endpoint claim
Fix η smooth on [0,∞), identically one on [0,1], zero on [2,∞), bounded
between 0 and 1, independent of N. Set
  E(v)=∑_{n≥1} (Λ(n)−1) η(n/N) e(nv).
Then, with convolution in normalized circle measure,
  Z = W * (D_h E).                                             (2)
To see this, put c_q(n)=∑* e(−kn/q). The divisor identity ∑_{q|d}c_q(n)
=d·1_{d|n} gives for 1≤n≤N
  ∑_{q≤N} b_q c_q(n)=∑_{d|n} μ(d)log(N/d)=Λ(n)+log N·1_{n=1}.
At every i with u(i)≠0 all n=i−j, 0≤j<2h, satisfy
3≤X+1−(2H−1)≤n≤M≤N. Thus the atom at one vanishes, the convolution
in (2) ignores every artificial n>N, and the Haar difference annihilates
the constant 1. Equality holds as polynomials, before taking any subarc.
This uses actual Λ at every sampled index. No analogous small-T claim
for the bare sharp cutoff ∑_{n≤N}(Λ(n)−1)e(nv) is being made.

## 2. Local mean square of the smooth extension
For 1≤V≤N/4,
  ∫_{|v|≤V/N} |E(v)|² dv ≪ V log²(2V).                         (3)
Here is a proof, including x close to 1. Use a smooth dyadic partition
of unity on x>0, with summands supported in [L,2L] up to fixed constants,
L powers of 2. Equivalently allow a fixed wider support [L/2,2L].
Absorb η(x/N) into a weight g_L(x)=g(x/L)η(x/N); the profiles and
their derivatives in scaled coordinates are uniformly bounded. Keep
L≤4N; the bounded initial L≤8 can be treated directly as O(1) terms.
Write B=VL/N. For each L>8 we claim
  ∫_{|v|≤V/N} |∑_n (Λ(n)−1)g_L(n)e(nv)|² dv
       ≪ B log²(2+B).                                         (4)
For the Λ part apply the classical smoothed explicit formula to
g_L(x)e(vx). The pole gives ∫g_L(x)e(vx)dx. The trivial zeros contribute
O(L^{-2}) by absolute summation on x≥L/2>1. The pole cancels the
unweighted sum up to O(1): Poisson summation on g_L(x)e(vx) bounds
the nonzero frequencies by ∑_{k≠0} O_j(L(1+L|k−v|)^{-j}) for |v|≤1/4.
The remaining terms, up to sign, are
  I_γ(v)=∫ g_L(x) x^{-1/2+iγ} e(vx) dx
over all nontrivial zeros with multiplicity. The smoothed explicit
formula used here follows by Mellin inversion of −ζ'/ζ and residues;
see also T. Tao, 254A Supplement 3, Exercise 47,
https://terrytao.wordpress.com/2014/12/15/254a-supplement-3-the-gamma-function-and-the-functional-equation-optional/ .
Use the classical Riemann–von Mangoldt bound O(log(2+|u|)) zeros in
each unit interval [u,u+1], counting multiplicities.

For |γ|>100(1+B), the phase γ log y+2πvLy after x=Ly has derivative
bounded below by a constant times |γ| throughout 1/2≤y≤2, with
higher derivatives O_j(|γ|). Two integrations by parts give
|I_γ(v)|≪√L |γ|^{-2}. The tail is ≪√L log(2+B)/(1+B), uniformly.
If B<1 there are just O(1) remaining zeros, each costing O(√L);
this proves (4) on integrating over an interval of length 2B/L.
For B≥1 the same tail has integral of its square O(B log²(2+B)).
For the retained zeros apply continuous Plancherel on the whole real
v-axis:
  ∫_ℝ |∑_{|γ|≤100(1+B)} I_γ(v)|² dv
   =∫ |g_L(x)|² |∑_{|γ|≤100(1+B)} x^{iγ}|² dx/x
   ≪∑_{γ,γ' retained} (1+|γ−γ'|)^{-2} ≪ B log²(2+B).
The first inequality follows by two integrations by parts in log(x/L)
on the smooth weight. The second follows by counting zeros per unit
interval and summing an absolutely convergent kernel. This proves (4).
Minkowski over the dyadic L now costs at most a constant times
∑_{L≤4N} √(VL/N) log(2+VL/N) ≪ √V log(2V), proving (3).

## 3. Localization and the endpoint transition
In (2) split E=E_in+E_out at |v|=R/N. For |t|≤T/N and |v|>R/N the
circle distance between t and v is ≥32/J. Therefore
  |W(t−v)| ≤ N(2J·dist(t−v,ℤ))^{-l} ≤ N·64^{-l} ≤ N^{-11}.
Since |D_h|≤2h and ∥E∥∞≪N log N, the entire E_out convolution
restricted to this arc has sup norm O(h N^{-10} log N).
Use |A+B|²≤2|A|²+2|B|² **on the arc**. The E_out contribution
to (1) is negligible. Only for E_in now enlarge the output arc to the
whole circle. Parseval shows that convolution with W has L² operator
norm ≤1, since its Fourier multiplier is u(i)∈[0,1]. This remains true
for the discontinuous input cutoff and for each different h,M. Thus
the remaining quantity is bounded by
  2 ∫_{|v|≤R/N} |E(v)|² ∑_{h≤H dyadic} |D_h(v)|²/h dv.
No cross term or tail outside the localized output arc has been used.
The dyadic sum is O(min(H,1/|v|)) from the geometric sum bounds
|D_h|≤2h and |D_h|≪1/|v|. On |v|≤1/N use H≤N and (3) at V=1.
On each shell V/(2N)<|v|≤V/N use (3) and O(N/V). Dyadically from R
down to 1 this costs O(N log³(2R)), proving (1).

## 4. Precisely what is removed and what remains
For any q≤N and centered k with |k|>R, or k≠0 and q<N/R, the same
circle distance bound holds on |t|≤T/N. The k=0 response is D_h(0)=0.
The total discarded amplitude on this arc is O(h N^{-10} log²N), since
  ∑_{q≤N}|b_q| φ(q) ≤∑_{q≤N} ∑_{m≤N/q} log(N/(mq))/m ≪ N log²N.
At T=exp((log N)^{2/3}) we have R=o(N^{1/3}), so every q≤P(h) is
discarded automatically as P(h)≤N^{2/3}. The original thin upper
strip q>N−D has total contribution in the norm on the left of (1)
at most 64Nh per h before dividing by h: apply Parseval, |u|≤1 and
u supported in X<i≤N, then lane1/BlueEndpoint.endpoint_energy. Thus
the interval version costs O(N log³(2R)+N log N) by the square triangle
inequality. For D=0 there is no strip loss. These comparisons work on
the arc itself; the thin-strip norm need not be small on each individual
frequency.

For guardDen, localEdge and distant from lane1, first compare the entire
coefficient with the completed interval as in TrueSquareMellin §1. Only
then take subarcs in this realization. In particular the signed residual
for the completed realization is the sum of the integrals on
T/N<|t|≤1/2 of e(−Mt) Z_I(t)^2 with the three original weights.

## 5. The high end for the same realization
In fact on |t|≥1/λ the full Z also costs O(N log² N). In (2) discard
sources |v|<1/(2λ) using the W tail again; the distance is ≥1/(2λ)≥32/J
for large N. Apply contraction to the remaining source. The dyadic multiplier
is O(λ) there, and ∥E∥²₂≪N log N by Λ(n)²≤log(2N)Λ(n) on its support
and Chebyshev's estimate. This costs O(N log²N). The thin upper strip
is still controlled as above. For the lower strip 1≤q≤P(h), assume
1≤P(h)≤h and P(h)³≤Nh as in triangle_smooth_RH. The complete angular
square norm before division by h is bounded via Parseval and |u|≤1 by
the clipped low packet power. Indeed the numerator sum is real in physical space by pairing opposite residues, so the real-valued cut in the cited lemma agrees on X<i≤M with the unsmoothed row sum. The exact four allowed conditions are 1≤P, P≤h, P³≤Nh and spectrum(P,trueCoeff N)≤49 exp(6)P; the last uses only P≤N. By TriangleSpectrum.model_power and
BlueMobius.prefix_spectrum this is ≤8·49 exp(6) Nh; see also the matching
application in BlueRampRH.ramp_tail_energy. Consequently after summing h
the two excluded strips together cost O(N log N) in this norm, with any
cross terms paid by the elementary square triangle inequality.

Thus one actual remaining target in this realization, at
T=exp((log N)^{2/3}), is the **signed** sum
  ∑_{h dyadic≤H} ∑_{j=0}² c_j/(12h)
     ∫_{T/N<|t|<1/λ} e(−(N−jh)t) Z_{I(h)}(t)^2 dt,
where c=(11,8,2), M=N−jh enters Z itself and I(h)=(P(h),N−D].
The desired bound is O(N log² N). It is not obtained here.

## 6. Complete removal of the longest scales
For the same T=exp((log N)^{2/3}), the sum over all dyadic h≥N/T
of h⁻¹∫ |Z(t)|² dt on the **whole circle** is O(N log² N).
Indeed by (2) and Parseval contraction, per h it suffices to integrate
|D_h(v)|² |E(v)|²/h. For |v|≤1/h use (3) at V=N/h and |D_h|≤2h to
get O(N log²(2N/h)). On 1/h<|v|≤1/4 group into dyadic shells
V/(2N)<|v|≤V/N starting with V=N/4 and halving while V>N/h.
By (3) each costs O(N² log²(2V)/(hV)); this geometric sum, including
the log² weight, is O(N log²(2N/h)). On |v|>1/4 the cost is
O(N log N/h) by Parseval. Summing the first two bounds over the
O(log(2T)) levels gives O(N log³(2T)); the last sums to O(T log N).
The two strip bounds in §5 are O(N) per h after normalization, so
summing all long levels adds only O(N log(2T)) by the square triangle
inequality. There are just three fixed shifts; the common clipping
window was included from the start. No moving-cutoff error is repeated.

Together with MicrolocalHigh.md, one may therefore take the residual
in §5 with **both** restrictions h<N/T and T/N<|t|<1/λ². This is after
the whole-coefficient comparison in TrueSquareMellin.md §1; it is not a
claim about restricting the original remFreq deletion estimates to arcs.

