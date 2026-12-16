# Whole signed zero arc after exact removal of the short prime model

Paper calculation under ordinary RH. There is one residual signed quadratic
form below, not a further selection of gaps, signs or angles. This is not
a proof that the residual is bounded.

Let Y=log N, λ=1+Y, and take all dyadic exp(Y^{2/3})≤V≤N^{1/4}
(or the smaller upper endpoint N^{1/4−ε}). Put l=log(2V). Use the
smooth lower cutoff k(g)=κ(λ²g/V) and bump ψ of OneSideWeil, and
  K(g,u)=k(g)k(u) ψ((g+u)/(2πV))(g+u)^{−3/2}
           × exp(i[(g+u)log((g+u)/N)−g log g−u log u])
for g,u>0, zero otherwise. Write Z=∑_γ δ_γ on all real ordinates,
both signs with multiplicity. The shell B*_V is ∫∫ K dZ dZ.
By AdditiveSaddle and OneSideWeil the signed arc contribution to tri/N
is 2√(2π) Re[exp(3πi/4)∑_V B*_V] up to O(λ²), with the lower-frequency
arc and any outer partial shell already affordable. The smoothing of the
lower ordinate cutoff in this formula costs O(l²/λ+l³/√V) per shell.

## 1. An exact, genuinely short model

Take real even Schwartz ρ with integral one and smooth angular Fourier
transform supported in [−1/4,1/4]. Set ρ_l(t)=lρ(lt),
  M_l=ρ_l*Z,     R_l=F−ρ_l*F,   dF=Z,
where F(t) counts positive ordinates up to t for t>0 and is extended
oddly (values at jumps immaterial). Thus dR_l=Z−M_l(t)dt exactly.
This is a smoothed counting-law decomposition, not an identification
of the actual zeros with a model.

To identify the prime content, the standard Weil explicit formula with
h(t)=ρ_l(g−t), ĥ(ξ)=∫h(t)exp(−itξ)dt gives
  M_l(g)=h(i/2)+h(−i/2)+∫h(t)D(t)dt
      − (1/π)∑_{n≤exp(l/4)} Λ(n)n^{−1/2} ρ̂(log n/l) cos(g log n),
  D(t)=(Re (Γ'/Γ)(1/4+it/2)−log π)/(2π).
The test is entire of exponential type and rapidly decreasing on
fixed horizontal strips; the sum over the zeros is absolutely convergent.
Thus the smooth part includes the pole terms; it is not a prime
polynomial alone. Equivalently if dS=Z−D(t)dt, the residual includes
S−ρ_l*S and the corresponding correction from a primitive of D.
The argument below uses the convolution itself and does not need any
unquantified Selberg approximation.

For any V/λ²≤U≤16V we have
  ∫_0^U |R_l(t)|² dt ≪ U.                                                 (1)
In fact R_l(t)=∫ρ(z)[F(t)−F(t−z/l)]dz. For an interval length ≤1/l
with endpoints moving over [−3U,3U], the integral of the squared
count is at most 1/l times the number of ordered pairs at distance
≤1/l in [−4U,4U]. This is O(U) by the proved short-gap estimate in
OddLogRMS (3), including multiplicities: if 1/l exceeds 1/log(4U),
split the interval first into at most two equal pieces. Positive and
negative halves are handled separately. For |z|≤lU, partition length
|z|/l into O(1+|z|) such pieces and use the L² triangle inequality.
For |z|>lU even the crude F(t)≪(1+|t|)log(2+|t|) suffices by Schwartz
decay of ρ. Integrate in z by Minkowski to get (1). In particular,
by dyadically summing (1) on the support of k below 4πV,
  ∫_{V/λ²}^{4πV} (1+|log(g/V)|²)|R_l(g)|² dg ≪ V.                          (2)

## 2. Every term containing a low model vanishes to high order

For u in the support, uniformly for |ξ|≤l/4, the integral in g of
K(g,u)exp(iξg) is O_A(λ^{C_A} V^{−A−1/2}) for each fixed A.
Indeed the phase derivative is −Y+log((g+u)/g)+ξ. On the support
log((g+u)/g)≤log(4πλ²); thus the derivative has magnitude ≥Y/2
for large N. After g=Va all higher derivatives of the phase divided
by V and all scaled amplitude derivatives cost only fixed powers
of λ. Repeated integration by parts has no boundary terms.

To pair K with M_l(g), write the convolution as a sum over γ. For
|γ|≤40V Fourier inversion of ρ_l(g−γ) uses only the above frequencies
and costs O(l) per ordinate. There are O(Vl) of them. The remaining
ordinates have distance ≫|γ| from the support and their convolution
costs an arbitrarily small inverse power of V by Schwartz decay
and unit counts. Hence ∫ K(g,u)M_l(g)dg≪_A V^{−A} for every fixed A,
absorbing powers of λ using V≥exp(Y^{2/3}). Pair in u against either
Z or M_l(u)du; both have total variation O(Vl) on the support, using
the same convolution bound with |ρ|. Symmetry now gives
  B*_V=∫∫ K(g,u) dR_l(g)dR_l(u)+O_A(V^{−A}).                               (3)
This covers the whole smooth×smooth, smooth×prime, prime×prime and
model×residual combination via the exact low-pass identity. No
absolute-value estimate was made before the nonstationary integral.

## 3. The only leading term after differentiating both inputs

Define
  J_V(N)=∫∫ K(g,u) R_l(g) R_l(u) dg du.
Then uniformly,
  B*_V = −Y² J_V(N) + O(λ),           |J_V(N)| ≪ 1.                       (4)
Indeed integrate (3) by parts in each variable, obtaining the positive
mixed derivative ∂g∂u K against R_l(g)R_l(u). Factor K as
  exp(−iY(g+u)) d(g)d(u) H(g+u),
  d(g)=k(g)exp(−ig log(g/V)),
  H(s)=ψ(s/(2πV))s^{−3/2}exp(is log(s/V)).
Both d and its first derivative multiplied by R_l, restricted to
[V/λ²,4πV], have L² norm O(√V) by (2) and |k'|≪λ²/V.
For j=0,1,2, the transform of H^{(j)} has supremum O(1/V).
To see this, on a fixed bounded frequency interval use the scaled
second derivative estimate as in MixedZeroTrim (3), and outside a
large fixed interval integrate by parts four times before multiplying
by (iξ)^j. Thus all three convolution-reflection operators have L²
norm O(1/V) by Plancherel. Each term with neither derivative on
the carrier costs O(1); each term with exactly one costs O(Y).
With both derivatives on the carrier the coefficient is (−iY)²=−Y².
This proves (4) including the unbalanced ends, with no log λ loss.

Consequently the entire signed zero arc under discussion equals
  −2√(2π) N Y² Re[exp(3πi/4) ∑_V J_V(N)] + O(Nλ²).                         (5)
The missing estimate is precisely
  |Re[exp(3πi/4) ∑_V J_V(N)]| ≪ 1                                        (6)
uniformly in N, for this arc to be paid separately. The established
L² bound gives only O(λ) on the left. The carrier derivatives add,
not cancel: differentiating in the difference direction would remove
Y but does not represent dR_l(g)dR_l(u). In particular a short prime
model with mean-square remainder O(V) has removed all its own terms
without reducing the one leading high-frequency correlation.
Neither (6) nor the full pointwise triangle estimate follows here.
