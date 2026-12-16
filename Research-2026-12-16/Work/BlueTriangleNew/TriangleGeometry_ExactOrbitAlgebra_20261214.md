# Exact cofactor orbit algebra: two measures, reflection, and integral straightening

Paper identities; no approximation, numerical search, or Lean check. The source sequence is f=Λ−1=a*1 with a(n)=−μ(n)log n−δ_(n=1), by Λ*μ=−μ log and 1*μ=δ₁. Thus the identities below can be used on the exact physical n,m and unweighted d,e of the original triangle, not a Vaughan block that cancels against a different term. This note does not bound the entire signed triangle.

## Model I: reflecting and splicing lattice rulers

For positive integer L let the balanced ruler be ν_L = Σ_(1<=j<L) δ_j + (δ₀+δ_L)/2 − 1_[0,L]dx. It is invariant under x↦L−x, has total mass zero, and satisfies ν_(L+L')=ν_L+τ_L ν_(L') for positive integers L,L'; the adjacent endpoint halves sum to the interior unit atom. Such splices are associative. Tensoring two rulers gives two commuting axis splices. Dilation by positive integers means exact pushforward of measures (continuous density scales, step lattice is carried along); translated/dilated splices are still exact.

For K(X)=(ν_L⊗ν_H){nd+me<=X}, n,m>0, set T=nL+mH. Cutting then reflecting and reflecting then making the complementary cut differ by their common line. Since mass is zero and all mixed continuous measures give zero mass to this slanted line,
K(X)+K(T−X)=Σ_(nd+me=X, 0<=d<=L,0<=e<=H) w_L(d)w_H(e),
where the sum is over integer pairs and w is 1 inside and 1/2 at the endpoints. All points on the line form one truncated orbit of primitive step (m/g,−n/g), g=gcd(n,m), if the line has any lattice point. At T=2X there is a closed formula K(X)=half the weighted orbit count; no approximation or endpoint erasure. The identity also holds on integer-translated rulers with T replaced by n times sum of the two d-endpoints plus m times sum of the two e-endpoints. Splicing telescopes these identities with their half weights. On a general cell the exact reflected even component is fixed, but its odd component K(X)−K(T−X) remains an independent signed obstruction.

## Model II: exact frame exchange on polygon states

This model uses the stated point-inclusion convention of the polygon instead of Model I's half weights. The transition between the conventions is finite endpoint splitting, not an identification. An object is a bounded polygonal set P, with each face assigned its cut convention, and a primitive integral frame (α,β) of covectors on Z² with |det|=1. Define A(P) as area, L(P) as integer point count, and M_α(P)=Σ_(j∈Z) ∫_(α=j) 1_P dβ, where dβ means ordinary length in the β coordinate. Any unimodular complement β gives the same normalization, since on an α layer a different complement is ±β+kα. Define Δ_(α,β)=L−M_α−M_β+A. These four measures correspond, in frame coordinates, to the product of the two lattice-minus-Lebesgue measures. They are exactly additive on disjoint polygon subdivisions and covariant under GL₂(Z).

Apply the integer shear β→β+kα while α is held fixed. The frame-exchange identity is
Δ_(α,β+kα)(P)−Δ_(α,β)(P)=M_β(P)−M_(β+kα)(P).
Thus along every succession of elementary frame changes the exchange terms telescope by directional line family. Repeated splitting, integer coordinate shifts, and changes of frame respect equalities of polygon states because they act on the measures exactly. In particular, the one-coordinate orbit deficit L−M_α has become an exact invariant of the slice under integer shears of the complement, even though the mixed discrepancy need not be invariant.

For the actual cofactor triangle cut nd+me<=X, choose g=gcd(n,m), λ=(n/g,m/g) and a Bézout complement η with det±1. This is an exact integral straightening. In the transformed coordinates (t,y)=(λ,η), use the slice I_t of the polygon P. Then
Δ_(λ,η)(P∩{t<=X/g})
= Σ_(j<=X/g, j∈Z) (#(I_j∩Z)−|I_j|)
  − ∫_(t<=X/g) (#(I_t∩Z)−|I_t|)dt.
The first term is a sum of exact, primitive lattice orbit deficits on integer layers, unchanged by every complement shear η→η+kλ, which translates I_j by an integer. The difference in the second term is precisely the directional exchange term. This construction does not merely straighten the lattice while forgetting to transform the two mixed line measures.

## Jump exchange theorem and application

For integer X and fixed bounded P, let J_X D be the jump of the cumulative measure D(P∩{nd+me<=X}) at X (value minus its left limit). In the original axes n,m>0 make the moving boundary transverse to both one-coordinate line measures, so J_X Δ_(e1,e2)=1_(g|X)#(I_(X/g)∩Z). In the straightened frame, M_λ has an actual atom across the cutoff: J_X Δ_(λ,η)=1_(g|X)(#(I_(X/g)∩Z)−|I_(X/g)|). These are valid with open, closed, or assigned face conventions when the slice is defined accordingly. Therefore the frame exchange carries exactly the normalized slice length 1_(g|X)|I_(X/g)| between the two computations, including all boundary lattice points.

For positive cofactors and physical n,m and true a weights, summing the original-frame jumps gives the strictly live identity
Σ_(nd+me=X; n,m,d,e>=1) a(n)a(m)
= Σ_(r+s=X; r,s>=1) (Λ(r)−1)(Λ(s)−1).
Indeed group by r=nd,s=me, obtaining f(r)f(s). Its individual absolute size is O(X log(2X)) by Cauchy and the elementary Λ second-moment bound from Chebyshev. This controls only a single exact additive boundary; summing jumps with signs for all X up to N is still the original target. Neither straightening nor the reflection identity supplies a bound for the non-invariant exchange term or the full odd sum.

