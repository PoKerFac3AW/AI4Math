# The endpoint of the half-grid obstruction, and the first aliases

This supplements AH_SpectralBarrier. It extends the operator range;
it does not identify a zeta statistic with a random-matrix statistic.
All statements here are unconditional finite-ensemble or arithmetic
operator statements, not an AH disproof.

## 1. Endpoint theorem

Take a fixed finite list E_j, each satisfying the disjointness condition
of Barrier §1, and m_j=|E_j| in (0,1). Different E_j need not exclude
one another. Let Φ be a fixed holomorphic rectangular matrix function
of the variables z_j on the product of strips 0<Re z_j<1, of operator
norm ≤1 there. Use the simultaneous arithmetic multiplication matrices
of Barrier with coefficients c_j. For **any** θ_T>0 with limsup θ_T≤1,

   limsup ‖ Φ(m_1+B_{1,T}, …, m_s+B_{s,T}) ‖ ≤ 1,

where each B is the nonconstant Dirichlet convolution on n≤T^θ_T,
weighted on the 1/2 line. Matrix dimensions and the number of masks
are fixed. This includes asymmetric windows and distinct phases.
Only the diagonal convolution test is discussed; when θ_T approaches
one, analytic errors in replacing a time integral by its diagonal
are NOT included in this theorem.

**Finite reference.** The same ACUE configuration in Barrier §2 works
for every mask. Each analytic coordinate Z_{j,N}(w) is inside its
strip for |w|<1. Multiply a vector-valued polynomial by Φ evaluated
on these coordinates and integrate its norm squared over the angle
and configurations. Dropping degrees >N and letting the radius increase
to one gives exactly the simultaneous contraction. No global Taylor
convergence at the undamped operator is required.

**Uniform estimates.** Work throughout with energy cutoffs ≤2.
The creation estimate of Barrier (3) acquires at most a factor 2
on the squared norm. Delete active prime frequencies u<δ, where
0<δ<1/4 is fixed; the error in the nonconstant part is O(√δ)+o(1)
by the same weighted Cauchy argument, since total output energy is
≤2. The k≥2 part has squared norm O(1/L) by the same row weights.
Changing the remaining unit shifts to creation shifts incurs o_δ(1)
by the row and column counts ≤2/δ on repeated primes. The grid
low-frequency deletion costs O(√δ)+o(1) as well.

To justify this after applying Φ, fix a closed polydisk about m inside
the domain, with all radii at least r₀>0. Conjugate the operators
by diagonal weights exp(−D·energy), condition number ≤exp(2D).
The damped norms squared are O(1/D)+o(1) uniformly in θ_T≤2,
by Barrier §4 (all sums now extend at most to energy 2). Take D
fixed large enough for each norm to be <r₀/3 for all large T,N.
Taylor coefficients are bounded by r₀^−|α| by Cauchy. Telescoping
one factor at a time in each monomial, the total derivative bound
is ≤r₀^−1 Σ_{α≠0}|α|3^(1−|α|)<∞. Undoing the similarity thus costs
a fixed factor only. In particular the same deletions cost O(√δ)
in the limiting inequality, with constants independent of the
dilation below.

**Dilation and common Gram comparison.** Fix κ∈(0,.1) and take
T sufficiently large that θ_T≤1+κ/4. On the active prime side
δ≤u≤1+κ/4, replace c_j(u) by c_j((1−κ)u). This is the only
coefficient deformation. Its norm before composition is O(κ):
the difference is O(κu), and Σ_{u_p≤2}u_p/p=O(1).
The same holds after the holomorphic map by the damped argument.

Partition [δ,1+κ/4] into finitely many bins [v,v+h_v], disjoint
by endpoint convention, h_v≤h<κδ/4. In the reference retain exactly
the grid modes k/N with k/N in the corresponding scaled bins
(1−κ)[v,v+h_v]. **There is no high-mode subtraction error:** the
compression to the subspace with zero occupation outside the retained
bins is itself contractive, and compression erases every monomial
containing a discarded creation. This is an exact operation since all
paths only raise occupations. The same observation could also erase
the low grid modes directly.

Assign both sides rounded energy v for each mode in that pair of bins,
and take common rounded cutoff 1+κ/4. It contains the original active
prime space. Every grid occupation there has true energy at most

   (1−κ)(1+h/δ)(1+κ/4) < 1.

Thus the comparison has no loss from an arbitrarily large number of
low modes. All removed prime modes may be considered spectators, whose
positive energy only compresses the possible active space.

Within each bin the simultaneous creation vectors on the two sides
have limiting Gram matrix, entry (i,j),

   ∫_v^(v+h_v) conjugate c_i((1−κ)u) c_j((1−κ)u) du/u.

For the prime side use prime Mertens; for the grid side use the
Riemann sum followed by the substitution t=(1−κ)u. The common
minus sign on the grid has no effect. Choose isometric coordinates
for each list via its positive semidefinite Gram square root, padding
with unused modes as needed. Unitary changes within a bin preserve
rounded energy on every symmetric occupation degree. Orthogonal
spectators only give smaller compressions. The reduced dimension is
bounded for fixed δ,h,κ; its matrix entries after composition are
continuous functions of those square roots, since only finitely many
degrees can occur. This argument also handles rank-deficient Gram
limits. Thus the limiting bound is ≤1+C(κ+√δ) after first letting
T and the reference N tend to infinity at fixed parameters; now take
δ↓0 and then κ↓0. Nothing here lets D or a Taylor radius vary with T.

## 2. Exact ACUE aliases beyond the short range

Assume N≥2. Take the 2N-root model of Barrier §2. A Schur function s_λ multiplied
by the Vandermonde is the alternant with descending exponents
λ_i+N−i, 1≤i≤N; it is zero for length >N. The normalized discrete
inner product of two alternants is their signed matching determinant
modulo 2N, by geometric summation in each variable.

For degree d<2N only λ inside the N by N square survives, and those
survivors are orthonormal. Indeed if λ₁=N+1+t then the top exponent
is 2N+t. The remaining sum is ≤N−2−t, so there are at least t+1
zero rows, including an exponent t. This is an exact collision.
All square-contained exponents already lie in [0,2N−1].
Thus at d=N+1 the first deviation from the stable power-sum Gram
is precisely deletion of the trivial and sign representations:

  E P_α conjugate(P_β) = 1_{α=β} z_α − 1 − sgn(α) sgn(β),

for cycle partitions α,β of N+1, P_α=∏P_{α_i} and z_α=∏j^{m_j}m_j!.
The sign representation is already missing for continuous CUE at
this size; only the row is the additional ACUE loss.

At d=2N the only surviving partitions outside the square have
λ=(N+1+t,1^{N−1−t}), 0≤t≤N−1. Indeed avoiding the collision now
requires equality in the bound on the number of nonzero tail rows.
After reduction the top exponent t fills the unique hole; the
alternant becomes (−1)^(N−1−t) times the ground alternant. The
outside hooks therefore produce a single rank-one constant channel.

For distinct a,b≥1, a+b≤N, the exact disjoint-flavour identity is

   E [P_a P_{2N−a} conjugate(P_b P_{2N−b})] = ab.

This follows immediately from P_{2N−a}=conjugate P_a on the grid
and the short Gram identity for the partition (a,b). The means are
a,b; thus the displayed value is entirely the product of the means.
For comparison the stable degree-2N Gaussian prediction would be
zero for these distinct labels. This identifies a sharp sampling
alias, not a value of an arithmetic high-conductor sum. The latter
would require a separate comparison of mixed moments at degree 2N,
exactly what the short-range embedding does not supply.

