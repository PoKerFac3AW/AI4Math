# Completing the Xu moment comparison: joint Gram of letters and products

Supplement to AH_SpectralXu, using the same marked ACUE samples,
including the uniform choice of a selected root. The arithmetic
reference is [Xu v3, §6.2, formula (6.1) and Proposition 6.1](https://arxiv.org/pdf/2611.34546v3#page=20).
The following exact discrete formula shows that the unmarked entries
in the same leading Gram calculation match too, not only the detector
entries of the earlier note.

Write A_N[K] for the sum of the model letters of all orders d≤D
in AH_SpectralXu §1. Allow degree zero, and include repeated integer
indices in the ordered tuple definition. Assume fixed D and bounded
real symmetric kernels Riemann integrable on their respective cubes,
supported on total frequency ≤ψ<1. Define the discrete measure
    μ_N = Σ_{k=1}^N (k/N²) δ_{k/N},
and write μ_N^d for its d-fold product, with degree zero giving the
unit mass on a singleton. Then exactly

    E* A_N[K] conjugate(A_N[G])
      = Σ_{d≥0} (1/d!) ∫ K_d(u) G_d(u) dμ_N^d(u)
        − Σ_{d≥0} (1/d!) ∫ [K_{d+1}(u,w)G_d(u)
                         + K_d(u)G_{d+1}(u,w)] dμ_N^d(u) dμ_N(w).

Indeed at equal total degree the Palm multiplier is 1 and two
power sums pair by matching equal cycle sizes. The pairing weight
is the product of the cycle lengths for each matching, with every
permutation of repeated lengths counted. This is exactly the
power-sum norm z_λ. Summing ordered tuples against symmetric
kernels gives d! matchings for the two factors 1/d!, and a measure
k/N² per matched pair.

At unequal total degree the smaller product gains the additional
power sum P_{difference}/N. Thus the other tuple must have one
additional cycle, which matches that difference automatically once
the original cycles are matched. There are (d+1)! labelled matchings
when summing over the larger tuple with the smaller one fixed.
Its additional minus sign comes from the extra trace variable, and
the extra 1/N from uniform zero sampling pairs with the trace
normalization to give the very same measure k/N². No further size
condition appears because the matched power-sum degree is at most N.
There are no other cases.

In the limit dμ_N(w) becomes w dw in these Riemann sums. The two
lines are precisely the diagonal and the two signed off-diagonal
terms of Proposition 6.1. Moreover ordinary multiplication gives
A_N[K] A_N[G] = A_N[K ⋆ G] identically with the subset convolution
(6.1), because we included repeated ordered indices. Keep the product
on each side within total support <1 when using the Gram identity.
In particular any two short letters of support θ<1/2 can be
multiplied before pairing. With the mixed identity of AH_SpectralXu
this simultaneously realizes the leading detector, witness, and
short-letter/product Gram inputs specified in §6.2 on one half-grid.
This is a compatibility result for those moment data. It does not
transfer the full distribution of zeta or rule out additional tests.
