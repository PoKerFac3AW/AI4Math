# Oriented exterior cancellation at one hard Goldbach endpoint

Paper-level exact identity, not a proof of the target and not a positivity assertion. Let N>=2 be an integer, m=N-1, K_ij=1_{i+j<=N}, a_i=Lambda(i)-1, b_i=1. Set S=a^TKa, B=b^TKb=N(N-1)/2, and C=a^TKb=sum_i(N-i)a_i. Then
S = C²/B - B^(-1) sum_{i<j,k<l; i+l<=N,j+k<=N<j+l} (Lambda(i)-Lambda(j))(Lambda(k)-Lambda(l)).
All labels lie in [1,m]; equality on boundary i+l=N or j+k=N is included and j+l=N is excluded.

## Exterior proof and genuine cancellation
Apply Cauchy–Binet twice to the 2x2 matrix [a b]^T K[a b]: its determinant is BS-C². In increasing row pair i<j and column pair k<l, the two signed minors of [a b] are a_i-a_j and a_k-a_l; each already cancels the uniform background. The monotone K entries give det K_{(i,j),(k,l)}=-1 exactly in the stated oriented region and zero otherwise (both off-diagonal entries must be 1 and the southeast entry must be 0; all other possibilities cancel). This invariant fixes the orientation by the two marked pairs, without any global ordering by quartet midpoint or complementary-pair convex order. Under ordinary RH, C=O(N^(3/2)) follows directly from the integrated explicit formula, since sum_rho 1/|rho(rho+1)| converges; hence C²/B=O(N), and only the signed oriented minor sum is the substantive remainder.

Quartets with a repeated label across the two marked pairs have absolute contribution O(N³ log(2N)): there are four choices of shared coordinate, and for each shared coordinate i, ignoring restrictions, the two absolute wedge sums multiply to at most (sum_j (Lambda(i)+Lambda(j)))². Sum in i and use sum Lambda<<N and sum Lambda²<<N log(2N). After normalization B this is O(N log N), so the formula may be restricted to all four labels distinct up to target error.

## Sign isn't decided by pairing order
Already at N=9, take the two exact signed arrays on the SAME eight labels
a+=(1,1,-1,-1,-1,-1,1,1),
a-=(-1,1,1,-1,1,-1,-1,1).
They have the same histogram, both underlying nonnegative weights 1+a, and both zeroth and first signed moments zero, hence C=0. Reversed-prefix calculation gives S+=4 and S-=-4: their prefix vectors are respectively (1,2,1,0,-1,-2,-1,0) and (-1,0,1,0,1,0,-1,0). Thus geometry of complementary-pair convex order plus these one-point constraints cannot determine signed orientation. These are abstract weights, not Mangoldt counterexamples.

## Exact lower-index summation and its limitation
Let A(x)=sum_{n<=x} a_n. Sum lower labels i,k independently to rewrite the oriented minor scalar as
sum_{j+l>N} [A(N-l)-(N-l)a_j][A(N-j)-(N-j)a_l].
The pure prefix term costs O(N³) by the RH L² norm of A. The two mixed terms, when fully summed, give twice sum_l [l(l-1)/2] a_l A(N-l). The weighted tail term is C² minus the weighted triangle sum with weights (N-j)(N-l). On adding these identities, the resulting double-primitive correction is exactly the existing convolution identity for prefixes: the coefficient difference from B is (N-j-l)(N-j-l+1)/2 in the lower triangle. So this regrouping does not independently control the mixed signed terms. Any useful completion must exploit more than the tautological lower-index summation.

## A bounded hard contribution (for orientation)
For 1<=h=j+l-N<=H, let L=N-l and M=N-j. Absolute product in the lower-index-summed expression is <= (|A(L)|+N|a_j|)(|A(M)|+N|a_l|). For fixed h, the sum is <<N³ log(2N) under RH: the A×A piece is O(N²) by Cauchy and RH prefix L², mixed pieces are O(N^(5/2) sqrt(log(2N))) by Cauchy and sum a²<<Nlog N, and a×a costs O(N³ log(2N)). Thus H<=log N is a fully controlled hard outer strip at O(N³log²N) before dividing by B. It does not bound the broad remainder and only uses coarse norms; no closure of the main signed sector is claimed.

