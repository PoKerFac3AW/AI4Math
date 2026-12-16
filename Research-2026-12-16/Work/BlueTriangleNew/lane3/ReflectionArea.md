# Reflection area: an exact signed alternative to the positive variance test

Paper proof under RH. Unlike ShiftCovariance.md this keeps the sign and gives an equivalence at the desired order. It needs neither a pair-correlation conjecture nor the assertion (generally unavailable here) that (Ψ(N)−N)²≪N log²N.

Let λ=1+log N, T=exp((log N)^{2/3}), and use dyadic integers h with λ²<h<N/T. On the **same** physical interval 1≤n<N, define
    f(n)=Λ(n)−1,       f_±(n)=[f(n)±f(N−n)]/2.
For h≤i≤N−1 let P_i,Q_i be the right-ended length-h box sums of f_+,f_- respectively. Put v_i=(P_i,Q_i),
    A_h(i)=Q_i P_{i+h}−P_i Q_{i+h},               I_h=[2h,N−h−1]∩ℤ.
Then the actual unsmoothed ordered centered triangle satisfies
    tri(N) = (1/2) Σ_h h^{−1} Σ_{i∈I_h} A_h(i) + O(Nλ²).                (1)
Both pure reflection-parity products vanish identically after summing in i, for **each** h. Only the oriented area of two neighboring box vectors remains. Moreover in (1) one may omit, simultaneously,
    |A_h(i)| ≤ λ^{−1} ‖v_i‖ ‖v_{i+h}‖,   or   min(‖v_i‖,‖v_{i+h}‖)≤√h.     (2)
The first condition deletes all exactly parallel or antiparallel vectors and a quantitative angular neighborhood, independent of the vector sizes. The second is optional. These costs do not require a sign hypothesis.

## 1. The two shifted triangles and the center

For this paragraph extend f to all positive integers by Λ−1, zero for nonpositive indices. Write D(m)=Σ_{a+b=m}f(a)f(b), and U(j)=Σ_{m≤j}(j−m)D(m), zero for j≤0. The identity in SingleEndpoint §1 gives U(j)=Σ_{r=0}^{j−1}(Ψ(r)−r)(Ψ(j−1−r)−(j−1−r)), so U(j)≪j² by the RH Cramér estimate. Let H be the largest dyadic integer ≤N/2. With t(m)=(1−|m−N|/(2H))_+, the left half including N gives
    Σ_{m≤N} t(m)D(m) = tri(N)−[U(N)−U(N−2H)]/(2H)=tri(N)+O(N).
The entire tent gives [U(N+2H)−2U(N)+U(N−2H)]/(2H)=O(N). Because D(N)≪Nλ by Chebyshev, deleting the center and subtracting the opposite side yields
    tri(N)= (1/2) Σ_m sign(N−m) t(m)D(m)+O(Nλ).
No exponential weight occurs in this identity.

Write X_i=Σ_{0≤d<h} f(i−d), and
    Δ_h=Σ_i X_i [X_{N−1−i}−X_{N+2h−1−i}].
These finite correlations have tent centers N−h and N+h: the multiplicity of offset sum r is (h−|r−(h−1)|)_+. With x=N−m the coefficient at D(m) in Δ_h is therefore (h−|x−h|)_+−(h−|x+h|)_+. For x>0 its ratio to h equals x/h when x≤h, 2−x/h for h<x<2h, and zero otherwise. Summing over all dyadic 1≤h≤H gives exactly 2 sign(x)(1−|x|/(2H))_+ at every integer x (including zero). Thus
    tri(N)=Σ_{h≤H dyadic} Δ_h/(4h)+O(Nλ).

## 2. Full scales, especially the edge cut

For h≥N/T the full Δ_h/h costs O(N(1+log(4N/h))²) by Cauchy and GlobalAdd.RH_all_D, including the first h−1 boxes via RH_discrete_cramer. Only endpoints ≤2N are needed. Their dyadic sum costs O(N log³(2T))=O(Nλ²). For h≤λ² the same Cauchy argument uses Σ_{i≤2N} X_i²≪Nhλ+Nh²: expand the square, count each pair at most h times and apply the true shifted upper sieve and its mean over 1≤d<h from MicrolocalHigh §1. The normalized sum costs O(Nλ²).

For the remaining h restrict Δ_h to i∈I_h. Outside I_h either i<2h or the reflected endpoint on the respective side is at most 3h. Nonpositive endpoints contribute zero. The total box power for 1≤i≤3h is O(h²) by writing X_i as a difference of two centered prefixes and applying Cramér. The other box has total power O(Nh(1+log(4N/h))²). The discarded amount after division by h is O(√(Nh)(1+log(4N/h))), whose dyadic sum up to N is O(N). In particular no cutoff at N is imposed on the sequence until this estimate has paid for all boundary terms.

## 3. Exact parity cancellation and remaining scope

For i∈I_h all i,i±h and both reflected endpoints are in [h,N−1]. The reflection R(i)=N+h−1−i preserves I_h and gives P_{R i}=P_i, Q_{R i}=−Q_i by reversing the h offsets. The two endpoints in Δ_h are R(i+h),R(i−h). Thus its restricted summand equals
    (P_i+Q_i)[P_{i+h}−P_{i−h}−Q_{i+h}+Q_{i−h}].
Each pure product is odd under i↦R i, hence sums to zero. The mixed part is A_h(i)+A_h(i−h); since A_h(R i−h)=A_h(i), its sum is twice the sum of A_h(i). This proves (1).

Finally ‖v_i‖²=(X_i²+X_{R i}²)/2. Hence either sequence of vectors at i or i+h has total squared norm O(Nhλ²). Under the first deletion in (2) Cauchy costs O(Nhλ) per scale before dividing by h. Under the second use |A_h(i)|≤‖v_i‖‖v_{i+h}‖ and Cauchy on the larger vector, at the same cost. Summing proves (2). A common rotation of a vector pair does not change its determinant; in particular any fixed linear polarization of the two streams contributes no self term. The remaining signed sum over noncollinear large pairs is not bounded here. Positive variance alone would charge both pure terms and generally costs an extra log.
