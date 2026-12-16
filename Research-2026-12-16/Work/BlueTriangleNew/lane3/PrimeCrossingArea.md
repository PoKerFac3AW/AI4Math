# Prime-triggered area crossings and cancellation at arbitrary separations

Paper result under ordinary RH. This uses the actual ordered triangle, not a probabilistic model. It gives one deterministic multiscale compression and an estimate for all short transverse excursions taken together. It does not bound the unsigned area of every loop by its perimeter.

Let K be a large integer, L=1+log K, D=L², M=K/2. Put f(x)=log p−1 on the unit cells centered at primes p∈[1,K−1], and −1 on all other integer cells centered at 1,…,K−1. Use f=0 on the two exterior half cells in [0,K]. Let F(x)=∫₀ˣ f. The ordinary RH prefix bound gives sup|F|≪√K L². Replacing Λ by the prime-only weights costs O(KL²) in the sharp discrete triangle: the removed prime powers have total mass O(√K) by Chebyshev, and one keeps the centered other coefficient at each replacement, whose prefix is O(√K L²). As in CellTriangleAlternation the square-cell lift has an O(KL) error from the exact boundary. Thus
    A(K)=∫₀ᴷ F(x)f(K−x)dx+O(KL²).

## 1. Exact oriented path

On [0,M] put U(x)=F(x), V(x)=−F(K−x). Start the path at (0,0), take the straight segment to (0,−F(K)), follow (U,V), then take the straight segment from (F(M),−F(M)) to (0,0). Each segment to or from the origin has zero integral of U dV−V dU. Splitting the preceding integral at M and reflecting the second half proves
    A(K)=∮(U dV−V dU)+O(KL²)=∮ S dR+O(KL²),                       (1)
    S=U−V,     R=U+V.
Indeed S dR−(U dV−V dU)=d((U²−V²)/2). The straight segments may NOT simply be dropped from the S dR representation; in particular the first one contributes −F(K)²/2.

Chebyshev gives TV(S)+TV(R)≪K including the two closing segments. Along the physical part of the path, on the cell centered at n the derivative of S is
    1_{n prime}log n − 1_{K−n prime}log(K−n).
The unit negative drifts cancel. On the exterior half cell both derivatives vanish. Thus S is stationary except at true prime cells or their reflections. No estimate of a prime-pair lower bound occurs.

## 2. Deterministic crossing rule

Starting with S₀=0, whenever the continuous S first reaches distance D from its last recorded value S_{i−1}, record S_i=S_{i−1}+ε_i D, ε_i∈{−1,1}, and R_i at that instant. Stop at the end. There are at most TV(S)/D≪K/L² records. The final recorded value is zero since S ends at zero and all values lie in Dℤ. Every record on the physical part arises on a moving prime cell; each such cell contains at most one since its total change is ≤log K<D. Endpoints of plateaus are assigned to the moving segment that first hit the threshold. This is a deterministic hitting rule, not an assertion of independence of crossing signs.

Let S* be the last recorded value, a step path. Uniformly |S−S*|≤D. By Riemann–Stieltjes integration by parts against the continuous R,
    ∮ S dR=∮ S* dR+O(D TV(R))=−D Σ_i ε_i R_i + O(KL²).               (2)
All constants are independent of the number of cells or records. This error accounts in one charge for all oscillations below the reset threshold, including arbitrary returns on very different time scales.

There is a sharper exact structural freedom. For each integer edge e=(j,j+1), sort all crossings of that edge in chronological order. Consecutive crossings alternate directions and there are equally many of each. Pair the two directions by any bijection, for instance after sorting their R values independently rather than by time. For a matched pair write Δ=R_up−R_down. Then Σ_i ε_iR_i=Σ_pairs Δ. All pairs satisfying |Δ|≤D may be omitted at once, since D² times the total number of pairs is O(KL²). The same applies if both values are within D of any reference height depending arbitrarily on the edge. This is transverse, not temporal: two crossings separated by almost K positions can cancel. What remains is the explicit signed test
    |Σ_{pairs with |Δ|>D} Δ| ≪ K.                                         (3)
It is equivalent to the target at this accuracy. A sufficient but not necessary version sums the one-dimensional matching distances without signs. No pointwise RH bound alone proves (3).

## 3. Optional closed lattice version

Apply the same hitting rule independently to R, including the two straight segments. For each S record, replace R_i by the current R record (prior or subsequent at simultaneous hits). The error in (2) is ≤D² times the number of S records. Interleaving the two lists produces a closed nearest-neighbor path in ℤ², with coordinates (S*/D,R*/D) and length O(K/L²). A simultaneous hit can be ordered arbitrarily, since it changes the area by at most one unit. Then
    A(K)=D²·oriented_area(path)+O(KL²).
Here oriented_area means −Σ y Δx on horizontal edges. Opposite traversals of an edge cancel exactly regardless of time ordering. The remaining directed multigraph is balanced at every vertex and decomposes into simple directed cycles by following edges to a repeated vertex and deleting the resulting cycle. This includes all multiplicities without an independence assumption. For any fixed C, every cycle lying in a strip of width ≤C in *any* direction has absolute area ≤C times its perimeter: rotate coordinates and use the integral of the shifted transverse coordinate against the longitudinal increment. Hence all such cycles together can be omitted at O(KL²) regardless of their diameters, direction choices, and number. Large positive and negative cycles can still cancel; only their net oriented area of order K/L² is needed. No such global estimate is claimed here.