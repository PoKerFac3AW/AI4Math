# Angular reuse of actual RH window energy: almost every center, including hard edges

Analytic proof under RH, not Lean. Supplement to AngularStrips.md and HardAngles.md. We retain the **signed** sequence Λ−1 until after summation by parts. The new conclusion covers every retained shell of AdditiveSaddle, including those below N^(2/3), with an exceptional set of angular centers. It does **not** guarantee that a prescribed center such as 0 avoids that exception. The prior high-shell bound without exceptions is separate.

## 1. New statement

Use λ=1+log N, T=exp((log N)^(2/3)), V dyadic from T through N/λ². As before, s=γ+γ′ and x=(γ−γ′)/s, Φ=s log(s/N)−γ log γ−γ′ log γ′. Define
  B_V(I)=∑_{γ,γ′≥V/λ²} ψ(s/(2πV)) s^(−3/2) exp(iΦ) 1_{x∈I}.
There is an absolute b>0 such that, for 0<δ≤1/32,
  ∫_{−1/2}^{1/2} ∑_V sup_{j≥0} |B_V([c−δ2^(−j),c+δ2^(−j)])| dc
       ≪ δ λ³ + T^(−b).                                                   (1)
In particular take any fixed A>0 and δ=λ^(−1−A). Outside a set of c of length O_A(λ^(−A)), one can prescribe a different dyadic shrinkage j≥0 in each shell, or omit that shell, and the sum of moduli is O(λ²). Endpoints may be included or excluded. The cost in the original triangle is O(Nλ²). This controls actual hard ratios with no uniform-spacing assumption on zeros. For example the guaranteed aperture λ^(−2) outside a set of measure O(1/λ) is much wider on polynomial intermediate shells than the deterministic aperture Vλ/N of HardAngles.

## 2. A local, deterministic sufficient condition

Put H₀=N/V, m=floor H₀ and W=N D/V. Define f(n)=Λ(n)−1 for n≥1 and zero for n≤0. Use
  L_j(n)=∑_{0≤r<j} f(n−r),
  P(n)=L_m(n)/m,    Q(n)=(1/m)∑_{j=0}^{m−1}L_j(n),
  U_V(n)=m |P(n)|²+|Q(n)|²/m   for 1≤n≤3N, zero elsewhere.
The exact identity f(n)=P(n)+Q(n)−Q(n−1) holds before truncation. The verified RH_all_D and RH_discrete_cramer imply
  ∑_n U_V(n) ≪ N log²(2V).                                                (2)
Indeed for n≥j the squared L_j sum is O(N j(1+log(3N/j))²), while the initial n<j cost O(j²) by Cramér. Average over j≤m by Cauchy and use j(1+log(3N/j))²≪m(1+log(3N/m))². These are exactly the genuine increments, with no auxiliary assumption on pair correlation.

For any center a put
  M_V(a,W) = ∑_n U_V(n) (1+|n−a|/W)^(−2).
For smooth φ supported in [−2,2] define B* with test φ((x−c)V/D) in place of the interval. Let a_±=(1±c)N/2. For |c|≤3/5 and
  V^(11/24) ≤ D ≤ V/32
we have the deterministic bound
  |B*| ≪ ((1+V/D²)^4/N) √(M_V(a_+,W) M_V(a_−,W)) + log³(2V)/√V.         (3)
The limit 3/5 rather than 1/2 does not change the proof: |x|≤3/5+1/16 keeps both sides above the lower cutoff for large N, and the tilted slopes are uniformly bounded. The right side can be used for each actual center independently, including 0. For D≥√V the loss factor is bounded.

Proof: repeat the tilted ratio calculation of HardAngles §1. The η-flatness and Fourier-tail error O(√V log²(2V)D^(−4)) remains below the stated error even with the new lower D. Denote by K(n,p) the exact physical kernel of the integrated tilted expression, multiplied by the two smooth factors η(n/N)η(p/N) but not the two f's. Before summing n,p, for r,s′∈{0,1} we have
  |∂_n^r ∂_p^s′ K(n,p)| ≪ H₀^(−r−s′) (1+V/D²)^4
      (1+|n+p−N|/H₀+|(1−c)n−(1+c)p|/W)^(−4).                            (4)
Indeed differentiate the original tilt before the change of variables: each derivative of an exponential supplies O(1/H₀) times a smooth bounded factor t exp(α v/D) whose scaled derivatives have at most polynomial growth in |v| on the tilt support. Derivatives of η cost O(1/N). The same four Fourier integrations as in HardAngles give (4).

Transfer the differences in f=P+∇Q to the kernel in both variables; no endpoint remainder occurs since Q is zero at nonpositive integers and the kernel vanishes beyond 2N. A unit change in an argument changes the displayed weight by a bounded factor, since W≥H₀≥1. The four terms are therefore bounded by a constant times the sum of
  (1+V/D²)^4 m^(−1) √(U_V(n) U_V(p))
        (1+|n+p−N|/H₀+|(1−c)n−(1+c)p|/W)^(−4).
Each factor m^(−1/2) is justified by |P|≤√(U_V/m), |Q|/H₀≤√(U_V/m). Solve the two linear forms to see that the last weight is bounded by
  C(1+|n−a_+|/W)^(−1)(1+|p−a_−|/W)^(−1)(1+|n+p−N|/H₀)^(−2).
The last factor has row and column sums O(H₀), which cancels 1/m up to a constant. Cauchy and division by N in the saddle identity prove (3). This proves an actual local estimate, not an inversion of an absolute-value majorant.

## 3. Integrating and sharpening the edges

For either sign,
  ∫_{−3/5}^{3/5} M_V(a_±,W) dc ≪ (W/N) ∑_n U_V(n).
Thus a smooth test of width D/V has L¹(dc) cost
  O((D/V)(1+V/D²)^4 log²(2V) + log³(2V)/√V).                            (5)
We apply (5) also when c is translated by at most δ, always staying inside [−3/5,3/5]. For the interval of radius r=δ2^(−j) use the smooth approximation and telescoping edge decomposition from HardAngles §2, starting at D=rV, finishing at V^(11/24)≤D<2V^(11/24). Initial profile is centered at c and boundary profiles at c±r. For D≥√V the geometric sum of D/V is O(r). For the narrower terms,
  ∑_{V^(11/24)≤D<√V} (D/V)(1+V/D²)^4 ≪ V³ (V^(11/24))^(−7) = V^(−5/24)
along this dyadic progression. The final boundary neighborhoods of radius O(V^(−13/24)) cost O(V^(−1/24) log²(2V)) pointwise by the same unit zero count as HardAngles: each γ leaves O((1+V^(11/24)) log(2V)) choices of γ′. The same bound handles **all** r≤2V^(−13/24) at once by directly bounding the largest such window in absolute values. For larger r there are O(log(2V)) possible j, each with O(log(2V)) smooth tests. Bounding the supremum by their sum and using ∑_j r≤2δ gives
  ∫_{−1/2}^{1/2} sup_j |B_V([c−δ2^(−j),c+δ2^(−j)])| dc
    ≪ δ log²(2V) + V^(−1/24) log⁵(2V).
The dyadic sum proves (1), for instance b=1/48. This use of averaging is over the choice of angular mask; N remains fixed throughout.

## 4. Many masks, and the exact limitation of the global input

For smooth masks with D_j≥√V on one shell, sum the square-root costs in (3) by Cauchy. If
  sup_{n∈ℤ} ∑_j (1+|n−a_{+,j}|/W_j)^(−2) ≤ C
(and hence the reflected version also holds by replacing n by N−n), (2) gives the bound
  ∑_j |B*_j| ≪ C log²(2V) + (# masks) log³(2V)/√V.
In particular no extra factor equal to the number of masks multiplies the global energy, but the second error must still be included.

For instance, it suffices for a selected family with D_j≥√V to have
  ∑_{V,j} √(M_V(a_{+,j},W_j) M_V(a_{−,j},W_j)) ≪ N λ²                   (6)
to bound its whole signed contribution by O(λ²), **provided the separately summed saddle errors are also O(λ²)** (as in AngularStrips or with polynomially fewer than √V masks). A uniform local bound M_V(a,W)≪W log²(2V) for the selected centers would permit any smooth family of total physical width O(N/λ) per shell under this error condition. We proved the integrated version of this local assertion, not the pointwise one. Even under perfect bounded overlap the global (2) alone charges O(N log²(2V)) per shell instead of the needed O(Nλ), resulting in O(Nλ³) over all shells. This locates the missing logarithm exactly for this route. The exceptional set in (1) is not a statement about whether the unselected angles in the original triangle have small contribution.
