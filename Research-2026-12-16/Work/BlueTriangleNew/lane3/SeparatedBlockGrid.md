# From the separated coprime discrepancy to one common block grid

Paper theorem under ordinary RH, for exactly the range and coefficients of lane1/SeparatedPrimeResidual §1. No assumption about prime pairs in progressions is made. The conclusion concerns a fixed large K, not an average over K.

Use V=K^.02, K^.001≤|m|≤V, D₁<K^.071, D₂<K^.211, and the original 2≤d≤D₁, U<e≤D₂, (d,e)=1 and signed weights a_d c_e. They satisfy Σ |a_d|²/d≪1 and Σ |c_e|²/e≪1. The smooth frequency profile h is the sum of the dyadic bands there, so |h(m)|≪1/|m|. Write e₀(t)=exp(2πit), L=log(2K), Z=K/(de). Define
    C_r(t)=θ(r(t+1))−θ(rt)−r,     t=0,1,…,
where θ(x)=Σ_{p≤x} log p with p prime. Put
    T_r(m,Z)=Σ_{t≥0} C_r(t) b(t/Z) e₀(mt/Z),
    H(v)=∫ h(m)e₀(mv)dm.
For the actual, uncentered prime count P_de of SeparatedPrimeResidual, the following transfer holds:
    Σ_{d,e} a_d c_e Σ_{s≥1} P_de(s) H(s/K−1)
      = Σ_{d,e} a_d c_e Σ_{t,u≥0} C_e(t) C_d(u) b(t/Z)b(u/Z)
                                     H((t+u)/Z−1) + O(K^.92).                  (1)
Combining this with that note's O(K^.99) local-model and prime-power estimates gives the same block formula for B(K,K) with total error O(K^.99). In particular H remains signed, and neither θ nor H is replaced by a heuristic density. Z, which need not be integral, is common to the two factors of each pair. It varies with d,e.

## 1. Residues before and after freezing

For an individual s with a contributing pair of primes and b supported on a compact subinterval of (0,1), the primes satisfy p≈K/d and p′≈K/e. In this range both exceed d,e, so (s,de)=1. Precisely
    p≡d^{-1}s (mod e),     p′≡e^{-1}s (mod d).
After fixing representatives, the integer parameters of these two progressions run in opposite directions subject to one linear constraint. The values of the two prime weights at such linked positions do not factor into two single-progression theorems.

In the signed sum over s, write p=et+i, 1≤i≤e, p′=du+j, 1≤j≤d; thus s=de(t+u)+di+ej. This is just the grouping by residues and quotient, with a right-closed convention. For X=K/d=eZ, let P_m(X)=Σ_p log p b(p/X)e₀(mp/X). Replacing p/X by t/Z in both factors changes the sum by O(e(1+|m|)): each derivative costs O(1+|m|), the displacement is ≤1/Z, and Chebyshev bounds the total mass on the enlarged support by O(X). To insert the centering −e costs O_A(K^{−A}) by Poisson on b(t/Z)e₀(mt/Z), since Z≥K^.718 and K^.001≤|m|≤V. Consequently
    P_m(K/d)=T_e(m,Z)+O(e|m|),   P_m(K/e)=T_d(m,Z)+O(d|m|).
By the RH pointwise estimate in SeparatedPrimeResidual §2 (also implied by §2 below), |P_m(X)|≪√(X|m|)L. Insert both replacements in the product before integration. From the harmonic square costs,
    Σ_d |a_d| d^α ≪_α D₁^{1+α}   for α>−1
and similarly on the right. The total absolute error of this operation is
    ≪ √K V^{3/2} L (D₁ D₂^{3/2}+D₁^{3/2}D₂) + V² D₁²D₂².
The three exponents are at most .9175, .8475 and .604 respectively, proving (1). No assertion of a small change pointwise in s is involved.

## 2. What the recorded short-interval Lean theorems actually supply

The relevant inputs are lane5/GridBridge.lean (D i r is the square of ψ(i+r)−ψ(i)−r), lane5/GlobalAdd.lean:30, BlueGrid.RH_all_D:
    Σ_{i=0}^{P−1} (ψ(i+r)−ψ(i)−r)² ≪ P r (1+log(P/r))²,    1≤r≤P,
and lane3/BlueCramer.lean, GoldbachShortInterval.RH_discrete_cramer:
    Σ_{i<P} (ψ(i)−i)² ≪ P².
They are local Lean inputs under ordinary RH; the following application is on paper. In the first theorem the sum is over **all starts**, not just i a multiple of r. Simply dividing the bound by r for the fixed progression of starts would be unjustified.

Here is a loss-controlled way to use exactly those inputs. Let X=eZ or dZ and let M≤|m|≤2M be a dyadic input band. Write r₀=e or d, respectively, and choose r=r₀⌊Z/(8M)⌋, so r≈X/M and r≤X/(8M). Define
    W_i=ψ(i+r)−ψ(i)−r,
    Q(m)=r^{-1} Σ_{i≥0} W_i b(i/X)e₀(mi/X),
    A(m)=r^{-1} Σ_{j=1}^r e₀(−mj/X).
One has |A(m)|≥1/√2 by rotating phases into a sector of total angle ≤π/2. Let S_m(X) have the original Λ−1 coefficients. Then
    Q(m)=A(m) S_m(X)+O(√X).                                                   (2)
Indeed interchange the finite window sum and the i sum. Extend b by zero so no left endpoint is lost. At coefficient n the difference from the main weight is e₀(mn/X) times
    r^{-1} Σ_{j=1}^r e₀(−mj/X)[b((n−j)/X)−b(n/X)].
As a function of n/X the bracket average and its first derivative are both O_b(r/X). Including the outer phase the derivative is O_b((1+M)r/X)=O_b(1), on a fixed compact support. Discrete partial summation against ψ(n)−n and the displayed Cramér bound cost O(√X): the first differences of the entire weight have ℓ² norm O(X^{-1/2}). This proves (2).

Cauchy and RH_all_D at P≈2X give |Q(m)|≪√(XM)L. Parseval over a full period of length X, using the same all-start estimate, gives
    ∫_{M≤|m|≤2M}|Q(m)|² dm ≪ X r^{-2} · Xr L² ≪ X M L².
The shell lies in a single period for large K. The same bounds follow for S_m by (2). For P_m the higher powers cost O(√X) by Chebyshev and the unweighted constant sum is negligible by Poisson. Finally the freezing errors O(r₀ M) satisfy r₀² M≪X in the present range, so the bounds hold also for T_{r₀}(m,Z).

Applied to the two factors of the right side of (1), Cauchy per dyadic shell therefore gives only
    |∫ h(m)e₀(−m) T_e(m,Z) T_d(m,Z) dm| ≪ (K/√(de)) L³.
Summing these bounds with absolute weights costs O(K √(D₁ D₂) L³), at most O(K^{1.141} L³). The ratio to K L² is not shown bounded. This computation tests the available inputs; it does not claim this loss is unavoidable for a signed proof. The still missing estimate is for the signed double sum in (1) with fixed center, not another bound for one progression.

## 3. Official source interface checks

In the local goldbach-work/lean/Conjectures/Goldbach source:
* ApPartition.lean, Conjectures.Goldbach.ApPartition: exact partition of a finite real sum by k mod q for q>0. It justifies the regrouping, not decorrelation.
* GrhProgressionError.lean, Conjectures.Goldbach.GrhProgressionError: assuming full Dirichlet GRH, any unit residue class has Λ prefix error ≤C√X log²(2qX). It has no second linked prime on that class, and is not an ordinary RH theorem.
* GrhWindowsCenteredPrime.lean, Conjectures.Goldbach.GrhWindowsCenteredPrime: its statement under Dirichlet GRH gives existence for all sufficiently large X at each fixed q,a, with threshold dependent on q,a. No quantitative two-factor bound results.
* LargePrimeModulusPairMassDispersion.lean, Conjectures.Goldbach.LargePrimeModulusPairMassDispersion: pairs of primes in the same (X,2X] and one prime modulus q with X^7<q^8≤256X^7. This is not the unequal scales, composite moduli, or fixed integer equality needed in (1).

Source inspection does not imply these extra files are admissible imports in the frozen proof. The local Lean statements used above are the two RH estimates only; no external validation or submission is claimed.