# Single physical shifted-pair criterion for the entire odd residual

Paper lemma, not Lean. This is sufficient, **not known necessary**, for the signed triangle. It is equivalent at the target order to a stronger positive middle-arc energy. Use the RH middle-arc reduction of AdditiveSaddle §1 with the smooth η chosen in SeriesResidual, supported on [0,1.9] and one up to 1.1. Let λ=1+log N, T=exp((log N)^{2/3}), A=λ, B=N/T,
    a_n=η(n/N)(Λ(n)−1) (n≥1),       E(t)=Σ a_n e(nt).
For d≥1 put η_{n,d}=η(n/N)η((n+d)/N) and
    R_d=Σ_{n≥1}η_{n,d}Λ(n)Λ(n+d),
    L_d=Σ_{n≥1}η_{n,d}(Λ(n)+Λ(n+d)−1),
    G_d=R_d−S(d)L_d,
where S is the singular series in SeriesResidual. These are **positive shifts**, not the additive pairs at k=N±d. Keep both variable endpoints in L_d. Define
    K(d)=log(B/d)+d/B−1,          A<d≤B.
Then the single upper bound
    Σ_{A<d≤B, d even} K(d) G_d ≤ C N λ²                                  (1)
suffices for the entire signed odd residual in SeriesResidual (1), hence for the centered triangle. No absolute value around G_d is intended. Nor is a bound for every partial sum or every scale needed.

## Proof

Take the nonnegative physical variance
    Q=∫_A^B ∫_ℝ |Σ_{x<n≤x+h}a_n|² dx dh/h².
Real h gives exact overlap length (h−|d|)_+. Thus
    Q=log(B/A) Σ a_n² + 2 Σ_{1≤d≤B} K_*(d)(R_d−L_d),
where K_*(d)=∫_A^B(h−d)_+dh/h² equals K(d) for d>A and log(B/A)−d(1/A−1/B) otherwise.

The diagonal is O(Nλ²). For 1≤d≤A the uniform shifted upper sieve of MicrolocalHigh §1 gives Σ_{d≤A}R_d≪NA, and Chebyshev gives |L_d|≪N. Hence this entire range costs O(NAλ)=O(Nλ²) even absolutely. One cannot by this argument replace A by λ² here: K_* near the diagonal is of order λ.

For the longer shifts, L_d has supremum and total variation O(N) as a function of d. For its Λ(n) term keep n fixed and vary η((n+d)/N); for Λ(n+d) change variables m=n+d and vary η((m−d)/N)1_{m>d}, including the jump at zero. Sum the bounded variations against Chebyshev. As K decreases and has size O(λ), the singular discrepancy Σ_{d≤D}(S(d)−1)≪log(2D) proved in SeriesResidual gives by partial summation
    Σ_{A<d≤B} K(d)(S(d)−1)L_d ≪ N λ².
This substitution is made over **all** d first. Odd d then contribute O(Bλ²), since one prime power has base 2, R_d≪λ² and Σ K(d)≪B. We have proved
    Q=2 Σ_{A<d≤B, d even} K(d) G_d + O(Nλ²).                              (2)

By real-line Plancherel and periodicity,
    Q=∫_{−1/2}^{1/2}|E(t)|² Σ_{k∈ℤ} P(t+k) dt,
    P(t)=∫_A^B [sin(π h t)/(π h t)]² dh.
For 1/(2B)≤|t|≤2/λ² take 1/(8|t|)≤h≤1/(4|t|), an interval inside [A,B] for sufficiently large N. This gives P(t)≫1/|t|. Conversely P(t)≪min(B,1/|t|,1/(A t²)). Nonzero translates cost O(Nλ/A) by Parseval. Below 1/(2B) use MicrolocalRH (3): the cost is O(B T log²(2T))=O(Nλ²). Above 2/λ² use MicrolocalHigh §2, which costs O(Nλ²) for the whole high-frequency range, not per shell. Thus Q≪Nλ² is equivalent to
    ∫_{1/(2B)≤|t|≤2/λ²} |E(t)|² dt/|t| ≪ Nλ².
The signed integral has multipliers of bounded size on this band, by the contiguous dyadic partition; its modulus is dominated by the displayed positive integral. This is the sole one-way step. No loss from counting frequency shells or time scales occurs in (2).

**Limit.** RH alone via the local prime variance bound presently used gives Q≪Nλ³. The elementary pair sieve supplies a constant-factor upper bound, not the coefficient 1 needed against S(d)L_d. The diagonal, small shifts, odd shifts, singular correction and exterior arcs above are paid; (1) for the remaining even shifts is open in this argument.
