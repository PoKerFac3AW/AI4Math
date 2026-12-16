# Completing the numerator sum in the cross against X

Paper argument in the notation of BlueCenteredFirstPrime4 §§5–6. Take L=log N, H=N/K≥L², U=floor(√H/2), U<P, T=UP. Keep the fixed smooth V supported in (1,2). If
  H ≤ N^(1/6)/L^16,   T ≤ √N/(H L^16),
then the full signed cross Σ_k V(k/K) i^(-k) X_k Y_k / K is O(N(1+log(P/U))). All estimates here are for sufficiently large N. This is an alternative to §6 in that range.

## Completion

By §5b the frozen expression is
−4H Σ_{t=pe} c_t Σ_{a mod t}* V(4Ha/t) e(−Na/t) S(a/t).
The star uses reduced a in [0,t). The freezing cost O(THL⁶) is o(N). For t carrying a nonzero coefficient, t is squarefree and |c_t|≤L²/t up to an absolute factor. Split S as in §5a. The conductor-one contribution remains bounded by O(N(1+log(P/U))) by §6. The errors for the centering, nonunits, and replacing induced by primitive in the n sum are O(L²(T²+TL²+T^(3/2)L²))=o(N). Keep the inducing Gauss coefficient with its original dependence on a.

For a character of conductor r>1 at t=rm, the n expansion gives an a-independent coefficient bounded by √r/φ(t), times a character ξ(a) modulo t with conductor r, times the primitive weighted Mangoldt sum. The coefficient bound is at unit frequency, using squarefreeness. The numerator is summed BEFORE taking absolute values. Write w(a)=V(4Ha/t)e(−Na/t). With unnormalized DFT we have
  Σ_b |DFT w(b)| ≤ C_V t.
Indeed Poisson on the integer representatives gives t/(4H) times the periodized transform at (N+b+jt)/(4H), up to reversing the indexing of j. Summing b,j traverses the integers once; Schwartz decay gives the assertion. At arbitrary frequencies CRT gives |DFT ξ(b)|≤m√r, since r and m are coprime, the primitive factor is ≤√r and the other factor has at most m terms. This includes zero and nonunit frequencies. Fourier inversion now gives |Σ_a ξ(a)w(a)|≤C_V m√r. Consequently
  H |c_t| √r/φ(t) |Σ_a ξ(a)w(a)| ≪ H L²/φ(t).
The trivial numerator count also gives O(L²√r/φ(t)). Use the better bound for each conductor.

## Conductor summation

Summing m costs O(L)/φ(r), since φ(rm)≥φ(r)φ(m) and Σ_{m≤T} 1/φ(m)≪L. Put Ψ(χ)=max_{y≤N}|ψ(y,χ)|. Partial summation with G of bounded variation reduces the nonprincipal cost to
  L³ Σ_{2≤r≤T} min(H,√r)/φ(r) Σ_{χ mod r}* Ψ(χ).
Here the star means primitive. For r≤L^20 apply Siegel–Walfisz at y≥√N to exponent 40 (increase the modulus exponent to 21) and Chebyshev below. For R<r≤2R with R≥L^20, apply Akbary–Hambrook Theorem 1.2, eq. (1.1), https://arxiv.org/pdf/1309.2730. Bound the N term with √r, the other three with H. This gives per block
  ≪ L^(13/2) [N/√R + H(√N R + N^(2/3)√R + N^(5/6))].
Here HR≤√N/L^16, H√R≤N^(1/3)/L^16 by multiplying the two hypotheses and taking square roots, and H≤N^(1/6)/L^16. Thus even O(L) blocks cost o(N). This finishes the cross estimate.

## Consequence

For fixed ε>0 and N^ε≤H≤N^(1/6)/L^16 the extension in SignedSelf.md now allows replacing X² with (X−Y)² on the smooth band for P=√N/(HU L^16), at cost O_ε(NL). At H=N^(1/10) this reaches P=N^(7/20+o(1)), previously N^(17/60+o(1)) under the §6 conductor restriction. The surviving prime tail, the other bands and the full analytic formalization remain open. This argument does not sum absolute cross terms against separate tail layers.

## Finite replacement for the Poisson step

TriangleCross.packet_sum directly handles a finite sum of translated, modulated autocorrelations. To apply it to V, put A=t/(4H). The sampled function v(x)=V(x/A) is zero outside (A,2A). When A<1, there is at most one nonzero integer sample and the one-point autocorrelation suffices. For A≥1 take the least power of two B≥2A and interpolate on [0,B], starting with zero endpoints. At each stage insert all midpoints. An interval of length 2d adds a tent centered at its midpoint c, multiplied by v(c)−(v(c−d)+v(c+d))/2. The multiplier is bounded by ‖V''‖∞ d²/(2A²). At that level there are B/(2d) intervals, so the total sum of absolute multipliers over all levels down to d=1 is O_V(B²/A²)=O_V(1). The last interpolant agrees at every integer.

For t≥H and H≥4, B<4A≤t/4, so the translated tents have no wrap ambiguity. The tent of radius d is the cyclic autocorrelation of the indicator of [0,d) divided by d, translated by c. Its unnormalized indicator has squared norm sum d. With n=N modulo t, packet_sum gives O_V(m√r) directly. This avoids adding a smooth transform hypothesis to the arithmetic estimate. The interpolation argument and the identification of integer tents remain paper steps. The Lean theorem takes finite packet data, primitive χ, coprime factors and |g|≤1, and proves the entire bound for that data.
