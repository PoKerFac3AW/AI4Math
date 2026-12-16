# Signed low-frequency obstruction: what the endpoint-free kernel does not prove

This is an analytic note, not a Lean proof. It is **not** a counterexample for the exact von Mangoldt weights. It records why geometry and RH-sized norm inputs alone cannot force the saving. Write e(x)=exp(2πix), L=log N, T(g,h)=Σ_{a,b≥1,a+b≤N}g(a)h(b), T(g)=T(g,g).

## Same-sign packets

Fix a nonnegative nonzero smooth W compactly supported in (1/4,3/4), W(1−x)=W(x). Let Q consist of powers of 4 between N^(1/16) and N^(1/8); put A_q=L sqrt(q/N), B=max A_q, R=max Q, and
  f(a)=W(a/N) Σ_{q∈Q} A_q cos(2πqa/N+π/4).
Then Σ A_q ≪ B=o(1), Σ f² ≪ NB², and every interval of length h has |Σ f| ≪ L sqrt(h), by summing A_q min(h,N/q) on the two sides of N/h. Its full sum decays faster than every power of N by repeated finite differencing against e(qa/N).

For v=±q, r_v=e(v/N), t=N−a, the inner sum to t of W(b/N)r_v^b equals
  W(t/N) r_v^t r_v/(r_v−1) + O_W(N/q²).
Indeed telescope once; the remaining first difference has sup and total variation O_W(1/N), and the two geometric denominators cost O((N/q)²). In the outer sum the window becomes W²; nonmatching modes u≠v give O_W(N/|u−v|) by one more summation by parts. Their total is O_W(N L² Σ_{u≠v} sqrt(|u|/|v|)/|u−v|)=O_W(N L²/min Q), by geometric spacing. The inner remainders cost O_W(N L² sqrt(R)/(min Q)^(3/2))=o(N L²). Matching ±q contribute
  (Σ_a W(a/N)²) Σ_q (A_q²/4) cot(πq/N).
This is positive and asymptotic to (∫W²)/(4π) times N L² |Q|, of order N L³. A global fixed sequence follows by placing these windows at N_{j+1}=N_j^4 and subtracting the negligible entire mass at one interior point. All previous windows interact fully with the present support, so all complete-window cross terms vanish at each N_j.

## Why the four quarter phases do not cancel

S_k=Σ_a f(a)e(ka/(4N)). At k=4q+r, |r|≤q/2, for every fixed J>1,
  S_k=(A_q/2) exp(−iπ/4)e(r/8) C_N(r)+O_{W,J}(N A_q q^(−J)),
  C_N(r)=Σ_a W(a/N)e(r(a/N−1/2)/4) real.
This uses the rapid Fourier decay of the window and geometric spacing. Thus Im(e(−k/4) S_k²) has main term −A_q² C_N(r)²/4 for **all four residues** of r. In each residue mod 4, summing over any full 4N period gives Σ C_N(r)²=NΣ W² by discrete Parseval. Choosing centered representatives, the tail outside the packet is O_{W,J}(N² q^(1−2J)). All four classes contribute comparably, with the same sign.

## Why merely keeping prime support does not suffice

Assume RH's classical ψ(x)−x ≪ sqrt(x)log²(2x). Let h=Λ f. Partial summation gives sup_{t≤N}|Σ_{a≤t}(h−f)| ≪ sqrt(N)L² BR. Also Σ(|f|+|h|) ≪ NB by Chebyshev. Hence
  |T(h)−T(f)| ≤ sup|Σ(h−f)| Σ(|f|+|h|) ≪ N^(3/2)L² B²R ≪ N^(3/4)L⁴.
The perturbation h obeys the same O(sqrt(length)L) short-sum control: at length ≤sqrt N use the sup bound B L, otherwise the partial summation bound O(N^(3/16)L³) plus f's short sums. The three centered weights g=Λ−1, g+h, g−h all retain the same uncentered nonnegative support up to an o(1) relative perturbation, while T(g+h)+T(g−h)−2T(g)=2T(h) has order N L³. This **does not** preserve the exact Euler product or explicit formula for the perturbed weights.

## Actual Λ: stationary phase check, not a uniform saving

For X_q(N)=Σ(Λ(a)−1)W(a/N)e(qa/N), in the indicated range the smooth explicit formula under RH followed by stationary phase gives
  X_q(N)=−sqrt(N/q) exp(iπ/4) Z_q(N) + O_W(sqrt(N/q) log(2q)),
  Z_q(N)=Σ_{γ>0} W(γ/(2πq)) exp(iγ(1−log(γN/(2πq)))).
The saddle of 2πqx−γlog x lies at x=γ/(2πq); the amplitude x^(−1/2) times stationary width equals q^(−1/2). Nonstationary ordinates are suppressed by repeated integration by parts, while the O(q^(−3/2)) per-zero error over O(q log q) ordinates yields the stated remainder after rescaling. The pole cancels the smooth constant by Poisson summation. The signed quadrature now encounters Re(Z_q²), and a uniform bound for this phase was not obtained. For a smooth positive majorant on N∈[X,2X], Fourier decay in log N and O(log(2q)) zeros in each unit interval give ∫ |Z_q(N)|² dN/N ≪ q log²(2q). This suppresses a fixed peak of size q log q to relative measure O(1/q), but its natural log-N width is already 1/q. There is no uniform consequence. In particular linearizing the phase at γ≈q gives frequencies x≈N, where the usual √x log²(xT) error of Landau–Gonek at T≈q swamps q log q in this range.

The Lean file Blue4End.lean formalizes only the exact signed kernel, Abel reduction and the conditional implication oddFinish. The indispensable additional assumption is a genuine signed spectral bound for Λ−1; no such conclusion is asserted in this note.

## Local signed second and fourth moments across the lacunary packets

Write u=log N, G_q(u)=Z_q(exp u)²/(q log q)² for q≥4. Frequencies are one-sided, up to a global convention in [πq,3πq]. The Fourier coefficient absolute sum is O_W(1), and ∫_I |G_q| ≪_W 1/q on every interval I of length at most 1 by the unit-interval zero count. Split the powers of 4 into two chains of ratio 16. In a signed second or fourth moment (allowing conjugates), if the maximal scale m occurs once then the combined frequency has modulus at least πm−9πm/16. Thus averaging against any smooth bump of width δ and integral one gives O_A((δm)^(−A)). If m occurs at least twice, the absolute bound with one factor in L¹ gives O(1/(δm)). Summing over m≥Q=1/δ and counting only polynomially many tuples in log(m/Q) gives local second and fourth moments O_W(1) for the high tail. For general p≥1 the triangle inequality gives normalized local L^p norm O_W(p), since Σ_{q≥Q}(Q/q)^(1/p)≪p. At q<Q the total variation on the same interval is O(δ Σ_{q<Q}q)=O(1).

This is bounded mean oscillation, not a uniform bound for the value: the entire low part is nearly constant at the finest width δ≈1/q_max and can retain an accumulated bias. Even exponentially small exceptional measure leaves room for order log(q_max) at a single such interval. No independent-zeros or independent-phases premise is available. These arguments are for lacunary packets, not an estimate for every peak in a dense dyadic block.
