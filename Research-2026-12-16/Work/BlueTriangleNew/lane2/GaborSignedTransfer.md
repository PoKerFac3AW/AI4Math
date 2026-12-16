# What zeta23's Gabor identity transfers, and why the actual phases matter

Paper, under RH. No new Lean build. Take the original hard J, p_g, H, ψ
of SignedPhaseTable: g∈[V/λ²,4πV] with multiplicity, V an integer dyadic
height, p_g=exp(ig[1+log(2π)−log(Ng/V)]), and
  H(s)=ψ(s/(2πV)) s^{−3/2} exp(is[log(s/V)−1−log(2π)])  for s>0,
zero otherwise. For complex |b_g|≤1 put B(b)=∑_{g,u∈J} b_g b_u H(g+u).
The triangle uses exactly b=p. The following transfer is for the whole
shell, not a selection of gaps.

## 1. Exact Gabor transfer up to a rapidly decreasing tail

Choose an even real smooth φ, identically 1 on [−1,1] and supported
inside (−2,2). Put τ_k=πk/2 and
  A_k(b)=∑_{g∈J} b_g ∫ φ(ξ)exp(i(g−τ_k)ξ) dξ,
  P(ξ)=∑_{g∈J} b_g exp(igξ).
The Lean identity Zeta23.Poisson.hasSum_paperFT_mul_paperFT
(anthropics/formal-math, zeta23/Zeta23/Poisson.lean:263, commit
6bb031d7ecd6f25331359cd20e5d4333f389da9b) applies at L=4, T=0;
all decay requirements follow by integration by parts. Multiply it
by b_g conj(b_u) and sum to get
  ∑_{k∈ℤ}|A_k(b)|² = 4∫ φ(ξ)² |P(ξ)|² dξ.                                (1)
For any fixed D we also have the signed formula
  B(b)= (1/16)∑_{|τ_k|,|τ_j|≤16V} A_k(b) A_j(b) H(τ_k+τ_j)
          + O_D(V^{−D}).                                                 (2)
Indeed the period-4 extension of φP has Fourier coefficients A_k/4.
On [−1,1] its square equals P². Against Ĥ(ξ)/(2π) (negative Fourier
sign), replacing P² on the whole line by this periodic square costs
O_D(V^{−D}), since |Ĥ(ξ)|≪_r V^{−1/2−r}(1+|ξ|)^{−r} for |ξ|>1 by
nonstationary phase, and both functions are O((V log V)²).
Invert H term by term. The coefficient tail outside |τ_k|≤16V has
arbitrarily small inverse-power ℓ¹ norm by smooth decay and g≤4πV;
the full ℓ¹ norm is O(V log V). This proves (2).

In particular |B(b)|≪V^{-1}∑|A_k(b)|²+O(1) by (1) and sup|Ĥ|≪1/V.
For b=p one must either save a logarithm in this projection energy on
aggregate, or use the actual signed products in (2). The Gram entries
in Zeta23/Hypotheses/GzGp.lean are sums over a SINGLE zero index with
two test factors, not the signed products of two independently summed
coefficients in (2). PairCeiling/Signed.lean:ceiling_signed assumes a
valid discrete certificate, discrepancy and edge signs for a law on
[0,1]; it does not supply these hypotheses for p.

## 2. Sharp obstruction to dropping the input phases, even on the actual zeros

Take a real smooth nonnegative w≤1, supported close to π in (0,4π),
symmetric around π and not identically zero. For the comparison vector
b_g=w(g/V) on precisely the same true zero list,
  √(2π) Re[e^{3πi/4} B(b)]
    = −(w*w)(2π) (log V)²/(4π²) + O(log V).                              (3)
Here ψ(1)=1 by the dyadic partition and its open support. Thus even the
real rotated output is of the large order, with the SAME sign at every
dyadic V. This is not the actual carrier p or a counterexample to the
triangle estimate.

To prove (3), let Z count all signed ordinates and let ρ be even real
Schwartz with Fourier transform equal to 1 on a neighborhood of
{log t : t∈supp ψ} and its negative, supported inside (−log 2,log 2),
also equal to 1 near zero. In the pairing of
  f(g,u)=w(g/V)w(u/V)H(g+u)
against Z⊗Z we may replace Z by ρ*Z in both variables with error
O_D(V^{−D}). Indeed in either variable the phase derivative is
log((g+u)/(2πV)). Outside the region where ρ̂=1, repeated integration
by parts in the scaled variable gives arbitrary inverse powers of V
and of 1+|ξ|. Inverse transform bounds f−ρ*f in that variable uniformly
by O_D(V^{−D}); outside |g|≤20V Schwartz tails of ρ give the same
estimate with arbitrary spatial decay. Sum by unit zero counts. The
same proof for the second variable applies with the first already
integrated against ρ*Z, whose absolute integral on the support is
O(V log V).

The explicit formula of WholeSignedSelberg §1 now has no prime terms
because log n≥log 2 for n≥2. Its pole terms decay rapidly on g≈V;
the gamma term by Stirling and convolution with ρ is
  (ρ*Z)(g)=(log V+log(g/(2πV)))/(2π)+O(1/V).
The last error in B costs O((log V)/√V) even absolutely. For the smooth
terms set g=Vx,u=V(t−x), integrate in x, and use stationary phase in t.
The leading term is
  (log V)²/(4π²) · √V ∫ ψ(t/(2π)) t^{−3/2}(w*w)(t)
                  exp(iVt[log(t/(2π))−1]) dt.
The terms with one or two smooth log(x/(2π)) or log((t−x)/(2π))
factors are O(log V) by the same second derivative estimate.
At t=2π the curvature is 1/(2π), the phase factor is exp(−2πiV)=1,
and the integral including √V contributes
exp(iπ/4)(w*w)(2π)/√(2π)+O(1/V). This gives (3).

The spectral block and Gram matrix are unchanged in (3); even the
comparison vector can be taken unimodular on average in the following
precise sense. Choose independent signs with means w(g/V) on the
distinct copies. The expected signed quadratic output equals (3)
up to O((log V)/√V) from its diagonal. Thus some ±1 choice also
attains the negative large order. This comparison uses no statistical
assumption about actual zeros. A phase-independent bound for arbitrary
unit inputs cannot supply the missing logarithm; a successful argument
must retain extra information on the specific p or its signed coupling.
