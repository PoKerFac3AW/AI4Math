# Second inversion: the reflection sign does not reverse
Companion to OneSideWeil.md, paper only. Same assumptions and notation.
For x∈(0,N) set r=N−x, s=uN/r and
  a_x(u)=ψ(s/(2πV)) k_V(ux/r) k_V(u)/(s√r).
It is zero unless x,r≫N/λ² and u∈[V/λ²,4πV]. Let β be a fixed real
smooth function supported on (−1,1), equal to one near 0.
Define the exact physical kernel
  J(x,m) = β(log(m/r)) √(r/m)/(2πN)
    ·∫₀^∞ ψ(w) k_V(2πVwx/N) k_V(2πVwr/N)
         sin(2πVw(r/N) log(m/r)) dw/w
for 0<x<N, m>0, and zero otherwise. Then
  C_V=∫∫ J(x,m) dμ(m) dμ(x) + O(λ^C/V²).                   (1)
This is another form of the remaining target, not a saving for it.

To prove it, for each x insert the compact test
  F_x(m)=m^{-1/2} β(log(m/r)) ∫ a_x(u) exp(iu log(m/r)) du
in the smoothed explicit formula of OneSideWeil (4). In the zero term,
after replacing γ by −γ the Mellin integral equals
  r^{-iγ} ∫ β(z) exp(−iγz) ∫ a_x(u) exp(iuz) du dz.
Replacing β by 1 here gives 2πr^{-iγ}a_x(γ), zero for nonpositive γ.
Taking imaginary parts gives +2π∑ a_x(γ) sin(γ log r) on the right
of the formula, due to its minus sign. On the prime side put
u=2πVwr/N; the imaginary part divided by 2π is exactly J.

For clarity, the cutoff error is also controlled after integration in x.
Writing u=Vb, a_x(Vb) is 1/(V√N) times a smooth function of b,x/N
with every fixed mixed derivative ≪λ^C on its support. Outside the
region where β=1, arbitrary integrations by parts in b show that
(1−β(z))∫ a_x(u)exp(iuz)du and its first three z derivatives,
including one optional derivative in x/N, are
O(λ^C N^{-1/2} V^{-4}(1+|z|)^{-4}). Thus after three integrations by
parts in z, summing over γ costs a bounded factor even when a derivative
hits r^{-iγ}; the latter costs at most O(λ²|γ|) in x/N. The resulting
total error and its derivative in x/N are O(λ^C N^{-1/2} V^{-4}).
The remaining integration against dμ(x) costs only O(√N log²N) by RH
and partial summation (or use the same Mellin Sobolev estimate as in
OneSideWeil). The trivial zero terms from m≈r≫N/λ² are
O(λ^C N^{-5/2}) before x integration, using ∫|a_x|≪λ^C/√N and
the geometric sum over m^{-2j−1}. Absolute integration in x gives
O(λ^C N^{-3/2}), which by itself need not be O(V^{-2}).
For these terms use instead the same signed partial summation:
change m=r exp(z) first. Differentiating in x/N then costs a factor
O(λ^C(1+j)) on the j-th term without introducing V, since z is fixed.
Thus their total after x integration is O(λ^C N^{-2}), as needed.

Now δ=x+m−N=m−r. In J(x,m) the sign of log(m/r) is the sign of δ,
and in J(m,x) it is again the sign of δ, provided 0<x,m<N. More
precisely, where x,r lie in [N/3,2N/3] and |δ|≤cN/V for fixed c,
both cutoff factors k_V and β equal one for large N. Uniformly there,
  J(x,m) = (2πN)^{-1} ∫ ψ(w) sin(2πVwδ/N) dw/w + O_c(1/(NV)).
This follows by expanding r log(1+δ/r)=δ+O(δ²/N) and √(r/m)=1+O(1/V).
The same leading term holds for J(m,x); the two orientations **add**.
For a nonnegative nonzero ψ and small fixed positive Vδ/N the leading
term is strictly positive. Only the replacement δ→−δ reverses it, which
compares two different reflected prime sums above and below N, not a
mere relabeling of x,m. The local expansion is not used as a uniform
summed error estimate in (1).

