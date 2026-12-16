# Reflected rational prime edges: the finite jet law and a nonzero two-branch main term

Paper theorem, not Lean. This concerns **complete denominator packets** in Triangle-Completed-Strip.md, not the coprime projection. The prime self term in lane3/TopPowerMultiplicity.md §6 is zero. The sum of the two simplest whole prime branches already behaves very differently. No statement that the original centered triangle violates its bound is made.

## 1. Result and normalization

Let L=log N, Q₀=floor(N/2), U=N−D with 0≤D≤N^(3/4), H the largest retained dyadic h, H≍N/L² as in TriangleHaarScale.admissible (cutoffH=4H). For a fixed finite list of squarefree integers m≥1 with fixed real weights λ_m, take the actual sequence

  P(n)=∑_m λ_m ∑_{Q₀<mp≤U, p prime} μ(mp) log(N/(mp)) c_{mp}(n)/(mp).

Use A_h(i)=∑_{0≤d<2h} χ_h(d) P(i−d), χ_h=+1 below h and −1 otherwise. Define R(P) by summing the reflected products A_h(i) A_h(M−i) on Y<i<M−Y, M=N,N−h,N−2h, with respective weights (11,8,2)/(12h), then over h=1,2,4,…,H. Endpoints satisfy 2h≤Y=o(N) uniformly and can be averaged as in the strip. Under RH, if λ₁=α, λ₂=β and all other weights vanish, then with

  c = log 3 − (10/3) log 2 < 0

we obtain

  R(P) = [2c β(α−β/4)+o(1)] H³/(N L²).                                   (1)

In particular the unweighted union q=p or q=2p, α=β=1, has a **negative signed main term** of order N²/log⁸N even after the two branches are added together, the three shifts are combined, and every scale is merged. The combined coefficient is 3c/2: the ordered cross term alone has coefficient c, the opposite order contributes the same, while the q=2p self term contributes −c/2. The prime self term is zero. Even the tuned nonzero choice β=4α, for which (1) vanishes to leading order, satisfies

  R(P) = [−2c αβ log 2+o(1)] H³/(N L³).                                  (2)

These are true signed subproblem asymptotics, not lower bounds obtained by taking the modulus at each physical pair. They show why a method treating these branches as independently negligible fails. Crosses against other m and the other denominator regions may cancel them.

## 2. Finite-family formula

For large N the prime p is coprime to its fixed m, and μ(mp)=−μ(m). The term from c_p(n)=−1+p·1_{p|n} splits P into a bounded linear combination of fixed periodic c_m(n) and the prime rays n=bp. The periodic coefficients are bounded by a constant since p≍_m N and ∑_{p≍_m N}1/p=O_m(1). Their Haar windows are O_m(1) by periodicity; all ray values are bounded pointwise since there are finitely many b,m. Thus periodic terms, including every cross, cost O(N) per scale after normalization, or O(NL) in total. On the prime rays c_m(bp)=c_m(b), and the exact weight at b p is

   −λ_m μ(m)c_m(b)/m · log(N/(mp)),           1≤b<2m.

Every active ray has n≥c₀N for some c₀>0 depending only on the list. For a contributing pair with s=N−n−n′ in [0,6H−2], both n,n′ are also ≤(1−c₀)N. Thus every offset in the product survives endpoint clipping. Use the fully integrated kernel W_H(s) of Triangle-Completed-Strip.md. It is bounded and has bounded total variation uniformly in H, directly by its piecewise linear formula, including the two exceptional initial entries and jumps to zero. One can restore U=N here: the omitted primes per ray number O(D+1) and have weight O(D/N), so their total product cost against the full other side is O(D(D+1))=O(N^(3/2)), including both orders. Endpoint clipping remains inactive.

Define the step kernel W(t)=W_H(floor t) extended by zero, and form the finite density

  F_L(t)=∑_{m,b} [−λ_m μ(m)c_m(b)/(mb)] · 1_{b/(2m)<t≤b/m}
              · log(b/(mt)) / (1+log(t/b)/L),       0<t≤1,

zero elsewhere; the sum is over the above b. This is L times the continuous density of the true ray weights in the physical variable n. For w≥0 small set
  J_L(w)=∫ F_L(t) F_L(1−w−t) dt.

Using π(x)=li(x)+O(√x log x) under RH, replace the prime measures in the double sum successively by dp/log p. For fixed p on one side, each test in the other p′ variable has bounded total variation and sup norm: the log weight is smooth bounded monotone and W(N−bp−b′p′) is a translated and rescaled bounded-variation step function. The endpoint conventions at jumps are harmless by one-sided partial summation (or the bound against intervals with either endpoint included). The other side has total mass O(N), also after replacement. Thus the total error is O(N^(3/2)L), not a per-summand or per-frequency loss. The cited RH prime counting estimate is Schoenfeld, Corollary 1, also stated in the introduction of https://doi.org/10.1007/s11139-022-00616-x . No prime-pair hypothesis is involved.

Change variables from physical coordinates x,x′ to t=x/N, s=N−x−x′. The Jacobian is N, and the replaced expression equals

  (N/L²) ∫ W(s) J_L(s/N) ds.

For any two rays with endpoints a,b and c,d in the t variable, the integration interval is [max(a,1−w−d), min(b,1−w−c)] if nonempty. On w>0 sufficiently small these endpoints are affine, including ties at zero, and the interval either contributes smoothly or is empty. The analytic extensions from the right have derivatives through order three uniformly bounded as L→∞. Thus the correct boundary jet is the **right-hand** one; neither a symmetrized derivative nor an arbitrary value at a rational jump is needed.

From the sign convolution one has ∑_s W_H(s)=∑_s s W_H(s)=0. Since ∑d χ_h(d)=−h² (sum of d times the sign), the second discrete moment of χ_h*χ_h is 2h⁴. Shifts do not change it, giving the aggregate second moment
  ∑_s s² W_H(s) = (7/2) ∑_{h≤H dyadic} h³ = 4H³−1/2.
The step interpolation preserves all three moments because integrating on [s,s+1) only adds lower-order moments. Taylor expansion now gives the finite-family law

  R(P) = (2H³−1/4) J_L''(0+) / (N L²)
          + O(H⁴/(N² L²) + N^(3/2)L).                                   (3)

The formula holds as well for an ordered product of two different finite families by replacing the two factors of J_L with the corresponding functions, with identical proof. The implied constants need not be uniform as the list of m grows.

## 3. Evaluation for m=1,2, including the tuned exception

In the prime branch the only ray is n=p>N/2 with weight −α log(N/p). For m=2, c₂(b)=(−1)^b. There are three rays n=b p:
* b=1: −(β/2)log(N/(2p)), i.e. a physical lower profile −(β/2) log(1/(2t)).
* b=2: +(β/2)log(N/(2p)), with density coefficient β/4 in t, since the spacing is two.
* b=3: support t>3/4, with no overlap against any ray beginning at t≥1/4.

Consequently only t∈(1/2,3/4) of the upper side can pair with the lower. The upper and lower profiles relevant there are respectively
  [−α/(1+log t/L) + (β/4)/(1+log(t/2)/L)] log(1/t),
  [−β/2 /(1+log t/L)] log(1/(2t)).
Two upper rays never meet, and the lower-lower convolution vanishes to third order at w=0+, because both factors vanish linearly at their common upper endpoint 1/2 and the interval has length w. For the cross put f(t)=log(1/t), g(t)=log(1/(2t)). On w>0 small its scalar integral is
  J(w)=∫_{1/2}^{3/4−w} f(t)g(1−w−t) dt.
Differentiating twice, then integrating by parts once, gives
  J''(0+)=f'(3/4)g(1/4)+f(1/2)g'(1/2)+∫_{1/2}^{3/4} f'(t)g'(1−t)dt
         =−(4/3)log 2−2 log 2+log 3=c.
Both boundary contributions matter, in particular the inward derivative at the touching endpoint 1/2. The denominators have 1+O(1/L) expansions with the same derivative control.

Hence J_L''(0+)=β(α−β/4)c+O(1/L), giving (1). For β=4α≠0 the upper bracket instead starts with α log(2)/L+O(1/L²), uniformly with derivatives. The lower bracket starts at −β/2. Counting the two orders gives J_L''(0+)=−αβ log(2)c/L+O(1/L²). Since H/N≍L^(−2), the remainder in (3) is smaller than this secondary scale; (2) follows.

## 4. Interpretation

The full signed reflection can therefore have an oversized drift on a **fixed finite family of true denominator rays**, even after its internal cross terms are kept and all shifts and scales integrated. Restoring or deleting the distant and local masks on these same rays, where the uniform bounds of Triangle-Completed-Strip.md apply, would change it only by the allowed O(N log²N), too little to affect these asymptotics. The calculation does not show a large signed value for the full unrestricted top box: a successful approach may need joint cancellation with many other multipliers m or with the complementary denominator polynomial. The derivative test in (3) is a diagnostic for fixed finite lists; it is not uniform in an increasing number of rational edges.
