# The actual common-endpoint average: exact polylogarithmic numerator reduction
Paper argument. This is for the completed top square of FullSquareMellin §A
or for any *completed* denominator set. It is not a statement that the
localEdge and distant masks can simply be dropped on a restricted t-arc.

Let M=N,N−h,N−2h, 1≤h≤H dyadic, X≥2H+1 comparable to H (in particular X=4H), λ=1+log N,
H asymptotic in order to N/λ², l=2⌈log₂ N⌉, J=⌊X/l⌋, a=l(J−1),
Y=X+S, S the sum of l independent uniforms on {0,...,J−1}.
Then a≤X, M>2(X+a)+2 for large N. Let e(t)=exp(2πit) and put
  w(i)=Pr[S<i],     d=M−X−a,     u(i)=w(i−X)−w(i−X−d).
This window is supported in [X+1,M], since it equals the expected indicator
of X+S<i≤X+S+d. It equals Pr[Y<i] on i≤M−X since d≥M−2X.
Therefore at every integer i,
  Pr[Y<i and Y<M−i] = u(i) u(M−i).
For i≤X or M−i≤X both sides vanish; otherwise at least one of the two
inequalities holds surely because M>2(X+a). This is not an independence
assumption. The transform is
  W(t)=e(Xt)∑_{j=1}^d e(jt) (J⁻¹∑_{j=0}^{J−1}e(jt))^l.
Write D_h(t)=∑_{0≤j<2h} ε_j e(jt), ε_j=1 then −1 on the two halves.
For I=(N/2,U] define
  Z(t)=∑_{q∈I} b_q ∑_{−q/2<k≤q/2,(k,q)=1} D_h(k/q) W(t−k/q),
  b_q=μ(q)log(N/q)/q.
The averaged h,M reflected sum is exactly ∫_{−1/2}^{1/2} e(−Mt) Z(t)^2 dt.
This uses c_q(n)=∑* e(−kn/q), so the sign in D_h is positive.
All physical inputs n=i−j are positive on the support. Unlike a sharp
F(t) with boundary correction, this is a different exact realization of
the *whole coefficient*. Its subarc integrals are not those of the original
sharp realization; outside-band bounds cannot be exchanged silently.

For any fixed C>0, consider |t|≤C/H. In either factor retain just
  |k|≤A=⌈N(C/H+32/J)⌉=O_C(λ³).
Every omitted term satisfies dist(t−k/q,ℤ)≥32/J for large N (including
the wraparound at ±1/2), so |W|≤N·64^{-l}≤N^{-11}. Since
∑_{q∈I}|b_q|φ(q)≤N log 2 and |D_h|≤2h, the discarded amplitude is
O(h N^{-10}). Even the trivial full amplitude O(hN²) suffices for
negligible error on all subarcs, after weights 1/h and all O(log N) levels.
The retained amplitude is the exact finite signed sum up to this error:
  ∑_{0<|k|≤A} ∫_{N/2}^U f_k(x,t) dM_k(x),
  f_k(x,t)=log(N/x) D_h(k/x) W(t−k/x)/x,
  M_k(x)=∑_{n≤x,(n,k)=1} μ(n)
        =∑_{b≤x, p|b⇒p|k} Mertens(x/b).
The first integral is open on the left and closed on the right.
The last equality follows from Dirichlet convolution. Even after this
substitution, the Mertens increments on different numerators are not independent.

Optional centered transform with the same average. For b=X,0 define
  d_b=M−2b−a−1, u_b(i)=w(i−b)−w(i−b−d_b).
Because S and a−S have the same law, u_b is symmetric around M/2.
In fact u_X(i)=Pr[Y<i and Y<M−i] and u_0 is one throughout its support;
u_X(i)u_0(M−i) gives exactly the same common clip. Use two factors Z_X,Z_0
with W_b=e(bt)∑_{j=1}^{d_b}e(jt)(J⁻¹∑_{j=0}^{J−1}e(jt))^l.
Then W_b(t)=e(Mt/2) times a real even function, hence e(−Mt) cancels the
external t phase in their product; the k/q phases persist. This variant
requires the periodic extension of c_q at nonpositive arguments for the
u_0 factor, valid for the complete identity because u_X(M−i) vanishes
there. In particular c_q(0)=φ(q) cannot be discarded on a subarc.
The same numerator truncation applies to both transforms.

Why grouping by denominator and summing absolute values fails even after
the cut: in the first realization take h=H, M=N and q prime near 0.65N,
r=2v with v prime near 0.35N (U≥0.8N). The q row is log(N/q) times its
pulse at q plus a smooth background −log(N/q)/q annihilated by Haar.
The r row has opposite pulses at v and 2v with weights ±log(N/(2v))/2
and a bounded period-two background divided by r, annihilated since H
is even. For s=N−q−v close to H the first pulse pair on a fixed positive
smooth tH-bump near 1/2 has normalized integral bounded away from zero:
H^{-1}D_H(x/H)→∫₀¹e(xy)dy−∫₁²e(xy)dy, nonzero at x=1/2, and the phase
e(−sx/H) varies little on that bump. The other pair q+2v is O(H/N) after
one integration by parts in x. The prime number theorem with classical
zero-free-region remainder gives ≫NH/log²N ordered pairs in these fixed
relative boxes with |s−H|≤0.01H. This is an obstruction only to pairwise
absolute values on that arc. No lower bound on the signed target results.

