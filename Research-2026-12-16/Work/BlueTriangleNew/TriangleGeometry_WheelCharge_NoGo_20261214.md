# Wheel charge certificate and a genuine-prime support obstruction

Paper proofs; not Lean checked. Centered triangle B_N(u,v) sums u(a)v(b) over positive a,b with a+b<=N. Main case remains open.

For squarefree q>1 set C=q/phi(q), b_q(n)=C*1_(gcd(n,q)=1)-1, g_q(n)=1_(gcd(n,q)=1)*(Lambda(n)-C), and e_q(n)=1_(gcd(n,q)>1)*Lambda(n). Then f=Lambda-1=g_q+b_q+e_q. The latter error is exactly supported on prime powers of primes dividing q. Write H_q(x)=sum_(n<=x)b_q(n) for integer x>=0. Inclusion-exclusion yields H_q(x)=-C*sum_(d|q) mu(d)*{x/d}, and H_q is q-periodic.

**Exact wheel charge.** For uniformly chosen x mod q, E H_q=1/2 and Var H_q=(2^omega(q)*C-1)/12. Indeed mean({x/d})=(d-1)/(2d). With g=gcd(d,e), conditional on x mod g=r the residue variables x mod d and x mod e are independent (CRT). Their conditional means after subtracting the unconditional means are (r-(g-1)/2)/d and the same with denominator e. Their covariance is therefore (g^2-1)/(12de). The weighted gcd term factors prime by prime, with p-local terms 1,-1/p,-1/p,1, yielding product(2-2/p). The remaining term factors as (sum_(d|q)mu(d)/d)^2=C^(-2). Multiplying by C^2/12 gives the formula.

**Application.** For q<=N, complete periods plus one padded partial period give sum_(x<=N) |H_q(x)|^2 << N*2^omega(q)*C. Chebyshev and Lambda(n)<=log N give sum_(n<=N) Lambda(n)^2 << N log N. Full-period counting plus padding gives sum_(n<=N) (C*1_(gcd=1))^2 <= 2NC. Consequently
|B_N(g_q,b_q)| << N sqrt((log N+C)*2^omega(q)*C);
|B_N(b_q,b_q)| << N sqrt(C*2^omega(q)*C).
Under ordinary RH, |B_N(f,e_q)| << sqrt(N)*log^3(2N)*omega(q), using the RH prefix bound for f against the sparse true nonunit prime powers; |B_N(e_q,e_q)| <= (omega(q)*log N)^2. Exact replacement:
B_N(f,f)-B_N(g_q,g_q)=2B_N(f,e_q)-B_N(e_q,e_q)+2B_N(g_q,b_q)+B_N(b_q,b_q).
Thus many wheel choices have explicit error O(N log^2 N), independent of signed dipole decomposition, but the coprime-support residual self-product remains. This is an exact certificate for external wheel charge, not a comparison that bounds the entire principal component.

**No-go for support plus finitely many modular prefixes.** Fix any finite list of moduli, with lcm Q. By the Green-Tao prime progressions theorem, select a prime progression long enough to take 2M terms at spacing Q in its index; write the resulting actual primes p_j=p_0+jd, 0<=j<2M, Q|d. Put u(p_j)=(-1)^j A and zero elsewhere. Every tested residue prefix has absolute value <=A and each full residual mass is exactly zero. For N=2p_0+(2M-1)d, each of the M eligible boundary block pairs contributes -A^2 (the include/exclude condition on within-pair indices is i+j<=1), and all whole blocks vanish. Hence B_N(u,u)=-MA^2=-(1/2)||u||_2^2. A fixed family of congruence-prefix tests cannot by itself rule out full-energy synchronization even on true primes. This does not give a counterexample to the Goldbach bound: u is not Lambda-1, and the progression may be too sparse in ambient N. It identifies what the next certificate must exploit: genuine local Lambda amplitudes and densities, or a variable-modulus mechanism adapted to the true support. Merely extending the finite list of moduli has this obstruction.

