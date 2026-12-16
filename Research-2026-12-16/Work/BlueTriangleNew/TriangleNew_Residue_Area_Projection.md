# Exact residue projections of hard reflection area

Paper-level auxiliary structure, compatible with ordinary RH but mainly elementary. No bound for the residual true area is proved. A distinctly stronger optional statement requires Dirichlet GRH and is not available for the frozen ordinary-RH theorem.

For arbitrary interval J and columns u,v, let D(u,v)=sum_{x<y in J}(u_x v_y-u_y v_x). For the true columns use u_x=f(x), v_x=f(N-x), both restricted to J separately. Extend f evenly on negative labels if needed. On a discriminant fiber d, retaining t and N+d-t in J with 2t<N+d, the summand is exactly r_d(t)-r_d(t-N), r_d(z)=f(z)f(z-d). In particular if f is q-periodic and even, all full q periods cancel separately inside each d-fiber; the aggregate periodic phase consists of hard endpoint pieces across the fibers.

## A sharp closed-period drift
For squarefree q put p_q(x)=(q/phi(q))1_{gcd(x,q)=1}-1, with mean zero and primitive interval discrepancy Delta_q <= (q/phi(q))2^omega(q) by inclusion–exclusion. Set p_q^ref(x)=p_q(N-x). Over a full q-period no matter its initial phase,
D(p_q,p_q^ref)/q = sum_{e|q} c_q(e) h_e(N),
where h_e(N)=0 if e|N and otherwise 1-2{N/e}, and
c_q(e)=[e/phi(e)^2] prod_{p|q,p not dividing e} [1-1/(p-1)^2].
These coefficients are nonnegative of total mass q/phi(q), since each prime factor contributes [1-1/(p-1)^2]+p/(p-1)^2=p/(p-1). Equivalently normalize and independently include each p in e with probability 1/(p-1) (2 forced if available). Thus per-site periodic drift is at most q/phi(q), not the square of an absolute prefix cost.

Proof: the oriented row functional is -2 times the prefix of the second column before x, minus its x term, up to a constant. On nonzero Fourier mode k its multiplier equals -2/(exp(2pi i k/q)-1)-1=i cot(pi k/q); reflection contributes exp(-2pi i kN/q) because p_q is even. The Fourier coefficient of p_q at conductor d=q/gcd(k,q)>1 is mu(d)/phi(d), by the squarefree Ramanujan sum. Pair opposite Fourier signs, and on each conductor sum cot(pi k/d)sin(2pi kN/d) over units. The unrestricted complete sum (nonzero k mod d) equals d h_d(N), by the elementary finite sine sum or roots-of-unity differentiation; subtract nonunits by Mobius inversion and interchange divisor sums to obtain c_q. Cyclic rotation leaves a full-period D unchanged since both column sums vanish; full periods have zero cross-block area, so a final incomplete block costs O(q Delta_q) by its L¹ size O(q) and prefix discrepancy. No GRH needed.

## Exact empirical quotient for complete residue periods
Let |J|=H be divisible by q. Subtract column means from u,v to get u0,v0. Let P_q u0,u1=u0-P_q u0 be the empirical residue means and residual, and similarly for v. The projected columns have zero period means, while u1,v1 sum to zero in EACH residue on J. An oriented row functional against a mean-zero periodic column is itself periodic plus a constant. Thus the two mixed terms vanish exactly, and
D(u,v)=D(P_q u0,P_q v0)+D(u1,v1)+H^(-1)[(sum u) D(1,v)-(sum v)D(1,u)].
The mean correction is a known rank-two term in first moments. On q|q'|H the projections nest and all distinct-level centered increments are pairwise area-orthogonal by the same residue test. This is not an exact closed invariant-subspace compression: it retains the signed remainder. It is applicable to true finite numerical residues without any assumptions comparing them to a model.

## Auxiliary mixed periodic/error bounds
If a=Lambda-1 and b=a-p_q, then D(b,p_q^ref), D(p_q,b^ref) are O(N Delta_q) on hard intervals within [1,N] for q<=N. This follows from the periodic prefix-suffix coefficient and Chebyshev's L¹ bound on b. Thus for Delta_q<=log²N they are already target-sized without Dirichlet GRH; this neither approximates nor bounds the b,b^ref term.

Optional stronger technical aside, NOT allowed for the frozen RH-only result: under Dirichlet GRH for all characters mod q, the vector of b residue sums on coprime classes has ell² norm O(sqrt(N)log²(Nq)) by character Parseval and uniform twisted explicit formula. Nonunit total mass is O(omega(q)log N). Using the zero-mean periodic primitive, its period RMS is at most O(sqrt(tau(q))*q/phi(q)) by the sum of reciprocal squared sines over conductor classes. Thus the two mixed terms together cost
O(sqrt(Nq tau(q)) (q/phi(q)) log²(Nq) + Delta_q[sqrt(N)log²N+Delta_q+omega(q)log N]).
This extends the target-sized mixed bound to larger q under the extra hypothesis, but says nothing new about the residual signed area.

