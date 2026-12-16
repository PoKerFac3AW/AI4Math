# Prime-support polarization barrier for the centered triangle

Paper-level proof; no Lean check. This is not a counterexample for exact von Mangoldt weights.

Let w(p)=log p at primes and w(n)=0 otherwise. Write T_N(u,v)=sum_{a,b>=1;a+b<=N} u(a)v(b) and F_N(v)=T_N(v-1,v-1). Assume an absolute progression discrepancy bound |sum_{p<=x,p=c mod q} log p - x/phi(q)| <= A sqrt(x) log^2(xq) for reduced c and the moduli used below; this is the only analytic hypothesis.

There is one infinite weight w* with the same exact prime support, w*(p)=log p+O(log^-3 p), such that w* retains all progression discrepancy bounds of this form with enlarged constants (uniform additive perturbation O(sqrt(x) log^2 x) for every residue c and modulus q). For each fixed q its differences from original progression prefix sums are constant between all sufficiently late perturbed blocks. Nevertheless |F_{2X_j}(w*)| >> X_j log^4 X_j infinitely often.

## Construction

Take X_j=2^(2^(j+j0)), Q_j=2^ceil(4 log_2(log X_j)) lcm(1,...,j), and H_j=ceil(C phi(Q_j) sqrt(X_j) log^2 X_j). Q_j divides Q_{j+1}, every fixed q eventually divides Q_j, Q_j=X_j^{o(1)}, and phi(Q_j)>= (log X_j)^4/2. Increase j0 so H_j=o(X_j), in particular H_j<X_j/10, and no stage j+1 support lies at or below 2X_j. Use I_j=(X_j-H_j,X_j], J_j=(X_j+2H_j,X_j+3H_j]. Every prime in these intervals exceeds Q_j. The bound at both endpoints per reduced class modulo Q_j implies both masses M^I_c and M^J_c lie between 0.8 H_j/phi(Q_j) and 1.2 H_j/phi(Q_j) for C sufficiently large in terms of A.

Putting eps_j=1/(4 phi(Q_j)), define b_j(p)=eps_j w(p) on I_j and b_j(p)=-eps_j(M^I_c/M^J_c)w(p) on J_j in reduced class c; it is zero elsewhere. The ratio is at most 3/2. Complete each stage and every residue class modulo Q_j (and hence each class modulo every divisor) has zero net change. Its positive mass m_j is comparable to sqrt(X_j) log^2 X_j, and total absolute mass is 2m_j. Pointwise |b_j(p)| <= 3w(p)/8 and |b_j(p)| << log^-3 p. For any fixed q dividing Q_j, the mass in one residue of the active stage is O(m_j/phi(q)) (a reduced class has phi(Q_j)/phi(q) reduced lifts, and nonreduced classes have no support).

## Polarization and simultaneous infinite choice

At N_j=2X_j every I_j x I_j pair enters the triangle, whereas a pair involving J_j from (I_j union J_j)^2 is strictly outside. Thus T_{N_j}(b_j,b_j)=m_j^2. Given all previous choices let v_j=w+sum_{k<j}s_k b_k. The exact identity
F_{N_j}(v_j+b_j)+F_{N_j}(v_j-b_j)-2F_{N_j}(v_j)=2m_j^2
implies some s_j in {-1,0,1} gives |F_{N_j}(v_j+s_j b_j)|>=m_j^2/2 by the triangle inequality. Future supports are above N_j, so this continues to hold for the single fixed w*=w+sum_j s_j b_j. In particular no assumption is needed about earlier blocks' interaction with one another or the current block.

At any x let j be the latest stage with I_j starting before x, or use zero change if there is none. The sum of total absolute masses through j is O(sqrt(X_j) log^2 X_j)=O(sqrt(x) log^2 x) by lacunarity and x>=0.9X_j. This argument is uniform in c,q, and changes of any sufficiently late completed stage vanish in a fixed class q,c by nested divisibility. Only the finite set of earlier stages can leave a constant offset; it need not be zero. The analogous statement holds with prime powers restored unchanged to both w and w*, by applying polarization to the baseline Lambda instead.

## Interpretation

There is no implication to a uniform O(N log^2 N) bound for a general nonnegative prime-supported weight from asymptotically indistinguishable pointwise weights, absolute GRH-size progression prefix estimates (including their interval consequences obtained by subtraction), and eventual preservation of fixed-modulus block masses. This does not exclude tools that use exact prime weights, stronger short interval bounds or other quantitative data, true weighted pair compatibility, or analytic identities such as the full explicit formula. No novelty claim about all literature is made.

