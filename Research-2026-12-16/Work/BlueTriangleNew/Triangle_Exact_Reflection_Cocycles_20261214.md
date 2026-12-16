# Exact reflection–factor circuits for composite triangle edges (2026-12-14)

Paper-level only, no Lean check. Everything below is exact on integers; no smoothed cutoff, prime counting estimate or RH is used. There is no bound for the signed cumulative triangle in this note.

## The composable object and its exact phase identity

A directed edge p→q with positive integer labels (a,b,S) means a p+b q=S. Its rational affine transport is T(t)=(S-a t)/b; reversing an edge swaps a,b, keeps S, and is exactly the inverse. Along a closed circuit p_1,...,p_k,p_(k+1)=p_1 define A=prod a_i, B=prod b_i,
Delta=B-(-1)^k A,    c_i=(-1)^(k-i) prod_(j<i)b_j prod_(j>i)a_j.
Induction on the number of ordered compositions gives
T_k ... T_1(t) = [(-1)^k A t + sum_i c_i S_i]/B.
Consequently the closed circuit enforces sum_i c_i S_i=Delta p_1. In particular the product of edge phases e(t c_i S_i) is exactly e(t Delta p_1), with e(x)=exp(2*pi*i*x). A balanced circuit (Delta=0) must have a zero tilted center sum, and its affine composition is precisely the identity; such mixing of centers is impossible unless the tilted relation holds. Around a balanced circuit, prod a_i=prod b_i implies that each auxiliary prime valuation of edge slope exactly balances. This last claim is only for circuits already proved balanced, not a global cycle theorem.

This exact phase reduction does not make an unbalanced trace small: after expansion it still sums over starting primes whose affine images must also be prime. It identifies the remaining genuinely coupled primality condition.

## Short-cycle exclusion at one hard boundary

Take a common exact center S_i=N, and distinct genuine primes at neighboring vertices, all primes >Y and all labels <=M<Y. If p_i divided N, its incident equation would force p_i dividing b_i p_(i+1), impossible, so gcd(p_i,N)=1. There is at most one labeled edge per prime pair: the difference of two representations forces the difference of labels at one endpoint to be divisible by the other prime, while its magnitude is <M. Thus this is a simple graph.

The reflected circuit identity becomes Delta p_i=N C_i for each cyclic rotation, where C_i is an integer and Delta is independent of rotation. This implies **N|Delta and p_i|C_i**, not p_i|Delta. If 2M^k<N, then the cycle must be balanced. In particular, an odd cycle of such length is impossible (since then Delta=B+A>0).

There is a sharper location-sensitive condition. Put x_i=a_i p_i/N, so 1-x_i=b_i p_(i+1)/N and 0<x_i<1. Then exactly
Delta=(N^k/prod p_i) [prod(1-x_i)-(-1)^k prod x_i].
The bracket has magnitude at most 1 (the two products are probabilities of disjoint events for independent Bernoulli variables). If each x_i is in [alpha,1-alpha], its magnitude is at most 2(1-alpha)^k. Thus prod p_i>N^(k-1) forces balance; the balanced-location bracket gives a stronger sufficient threshold 2(1-alpha)^k N^(k-1). In particular the induced exact graph on p>N^(2/3) is triangle-free as long as the above label condition holds. These tests apply only to eligible short circuits. They do not imply that the entire graph is bipartite or flat.

For a four-edge circuit, one can check the (rotated) intercept numerator explicitly:
C_1=b_1 b_2 (b_3-a_4)+a_4 a_3 (b_1-a_2).
Therefore |C_1|<p_1 is an independent sufficient condition for balance, since p_1|C_1. It can be checked from actual cofactor gaps along the circuit rather than the worst length-only bound.

## Two-hop matching and its signed limitation

Two consecutive edges through a common large prime q yield
a p+b q=N=c r+d q  =>  a p-c r=(d-b)q.
If the endpoints p,r are distinct primes and all labels are smaller than both primes, then b and d cannot coincide. Given the endpoints and exterior labels a,c, q>sqrt(N) is uniquely determined if it exists: the nonzero difference has magnitude <N and so can have at most one prime factor >sqrt(N). If |a p-c r|<Y there is no such path with q>Y. In a physical interval shorter than Y, with its reflected interval on the other side, the exact large-prime edges therefore form a matching (on the two copies of vertices). This only handles a single cell, and has not been summed over the cells in a signed manner.

Triangle-free graphs satisfy ||Adj||_2<=sqrt(e) for e unoriented edges, since every vertex's neighbors are independent and each edge is then counted at most once in the row-sum of Adj^2. But the graph here already has degree <=M: for a fixed p each a gives at most one large q once Y>sqrt(N). The short-cycle spectral estimate is weaker than that degree bound when e>M^2. Abstract complete bipartite graphs saturate the degree bound and have no odd cycles, so absence of short odd cycles alone does not give cancellation of a signed quadratic form.

On an already proved bipartite and balanced subgraph, any divergence-free signed edge flow has zero pairing with each edge valuation difference; this follows by decomposition into closed circuits. On a bipartite log-bin block, a zero-marginal edge flow also obeys the generic quadrature identity
sum_e f_e log p_e log q_e = sum_e f_e (log p_e-L_+)(log q_e-L_-).
This is merely a generic algebraic cancellation once both marginals vanish, not a proof that the actual edge weights or the triangle kernel have those marginals. The hard-boundary graph data above have not established a nontrivial signed estimate for the original cumulative triangle.
