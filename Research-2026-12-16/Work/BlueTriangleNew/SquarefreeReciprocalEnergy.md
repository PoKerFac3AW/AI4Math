# Lossless reciprocal moments on the squarefree Mobius support

Fix k and G >= 2. For squarefree g_1,...,g_2k in [G,2G], the number
of solutions of sum_{i<=k} 1/g_i = sum_{i>k} 1/g_i is O_k(G^k).
For k=1 this is immediate. Tuples with an equal denominator across
the two sides cost O_k(G) times the bound for k-1, by choosing the
pair, choosing their common value, and deleting them. Below there
are no equal denominators across the sides.

Let epsilon_i be the sign of the i-th term. For each subset S of
indices define x_S as the product of the primes appearing in exactly
those g_i with i in S. The x_S are pairwise coprime, and g_i is the
product of its incident atoms. An atom of size |S|=1 must be 1:
multiply the equality by ell=lcm(g_1,...,g_2k) and reduce modulo a
prime in that atom. Therefore ell^2 divides product_i g_i, so
ell <= (2G)^k.

Choose a fixed delta>0 so small that (2k+binom(2k,2)delta)/3 < k-delta.
For ell <= G^(k-delta), each g_i divides ell and the fixed divisor
bound gives O(G^(k-delta+o(1))) tuples. Otherwise some x_{ij} with
S={i,j} is at least G^delta. Indeed if all such atoms were smaller,
then product_i g_i >= ell^3 / product_{|S|=2} x_S, whence
ell <= ((2G)^(2k) G^(binom(2k,2)delta))^(1/3), too small for large G.

Fix this pair of indices and all atoms except x=x_{ij}. Their product
R is at most (2G)^k/G^delta, and the number of assignments for all
other atoms is O(G^(k-delta+o(1))) by the generalized divisor bound
with a fixed number of slots. Put a=g_i/x, b=g_j/x; both divide R.
Reducing the cleared equation modulo x gives
    x | epsilon_i R/a + epsilon_j R/b.
The right side is nonzero: either both signs are equal, or a=b
would give a forbidden cross equality. Its size is O(G^k), so it
has only G^o(1) positive divisors. This finishes the induction,
including repeated denominators on the same side.

Application: in BalancedTransition, replace the rough diagonal
count in the expansion of ||Hhat_G||_{2k}^{2k} by this lemma, since
mu(g) vanishes unless g is squarefree. The off-diagonal derivative
bound is unchanged if G is at most a sufficiently small fixed power
of K. For k=1,3 this yields
    ||Hhat_G||_2, ||Hhat_G||_6 << M^(-1) G^(-1/2);
thus the same estimate holds at every exponent between 2 and 6.

In particular if the independent local fourth-moment estimate gives
||a_i^+||_4 << sqrt(M G) for G >= log^2 K, interpolate it with
||a_i^+||_2 << sqrt(M) log K from BalancedLineMoment. With q=5
and p=5/2, Holder gives the dyadic cost
    K (log K)^(6/5) G^(-1/10).
This sums to O(K log K) from G >= log^2 K. The fourth-moment estimate
and the smaller G range are separate inputs, not consequences of
this reciprocal-energy lemma. No Lean formalization is claimed.
