# Cross-block sign and rank in the Vaughan Mellin energy

Keep VaughanSharpEnergy.md, its actual coefficients, and its fixed
nonnegative Mellin-height weight phi. Write u_i=log U_i and D=u_1-u_0.
For disjoint doubled intervals I=[R,2R), J=[S,2S) in [M^.30,M^.39],
uniformly as M grows, we have

 (1/M) Re integral phi(t/M) |zeta(s)A(s)|^2 P_I(s) conjugate(P_J(s)) dt
    = c_phi (log 2)^2 [1+log(M/(RS))/D] + o(1),  s=1/2+it.             (1)

In particular these mixed real parts are POSITIVE and of constant size
after division by M. They are not a source of destructive interference
in the positive energy. This is not the signed Hankel pairing appearing
in the actual triangle; no sign is deduced for that pairing.

## 1. The cutoff constants

The quadratic forms Q and R from VaughanSharpEnergy satisfy
 Q(lambda)=1/D+o(1/L),   R(lambda)=1+o(1).                               (2)
Here the notation R(lambda) is the logarithmic gcd form, distinct from
the lower endpoint of I. We include the evaluation to avoid treating a
possibly signed off-diagonal term as if it were positive automatically.

For z>=0 write C_j(z)=sum_{m<=exp z} mu(m) (z-log m)^j/m for j=1,2.
The classical prime number theorem with its standard zero-free-region
error for the Mobius sum implies C_1(z)=1+o(1): partial summation
makes sum mu(m)/m and sum mu(m)log(m)/m convergent with arbitrarily
large logarithmic savings in the tails. Their values are 0 and -1 by
1/zeta(1+s)=s+O(s^2). Integration gives C_2(z)=2z+o(z) as z grows.
Also C_1 is bounded and C_2(z)<<z+1, as proved in the previous note.

For squarefree l<=U1 put W_l=l/phi_E(l). The corresponding restricted
sums with (m,l)=1 equal W_l times the expectation of
C_j(z-log d) 1_{log d<=z}, under probabilities 1/(W_l d) on integers
d supported on the primes of l. The expectation of log d is
sum_{p|l} log p/(p-1)=O(log L): for p<=L use Chebyshev and for p>L
bound 1/(p-1) by 2/L and sum log p<=log l. Thus for z>=sqrt L the
restricted first sum is W_l(1+o(1)) uniformly, by Markov at z/2
and the boundedness of C_1. The second sum is W_l(2z+o(L)) uniformly
for 0<=z<=u_1, since sup_{0<=w<=u_1}|C_2(w)-2w|=o(L) and truncating
z-log d to its positive part costs O(log L) in expectation.

Outside the two boundary regions |log l-u_i|<=sqrt L, substituting
z=u_i-log l gives, with E_l=1_{U0<l<=U1},
 F_l=mu(l)/(phi_E(l)D) (E_l+o(1)),
 G_l=mu(l)/(phi_E(l)D)
    (sum_{i=0,1} (-1)^(1-i) 1_{l<=U_i}(2 log l-u_i)+o(L)).
In particular for E_l=1 the parenthesis in G_l is 2 log l-u_1+o(L).
For E_l=0 the bound G_l<<1/phi_E(l) suffices.

We use sum_{l<=X} mu(l)^2/phi_E(l)=log X+O(1). To see it, the
Dirichlet series is zeta(1+s) times
 product_p (1+(p^(-s)-p^(-2s))/(p(p-1))).
The latter factor has absolutely summable coefficients even with one
logarithm, and value 1 at s=0. Convolution with 1/n gives the formula.
In particular the two excluded boundary regions have total mass O(sqrt L)
with these weights, so by (4) of the previous note they contribute
o(1/L) to Q(lambda) and o(1) to R(lambda). The same estimates apply
to the remaining portion outside E_l=1 via the uniform o(1) for F_l.
Therefore Q(lambda)=(D+o(L))/D^2. The Jordan derivative formula there
and the O(log L) bound for the extra prime sum give
 R(lambda)=2 D^(-2) sum_{U0<l<=U1} mu(l)^2/phi_E(l) (u_1-log l)+o(1)
          =1+o(1)
by partial summation. This proves (2).

## 2. Different blocks

Use the real polarization of formula (3) in VaughanSharpEnergy, expanding
the mean square of the sum of the two prime blocks and subtracting the
individual squares. Prime powers of exponent >=2 cost o(1) on this
normalized scale by the power-saving result there and Cauchy. Put
 b_I=sum_{p in I} log p/p,  d_I=sum_{p in I} log^2 p/p,
and use corresponding notation for J. For distinct primes p,q their
lcm is pq and their gcd is one. Since both exceed U1 the mixed main term
after extracting c_phi is exactly
 [(log M+c'_phi)Q(lambda)+R(lambda)] b_I b_J
       -Q(lambda)(d_I b_J+b_I d_J).
Thus the off-diagonal entries are restrictions of a matrix of rank
at most two before power-saving errors, since only b,d occur.
By the prime number theorem b_I=log 2+o(1), d_I=(log R)b_I+O(1)
and similarly for J. Substitute (2) to get (1).
All constants are uniform on the displayed power-separated scales.

## 3. What this rules out

The aggregate of the off-diagonal real parts for J0 doubled disjoint
blocks is of order M J0(J0-1), with the diagonal of order M J0 log K.
Both are of order M log^2 K for J0 comparable to log K. Throwing away
the diagonal alone does not save the missing logarithm in this energy.
Keeping the original nonconjugated signed triangle integral is essential.
This paper calculation makes no claim of Lean formalization.
