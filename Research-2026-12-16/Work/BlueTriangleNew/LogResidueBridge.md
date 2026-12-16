# A logarithmic congruence bridge for the sharp centered triangle

This is a paper-level alternative to the height-side majorant of
DyadicPairTriangle.md, not a proof of its condition B. It uses ordinary
RH only. The finite, signed residue conversion (3) below has been
checked in Lean in BlueLogResidue.lean, including the diagonal.

## 1. One energy in place of the whole length sum

Let N >= 2 be an integer, M=2N, L=log(2N). Fix a real smooth 0<=w<=1
on [0,infinity), equal to 1 through 1, zero on [2,infinity). Set
u_0=0, u_n=w(n/N)(Lambda(n)-1) for 1<=n<M, and extend by zero.
Write S=sum u_n, D=sum u_n^2, P=sum w(n/N)Lambda(n) over 1<=n<M.
We have P=O(N), D=O(NL) by Chebyshev and Lambda(n)<=log n.
Under RH, S=O(sqrt N): use Mellin inversion on the von Mangoldt sum
with the pole at 1 giving N integral w. The Mellin transform on 1/2
is rapidly decreasing by integration by parts (w' supported on [1,2]).
The zero sum is absolutely O(sqrt N), by the unit-interval zero count.
Equivalently integrate the standard RH explicit formula against -w'(x/N)/N
on [N,2N], symmetrically truncating first; the usual truncated formula
at heights of size N^2 has integrated error O(L^2) or better. The
remaining sum of the weights is N integral w + O(1).

For real h let W_h(x)=sum_{x-h<n<=x} u_n and put
  J = integral_1^M integral_R W_h(x)^2 dx dh/h^2.
Then the exact inclusive triangle is bounded by
  |sum_{a,b>=1, a+b<=N} (Lambda(a)-1)(Lambda(b)-1)| << D+J.       (1)
Indeed it is the Fourier integral over |theta|<=1/2 of
U(theta)^2 sum_{k=0}^N e(-k theta), where U=sum u_n e(n theta)
and e(t)=exp(2 pi i t). The Dirichlet factor has modulus at most
C min(N,1/|theta|). By real-line Plancherel,
  J = integral_R |U(theta)|^2 integral_1^M sinc(pi h theta)^2 dh dtheta,
with sinc x=sin x/x. For |theta|<=1/4 the inner integral is bounded
below by c min(N,1/|theta|), using 1<=h<=min(M,1/(2|theta|)).
For |theta|>1/4 on the fundamental interval use D by Parseval.
No boundary smoothing on a+b has been used.

Directly integrating the overlap (h-|a-b|)_+ also gives
  J = (log M-1) S^2 + D
      - sum_{a!=b} u_a u_b log|a-b|
      + M^{-1} sum_{a,b} u_a u_b |a-b|.                           (2)
For 1<=r<M, integral_r^M (h-r) dh/h^2 = log(M/r)-1+r/M; the
diagonal gives log M. The last term is
 (2/M) integral_0^M A(x)(S-A(x)) dx <= S^2/2, A(x)=sum_{n<=x}u_n.
Only this upper bound is needed. In fact the term is O(N) in absolute
value as well by the RH mean square integral of psi(x)-x up to 2N
(derived in DyadicPairTriangle section 3), using partial summation with w.
Hence (2) leaves only the signed logarithmic interaction.

## 2. Exact residue conversion

For 1<=d<=M write
  A_{d,r}=sum_{n congruent to r mod d} u_n, E_d=sum_{r mod d} A_{d,r}^2.
Then
  -sum_{a!=b} u_a u_b log|a-b| = sum_{d<=M} Lambda(d)(D-E_d).       (3)
Indeed sum_{d|m} Lambda(d)=log m for m>=1. The diagonal must be
removed at every modulus. The right side cannot be safely bounded
by dropping E_d: the positive term psi(M)D can be of order N^2 log N.
Lean statement BlueLogResidue.log_residue proves (3) with both signs
reversed, for arbitrary real u on range M; Real.log 0=0 is Lean's
convention for the absent diagonal.

## 3. Removing the deterministic local bias at all prime powers

For d=p^k<=M, p prime, k>=1, put U_p=sum_{p|n}u_n. Separate residues
modulo d into the d/p classes divisible by p, and the d-d/p others.
Let R_d be the sum of squares of A_{d,r} minus their respective
group means, i.e. the two within-group variances without dividing by
group sizes. By orthogonal projection,
 E_d=R_d + p U_p^2/d + p(S-U_p)^2/[d(p-1)]
    =R_d + S^2/d + (p U_p-S)^2/[d(p-1)].                             (4)
The last term must be retained: its weighted sum is of order N^2.

Write W=sum_{1<=n<M} w(n/N), so S=P-W. Among multiples of p only
powers of p have nonzero Lambda; their total weight is at most L.
Smooth or bounded-variation summation gives
  U_p = -W/p + O(L),  p U_p-S = -P + O(p L).
Inserting this into (4) and summing gives
  sum_{d<=M} Lambda(d)(E_d-R_d) = C P^2 + O(N L^2),                   (5)
  C=sum_p log p/(p-1)^2.
Indeed the S^2 term costs O(N L), since sum_{d<=M} Lambda(d)/d=O(L).
The mixed error costs at most
 O(P L sum_{p^k<=M} log p * p/[p^k(p-1)]) = O(N L^2),
and its square at most
 O(L^2 sum_{p^k<=M} log p * p^2/[p^k(p-1)]) = O(N L^2)
by Chebyshev. For the main coefficient, p>M contributes O(1/M)
by partial summation. For p<=M the tail sum of p^(-k) over p^k>M
is at most 2/M; weighting by log p/(p-1) gives O(L/M). Thus replacing
the coefficient by C costs O(N L). These estimates do not require GRH.

## 4. Exact remaining budget

Combining the preceding steps yields the following sufficient input
for (1), with no additional leading-order terms hidden:
  sum_{p^k<=M} (log p) R_{p^k}
       >= psi(M) D - C P^2 - O(N L^2).                               (6)
With the mean-square estimate following (2), condition (6) is
equivalent up to constants to J=O(N L^2), not asserted equivalent to
the original triangle. In particular it is a ONE-SIDED lower bound
for an arithmetic variance. It keeps prime-power moduli, the exact
diagonal, and the full deterministic bias. Replacing P by N integral w,
or psi(M) by M, merely by RH would itself be too inaccurate here.

For small moduli d<=L the positive diagonal term in (3) costs only
O(N L^2). After the projection one may drop their R_d>=0 to state a
stronger sufficient condition, always keeping their term in C P^2.
One cannot simply drop their full E_d in (3): this could sacrifice
a negative contribution of order N^2. No lower estimate of precision
(6) for the remaining true within-group variances is proved here.
In particular no Gaussian average, limiting PCC, or heuristic variance
law has been substituted for (6). Only the finite identity (3) has a
Lean proof in this file set; the original RH triangle remains open here.

