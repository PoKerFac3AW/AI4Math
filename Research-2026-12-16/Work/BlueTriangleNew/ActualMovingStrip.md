# A moving strip through the sharp triangle, including all low amplitudes

Paper theorem under ordinary RH. This is a different type of
restriction from a major arc, a large-value test or a cutoff at
T = X^(7/12). It bounds a full signed portion of the original
triangle, not the whole triangle. In particular it does NOT assert
a bound at a prescribed center.

## 1. Results

X is a large integer, L=log(2X), J=log(2L), f=Lambda-1 on positive
integers. Write S_W(n)=sum_{a,b>=1,a+b<=n} f(a) f(b) W_n(a,b).
Use either the integer centers n in [X/2,X], or
 n=floor(XU/u), U<u<=2U, U>=exp(C L^(2/3) J^(1/3))
with C sufficiently large, and the normalized counting RMS.
In each of the following examples
                    RMS S_W << X L^2.                               (1)
For the statements below, all smooth profiles are fixed, smooth
and compactly supported on the real line. The center may be
an arbitrary real number, not necessarily an integer.

* W_n=F((a-b)/Y), Y=X/sqrt L: a diagonal strip. More generally
  one may take F((a-lambda b)/Y), with any fixed lambda>0.
  The cutoff a+b<=n remains sharp and inclusive.
* W_n=F((a-c(n))/Y), retaining ALL b<=n-a. Here c(n) lies in
  [epsilon X,n-epsilon X] for a fixed epsilon>0. Take Y=X/sqrt L
  if at least one of c(n) or n-c(n) has the lower Lipschitz
  property |g(n)-g(n')| >= epsilon |n-n'|. This includes
  c(n)=lambda n, 0<lambda<1, or a fixed interior c.
  For c Lipschitz with fixed constant take Y=X/L^(2/3).
  For arbitrary c(n) in the allowed range take Y=X/L.
  All the claims in this bullet also hold if F varies with n
  with common compact support and uniformly bounded derivatives.

In the second bullet the Y=X/L arbitrary-center bound is uniform in
the choice of selector: it bounds the RMS of the maximum over
the indicated interior windows of that size. For example one may
choose, after evaluating the sum, the location giving its largest
absolute value. The first bullet does not claim an analogous
maximal bound at that larger width. Below D=X/Y is between
sqrt L and L, up to constant factors.

## 2. Two actual frequency estimates for short physical windows

Consider windows on the scale Y centered at iY in [c X,2X],
with c>0 fixed, supported on |n-iY|<=C0 Y. Write
 Q_i(alpha)=sum_m f(m) exp(-m/X) W_i((m-iY)/Y) e(-m alpha)
with W_i smooth and uniformly bounded in each fixed derivative,
including order zero. Factors polynomial in a modulation index
will be allowed below. With T=X|alpha| and |alpha|<=1/2 we have
 |Q_i(alpha)| << sqrt X log(2+D+T) (1+sqrt T/D).                     (2)
Indeed use the Mellin explicit formula on the rescaled variable
x=m/X. The pole integral cancels the background to O(1):
sum minus integral for the background is O(1) uniformly by
Poisson with two integrations by parts at frequencies |j|>=1,
cost O(D/X) in all. For the zero 1/2+i gamma, after removal of
sqrt X the phase is gamma log x - 2 pi X alpha x. There is an
interval of length O(T/D) about 2 pi X alpha i/D of potentially
stationary ordinates. Enlarge both sides by C1(D+sqrt T).
Inside the enlarged interval use min(1/D,1/sqrt T), by the
trivial estimate and the second derivative test in log x,
including the bounded variation of the amplitude. Outside, at
distance R from the original stationary interval, integrate
twice in log x. The bound is O(D/R^2) since the first derivative
is bounded below by R, higher phase derivatives are O(T),
the support length is O(1/D), and R >> T/D as well as R >> D.
For this last assertion enlarge the ORIGINAL interval by
a constant factor about its center so that all counted tail
distances are comparable to the distance to its center.
The unit zero count and geometric summation prove (2). The
same transform estimates on the line Re s=-1/2 times
O(log(2+|Im s|)) for the logarithmic derivative suffice for
the remaining contour by the functional equation; trivial bounded
terms are harmless. The contour shift uses the usual avoiding
heights, with rapid decay for each fixed test.
In particular, at T>=D^2 one has |Q_i| << sqrt(X T) L/D.
At alpha=0 the estimate applies also without the exponential.

For any collection of windows with bounded overlap of enlarged
supports (one per integer i suffices), and T>=D^2,
 sum_i int_{T<=X|alpha|<2T} |Q_i(alpha)|^2 d alpha << T L^2.        (3)
To see this, set h=max(1,floor(X/(8T))). The geometric sum of
length h has modulus >> h on the shell, interpreted within the
unit circle. Apply Parseval to the window sums of length h.
By Abel summation the endpoint term on the product of f and
a window is bounded in the joint (i,m) square norm by
O(sqrt(Xh) L), by bounded overlap and BlueMirrorAssembly (2)
on f with a smooth taper equal to one on the required indices.
Each intermediate length s<h costs O(sqrt(Xs) L/Y) in that norm,
by the first-difference bound and the same overlap argument.
Minkowski and h<=Y give (3) on division by h^2. No local
short-interval estimate uniform in the location i is assumed.

## 3. A graph of active rectangles

For pairs (i,j) in a graph with E=O(D^2) edges, consider fixed smooth
window products on these two physical intervals. Let the actual
inclusive sums for these products be S_ij(n). Assign each edge to
one of its endpoints, with no endpoint charged more than m times.
The two vertex classes are separate. Then
 (sum_{ij} E_n |S_ij(n)|^2)^(1/2)
        << X (sqrt(m) L^(5/2)/D + sqrt(E) J^3 + 1).                (4)
The notation on the left means sum of the mean SQUARES under
the outer square root. The constants are independent of the graph.
By the exact generating function, exp(-n/X) S_ij(n) is the
integral of Q_i Q_j e(n alpha)/(1-exp(-1/X)e(-alpha)).
In the low range X|alpha|<D^2, (2) gives absolute cost O(X J^3)
per rectangle. On the rest call the integrand without the phase
G_ij. For a shell T, charge the squared L2 integral to i if i is
its assigned vertex. Use (2) on j and (3) on the i's, obtaining
 sum_{ij} int_shell |G_ij|^2
     << (X/T)^2 (X T L^2/D^2) m T L^2 = m X^3 L^4/D^2.
If windows vary with the edge, split the m incidences at each
vertex into separate lists before applying (3). Sum over O(L)
disjoint shells and use Parseval in n, which saves the factor
X in the normalized mean. For reciprocal centers instead use
ActualRoundedTransfer (3) on each edge. By (3) on individual
windows, ||G_ij||_1 << X L^3 by Cauchy on the shells. The extra
error summed over O(D^2) edges is O(X^2) by the choice of C. This
proves (4), including arbitrary measurable omissions of high
frequencies fixed separately for each edge before sampling.

The same bound applies when the masks on each rectangle vary with
n and are jointly smooth in (a-iY)/Y,(b-jY)/Y with uniform bounds
and common compact support, including multiplication by arbitrary
scalars of modulus <=1 depending on n and on the edge. Indeed cut
off a larger fixed square with smooth product bumps equal to one
on the support, then take Fourier series inside this larger square.
For fixed mode indices the window estimates cost at most a fixed
polynomial in the indices by (2)-(3); all coefficients decrease
uniformly faster than any fixed power, independently of n. Take
Minkowski in the joint norm over edges and centers after bounding
the coefficients by these envelopes. In particular we may retain
any n-dependent selection of a bounded number of edges at each n,
and sum their S_ij(n) in (4), by Cauchy at that center.

## 4. Application to the two strips

Use a smooth bounded-overlap partition of unity by translates on
the Y grid, with each support within distance 2Y of its center.

For the diagonal strip, the condition |a-lambda b|<=C0 Y leaves
bounded degree on both sides, and at most O(D) edges in total
for a,b<=X. An edge is active when |n-(i+j)Y|<=5Y, which leaves
O(1) active edges per center by solving the two independent
linear inequalities. Active supports are in a fixed interior
range [c X,2X] since n>=X/2, lambda>0 is fixed and Y=o(X).
Apply (4) to the union of potentially active edges with m=O(1).
Edges above the triangle vanish; on those completely below it
the cutoff costs nothing. The latter sum costs O(D X J^2)
by (2) at zero on each separate window and the same Fourier
series. Here we allow centers down to zero: on a doubled scale
Z<=2X with the grid center at least 4Y and Z comparable to it,
(2) applies with X replaced by Z and D by Z/Y. Its proof for
alpha=0 only requires D>=1 and D=O(L), not a lower bound in
terms of log Z. For grid centers within 4Y of zero, subdivide
into smooth doubled m scales Z<=10Y, with derivatives bounded
on rescaling to that scale. The zero-frequency bound O(sqrt Z)
sums geometrically, allowing bounded initial integers.
Thus all inactive costs fit (1).

For the moving window, choose i nearest to c(n)/Y and j nearest
to (n-c(n))/Y. Both are in interior ranges, and |n/Y-i-j|<=1.
In the b variable first subtract a smooth step equal to one for
b<=jY-C1 Y, zero for b>=jY-(C1-1)Y, with C1 large depending on
the profile support. Its support is entirely below n-a whenever
the a window is nonzero. The completed product costs O(X J^3):
the a factor obeys (2) at zero, and the b step has complete
f sum O(sqrt X J^2). For the latter, on scales near jY the
scaled Mellin transform on the half line costs
 O(min(1,1/|gamma|,D/|gamma|^2))
by variation and two integrations by parts. The unit zero count
gives O(J^2); smaller scales sum geometrically as before.
After subtraction the remainder is exactly an inclusive triangle
with an additional b window, namely one minus the step cut off
smoothly beyond jY+C2 Y, with C2 sufficiently large. Thus (4)
applies, with one active edge per n and O(D^2) possible edges.

If one indicated projection has the lower Lipschitz property,
its grid index has only boundedly many possible opposite neighbors:
n then ranges across O(Y) for each fixed index, and i+j is fixed
to within O(1) there. Assign each edge to that projection.
If c is Lipschitz, divide n into O(D) intervals of length Y.
In each interval c and n-c range over O(Y), so only O(1) edges
are used there, and E=O(D). Now every graph with E edges admits an assignment
with m<=ceil(sqrt E): charge all edges incident to left vertices
of degree <=sqrt E to those vertices, and the rest to the right,
since fewer than sqrt E left vertices remain. Hence m=O(sqrt D).
For arbitrary c simply take m=O(D) by the number of vertices.
These give respectively sqrt(m)/D << L^(-1/2) at D=sqrt L,
D=L^(2/3) and D=L, proving (1).

The extra gain is the physical shortening in (2) on one side
combined with charging the OTHER side to a single total energy,
not a pointwise improvement for the full Mangoldt polynomial.
Summing the complementary strips absolutely would lose the gain.

