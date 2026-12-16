# Four prime slopes in a narrow ratio interval

This is the counting input for the balanced transition. All constants
in comparisons of scales are fixed. Put A=sqrt K, K^(.5+beta)<=M
<=K^(1-delta), 1<=G<=log(2K)^6, Y=MG/A and L=log(2K).
For r=2,3,4 consider ORDERED distinct pairs (p_i,n_i), p_i prime
comparable to A and n_i positive comparable to Y, with
 |n_i p_j-n_j p_i|<=R for all i,j.
For 1<=R<=K^b, b sufficiently small in terms of beta,delta, we have
 sum_{such tuples} product_i log p_i << A Y R^(r-1).                    (1)
There is no log or log-log loss. Here Y>>K^beta, A/Y>>K^(delta/2).
Since n_i<p_i the fractions are reduced and distinct. The primes
are distinct too, since a repeated prime gives a determinant of
modulus at least p_i. We may take b<min(beta,delta)/100 throughout.

## 1. Coordinates and the one-parameter sieve

Choose two points of maximal absolute determinant, interchanging and
relabelling so D=n1 p2-n2 p1>0. Put h=(n1,n2), d=D/h, x=n1/h,y=n2/h.
Write l=p2/p1 modulo D, a unit (the modulus 1 has one class).
Then x p2-y p1=d and
 gcd(lx-y,D)=d,
as follows by multiplication by p1. Each further point is
 (p_i,n_i)=[a_i(p1,n1)+b_i(p2,n2)]/D,
 |a_i|,|b_i|<=D,  a_i+l b_i=0 mod D.
Every determinant between distinct points is nonzero. In particular
for i>=3 these a_i,b_i are nonzero and have no common prime outside D:
such a prime would divide p_i, impossible since |a_i|<=D<p_i.

For fixed D,h,l,x,y and all a_i,b_i, use coprimality of x,y to write
 (p1,p2)=(P1,P2)+t(x,y)
on the line x p2-y p1=d. The extra congruence p2=l p1 mod D puts t
in one class modulo h by the gcd condition, or there are no points.
Writing t=t0+h z now gives simultaneous integer linear forms
 p_i=P'_i+n_i z
with z in an interval of length O(A/Y). Integrality of the initial
values follows from the congruence, and we restrict to choices with
integer n_i in range. At a prime dividing both coefficients of one
form no solution is possible since n_i<p_i. Distinct forms have
nonzero pairwise determinants D_ij=n_i P'_j-n_j P'_i, all of
modulus at most D. The upper-bound sieve, including the log weights,
costs at most
 C (A/Y) product_i F(n_i) product_{i<j} F(|D_ij|),                       (2)
 F(n)=product_{p|n}(1+C_r/p).
For clarity, outside primes dividing slopes or determinants and
p<=2r the number of forbidden classes is r. Here is an elementary
Selberg justification of (2). Put T=A/Y, z0=T^.05. Sieve just the
good primes <=z0. For squarefree d on them let f(d)=r^omega(d)/d,
g(d)=product_{p|d} r/(p-r), J=sum_{d<=z0}g(d).
Use weights supported on these d<=z0
 lambda_d=mu(d) g(d)/f(d) J^(-1) sum_{m<=z0/d,(m,d)=1} g(m).
Then lambda_1=1, |lambda_d|<=2^omega(d), and the density quadratic
form sum_{d,e} lambda_d lambda_e f(lcm(d,e)) equals 1/J:
expand 1/f(gcd) as the divisor sum of 1/g and invert
sum_{d multiple of l} lambda_d f(d)=mu(l)g(l)/J.
The integer counting errors from the squared weights are
O(z0^(2+o(1))) by the at most r^omega(lcm) classes. Primes p_i
all exceed z0. Restrict the Euler product for J to primes <=z0^c
for a small fixed c. Under the normalized product weights the expected
log of the squarefree product is at most sum_{p<=z0^c} r log p/p
<=2rc log z0, so at least half its weight lies below z0. Mertens
then gives J>> (log T)^r divided by the bad-prime factors in (2),
after enlarging C_r. As log T is comparable to log K the log weights
are absorbed and the power error is harmless.

## 2. Averaging all local factors

At fixed D,h,l there are O(D) choices of each further vector (a_i,b_i)
by the congruence. Ignoring restrictions except y=lx mod d, there are
O((Y/h)^2/d) choices of x,y. We show that (2) can be summed at these
cardinalities with a loss of at most a fixed power of F(D), after
averaging over l. Any fixed moment of F has the upper bound
 sum_{m|n} mu(m)^2 C_1^omega(m)/m
for a suitable fixed C_1. Primes dividing D may be removed throughout
by charging F(D) to the appropriate power.

For each slope, first hold the further vectors fixed and average over
x,y. On writing y=l x+d z, the coordinate x runs over O(Y/h)
integers and z over a translated interval of length O(Y/(hd)).
For a squarefree m coprime to D the condition m|n_i imposes a primitive
linear congruence on x,z: for i>=3 the coefficients up to units are
a_i+l b_i and b_i d, and for i=1,2 use x and y. Thus for m<=K^(beta/4)
the solution count is O((Y/h)^2/(d m)). Indeed if the second coefficient
has gcd s with m, then x is restricted to multiples of s and each
admissible x imposes one class on z modulo m/s. Both lengths exceed
m. The larger m terms in the displayed divisor bound are pointwise
O(K^(-beta/4+o(1))) by the divisor bound since n_i<<K.
Consequently each fixed moment after removing primes of D has bounded
average at the claimed cardinality. Apply Holder to the finitely many
slopes. No lower bound on the number of admissible tuples is used.

The further vectors belong to the lattice
 Gamma_l={(a,b):a+lb=0 mod D}
of covolume D. Except for O(D^(.5+o(1))) classes l the shortest
nonzero length is >=D^.25. Indeed for |a|,|b|<=D^.25 a solution
requires gcd(b,D)|a and then admits at most gcd(b,D) classes; b=0
or a=0 is impossible for nonzero short vectors at large D and l a
unit. Summing over b then a proves the assertion. For exceptional l,
each determinant is <=D in modulus so the product of their local
factors is D^o(1); this is absorbed in the exceptional fraction.

For other l write vectors in a reduced basis of Gamma_l of lengths
comparable to lambda and D/lambda, lambda the shortest length:
a shortest vector is primitive in the lattice, complete it to a
basis and subtract a nearest integer multiple of it from the second.
The second has perpendicular height D/lambda; by shortest length
lambda<<sqrt D, so the basis angle is bounded away from zero.
Thus coordinates of vectors of length O(D) lie in a rectangle with
side lengths O(D/lambda), O(lambda), using fixed comparison constants;
both scales are >>D^.25. For any determinant involving a further
vector, fix the other point and sum over this rectangle. For a base
point the determinant is up to sign one of a_i,b_i. For two further
points it is up to sign (a_i b_j-a_j b_i)/D. Modulo m coprime to D
these give primitive linear congruences for divisibility by m, since
the basis determinant D is invertible and the fixed other vector
is primitive away from D. Hence for m<=D^.1 at most O(D/m) choices
are possible. Larger m again cost D^(-.1+o(1)) pointwise by the
nonzero determinant and |D_ij|<=D. The bounded-moment argument now
applies to every determinant factor by Holder, with total cardinality
O(D^(r-2)) for the further vectors. The first pair only costs F(D).

## 3. Total

Using at most D choices for l, for fixed D,h the total in (2) is
 << (A/Y) D D^(r-2) (Y/h)^2 / (D/h) F(D)^C2
  = A Y D^(r-2) F(D)^C2 / h .
Summing h|D introduces at most another fixed power of F(D).
All its fixed powers have bounded ordinary average by the same divisor
expansion and convergence of product_p (1+C_1/p^2). Summing D<=R
proves (1), including small D after adjustment of constants.
