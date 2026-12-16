
# A prime-modulus large sieve below the length barrier

Paper lemma for the arithmetic factors in SharpDistinctAliases §15
and the four-factor discussion in §21. Let A>=3, 0<delta<1 fixed,
1<=X<=A^(2-delta), L_A=log(2A), J_A=log(2L_A).
For any coefficients on an interval I of at most X integers,
 sum_{A<=p<2A, p prime} sum_{chi mod p, nonprincipal}
    |sum_{n in I} b_n chi(n)|^2
       <<_delta (A^2 J_A/L_A) sum_n |b_n|^2.                         (1)
In particular with the log p/(p-1) weights and division by A,
the loss in the normalized second moment is O_delta(J_A) instead
of O(L_A). The result does not require cancellation hypotheses
on b_n, nor an average over longer prime ranges.

## Local density

We first prove that on R/Z every arc of radius 1/X contains
 <<_delta (A^2/X) J_A/L_A                                           (2)
fractions a/p with p as above and 1<=a<p. If X<=100A this follows
from the prime count and the bound 1+2p/X per p. Otherwise choose
a real center theta and lift the numerators so
 |p|<=2A, |a-theta p|<=2A/X.
All these pairs are primitive. Let T=A^2/X>=A^delta and scale
the integer lattice by
 (u,v) -> (u/(2A), X(v-theta u)/(2A)).
The determinant is 1/(4T). If all retained points lie on one line
through zero there are at most two primitive points. Otherwise use
a shortest nonzero Euclidean vector b1 and complete it to a basis,
subtracting an integer multiple of b1 from b2 until its parallel
component has absolute value <=|b1|/2. This is possible since b1
is primitive. Then |b1|<=|b2| and sin(angle)>=sqrt(3)/2. Since
some point of norm <=sqrt(2) is independent of b1 we have
|b2|<=2 sqrt(2)/sqrt(3). Each retained pair has integer coordinates
i,j with |i|<=U=C/|b1|, |j|<=V=C/|b2| by Cramer's rule, for an
absolute C, say C=4. Thus 1<=V<=U, UV comparable to T, U>>A^(delta/2).
Writing the unscaled first coordinates of the basis as c,d gives
 p=c i+d j,   (c,d)=1,   0<|c|<=4A.
Indeed c=0 would give |b1|>=X/(2A)>50, impossible.

For each j with (c,dj)=1 the primes in this progression are counted
by Brun-Titchmarsh on an interval of length at most (2U+2)|c|
(enlarge to this length), giving
 << U |c|/(phi(|c|) log(2U)) <<_delta U J_A/L_A.
For |c|=1 use the same interval upper sieve, or Brun-Titchmarsh
with modulus 1. If (c,dj)>1 then every prime divides c, giving
at most O(log A) choices, absorbed by this bound for large A.
The estimate |c|/phi(|c|)<<log log(3|c|) follows by the ordinary
Mertens product up to log(3|c|) and bounding the remaining factors
using their number. Summing over j proves (2).

## Passing back to primitive characters

For F(t)=sum_{n in I} b_n e(nt), shift I to start at zero, which
preserves its absolute value. Apply the local Sobolev inequality
on each arc of radius 1/X to bound |F(a/p)|^2 by a constant times
 X integral_arc |F|^2 + X^(-1) integral_arc |F'|^2.
For X<2 the result is immediate; otherwise (2) bounds the overlap.
Parseval and |n|<=X after shifting give the additive large sieve
with constant O_delta(A^2 J_A/L_A). To pass to (1), use the Gauss
expansion of a nonprincipal character modulo p, then include all
characters in the resulting nonnegative square sum over dual
characters. The bound per p is
 (p-1)/p sum_{a=1}^{p-1} |F(a/p)|^2.
This proves (1).

## Consequence for fixed rough factors

Let X_i<=A^(2/3-eta), and assume each factor has coefficients of
absolute value <=1/sqrt(n), supported on integers n<=X_i having
no prime divisor <=A^eta, for fixed eta>0. For each i its sixth
moment with respect to the measure
 (1/A) sum_{p~A} log(p)/(p-1) sum_{chi nonprincipal}
is O_eta(J_A). Indeed the cube has length <=A^(2-3eta), each
product has O_eta(1) ordered factorizations, and the sum of squared
coefficients of the original polynomial is at most
 prod_{A^eta<l<=X_i prime} (1-1/l)^(-1) <<_eta 1.
Apply (1) to the cube. Hence four such polynomials cost J_A^(2/3)
in Holder, leaving room for one fourth-moment t polynomial. In the
same measure the shifted t fourth moment is O(H^2) for H=N^h,
A=N^a, 2h<a with a fixed margin: on |t|<=H L^4, the exact-product
diagonal gives O(H^2) using sum |W(t/H)|<<H and the bounded sup,
the other tuples have O(L) choices of prime divisor and cost
O(H^4 L^2/A)=o(H^2) by the argument of §12. The tails are negligible.
These estimates concern separated rough supports. Sieve selectors
coupling the four intervals require their own separation argument.


## Why the J_A in (1) cannot be deleted for arbitrary inputs

This is a lower bound for the unrestricted operator, not for the
specific arithmetic coefficients of the triangle. Fix 0<delta<1.
Take c to be the product of primes up to eta log A, where eta>0
is fixed and small enough that c<=A^((1-delta)/2) for all large A.
By Chebyshev and Mertens, c tends to infinity and c/phi(c)>>J_A.
Set X=floor(A c/100). By the prime number theorem and pigeonhole
some unit class r mod c contains >> A/(phi(c) L_A) primes in [A,2A).
Choose 1<=a<c with ar=1 mod c. For each such p, b=(ap-1)/c
is an integer in [1,p-1], and |b/p-a/c|=1/(pc)<=1/(100X).
Take the same input z_n=e(-a n/c) on 1<=n<=X for all primes,
F(t)=sum z_n e(nt). Clearly |F(b/p)|>=X/2.

Gauss expansion and orthogonality yield the exact identity
 sum_{chi nonprincipal mod p} |sum_n z_n chi(n)|^2
 = (p-1)/p sum_{j=1}^{p-1}|F(j/p)|^2
       - (1/p)|sum_{j=1}^{p-1} F(j/p)|^2.
In the last term the absolute sum (modulus outside) is at most
p floor(X/p)+X<=2X by additive orthogonality. Thus the left side
is >> X^2 for each of these primes, and summing gives
 >> X^2 A/(phi(c)L_A) >> (A^2 J_A/L_A) sum_n |z_n|^2.
The loss is therefore necessary even for some intervals strictly
inside the admissible power range. Pigeonhole, not equidistribution
in individual arithmetic progressions, is what gives the modulus
cluster. The construction does not resolve whether products of
the restricted rough polynomials in the preceding section admit
a further improvement.

