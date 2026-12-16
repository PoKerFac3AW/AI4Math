
# Four-slot direct moment through and slightly past A^2

Paper addendum to VaughanJointSieve and SharpThreeBin. Keep the
joint sieve with FIXED sufficiently small gamma>0. Write
L=log(2A), J=log(2L), A the prime scale. In a five-half-slot
branch, if four distinct original slots have upper bounds U_i
in [A^.45,A^.55] satisfying
                  prod_{i=1}^4 U_i <= A^2 L^3,                    (1)
their DIRECT product has the required normalized second moment
O(1) after log factors are extracted as in VaughanJointSieve.
There is no power margin assumption. In particular all four
U_i<=sqrt(A) L^(.75) suffice; the fifth can be larger.
No lower bounds on the slots are needed. The estimate is uniform
for sharp upper cutoffs. This does NOT yet cover a collection of
five slots whose four smallest jointly violate (1).

## 1. A local mass saving per original slot

In the expansion of VaughanJointSieve equations (3)-(6), keep the
redundant hard support v_i<=U_i/m_i, with m_i<=N^gamma as there.
Do not Fourier-expand that restriction. The original fixed smooth
profiles, or sharp bounded direct restrictions, cause no loss.
For fixed Mellin and sieve Fourier parameters, suppress polynomial
factors in 2+max|b| from (5), integrable against the original smooth
weights. The absolute coefficient in a direct slot after removing
v^(-1/2) is bounded by
      prod_{p|v} min(2,B log(p)/L),   B>=1,
where B is at most a constant times 2+max|b|. Multiplying the
squared coefficient by tau_4(v), write
      f(v)=tau_4(v) prod_{p|v} min(4,B^2 log^2(p)/L^2).
Its harmonic mass to A^3 is O(poly(B)) by the same Euler product
as in VaughanJointSieve (split at A^(1/B)). There is also a local
bound for A^.2<=R<=S<=A^3:
        sum_{R<=v<=S} f(v)/v << poly(B) (1+log(S/R))/L.           (2)
Insert log v>>L on the left and sum over exact prime powers
p^j || v. By multiplicativity, the remaining factor u=v/p^j has
total harmonic mass O(poly(B)). For each u the inner sum of
j log(p) f(p^j)/p^j for R/u<=p^j<=S/u costs O(1+log(S/R)):
the powers j>=2 are summable absolutely and the primes follow
from Chebyshev on doubled intervals. This proves (2).

Write c(n) for the normalized product coefficient including n^-1/2.
Cauchy on factorizations and tau_4(n)<=prod_i tau_4(v_i) show
that the square mass in any product range is bounded by the
corresponding sum of prod_i f(v_i)/v_i. Thus for 0<=s<=.10,
  sum_{n>=A^(2-s)} |c(n)|^2 << poly(B) (s+J/L)^4.                 (3)
Indeed in this range each v_i is within ratio A^s L^3 of its
upper bound U_i/m_i, by (1), and the lower endpoints exceed A^.2
for sufficiently small gamma. The full square mass is O(poly(B)).
Also the square mass of n with a prime factor <=A^(g/J) is
O_g(poly(B)/J^2) for any fixed g>0, by (6) of VaughanJointSieve
or by the same Euler product with one marked prime factor.

## 2. Quantitative sieve constants

Use normalized measure dmu/A of SharpTranslateFourth. For
A^1.8<=X=A^(2-s) and 100 J/L<=s<=.2, SharpPrimeModulusSieve
bounds the normalized squared norm by
                       O(J/s) sum |c(n)|^2.                       (4)
Indeed the long lattice coordinate has length U>>A^(s/2),
and Brun--Titchmarsh uses log U>>sL; the exceptional single
line and the O(L) primes dividing the coefficient fit this bound.

If J^(-1)<=s<=.2 and n is supported in [X A^(-s/4),X], the
normalized bound improves to
                       O(1/s) sum |c(n)|^2                       (5)
on integers with no prime factor below A^(g/J), with g a sufficiently
large fixed constant. Here are details of uniformity in the proof
of SharpRoughPrimeSieve. Its good density costs 1/s in place
of a fixed constant by the same long-coordinate estimate.
Its bad density costs J/s. Its sections 4-5 incur at most
exp(C J/g) divisor losses for an ABSOLUTE C, since the number
of prime factors of any integer <=A^3 above A^(g/J) is <=3J/g.
In the hyperbolic version of (5) there take sigma=s/3 and
B_sieve=A^min(g/(2J),sigma/10). Its main term costs O(J/L)
instead of O(1/L). To justify the off-diagonal tails uniformly,
use fixed Gevrey-2 doubled partitions and cutoffs with logarithmic
derivatives bounded by C^(j+1)(j!)^2; the two endpoints of the
long log cutoff can be made with translates of fixed profiles.
The proof by integration by parts in section 3 there has ratio
O(A^(-4sigma/5)); section 5 Mellin truncation has O(A^(-s/8)).
For order j=ceil(C0 J) both beat any prescribed fixed power of A
by taking C0 sufficiently large. Differentiation constants are
at most exp(O(j log(2j)))=A^o(1): on a doubled interval the
ordinary jth derivative of x^(-1+it) costs at most
x^(-1-j)(j+1+|t|)^j; for the Mellin tail the derivatives in
log x of e(beta x) are bounded by (Cj)^j(1+|beta|x)^j.
The polynomial overheads in those proofs have fixed exponents.
Consequently the extra bad cost relative to 1/s is at most
exp(C J/g) J^4/L, bounded on taking g large. No split into
O(1/s) power intervals is used in (5).

## 3. Combining the layers

For n>=A^(2-100J/L) use the ordinary multiplicative large sieve
with normalized cost O(L(1+X/A^2))=O(L^4) on X=A^2 L^3.
Equation (3) alone at this endpoint gives O(J^4), so we spell out
a necessary refinement. Split instead at A^2 and use intervals
 (A^2 L^3 exp(-j-1), A^2 L^3 exp(-j)]   for 0<=j<=ceil(3 log L).
On each, every v_i is within exp(j+1) of its upper bound; by
(2) the square mass is O(poly(B)(1+j)^4/L^4). The normalized
norm, not its square, is therefore
       << poly(B) (1+j)^2 (exp(-j/2)+L^(-3/2)).
The sum is bounded. On the part below A^2 down to A^(2-100J/L)
use (3) and ordinary cost O(L), also sufficient.

Continue downwards in layers [A^(2-1.2s),A^(2-s)), starting at
s=100J/L and multiplying s by 1.2 up to the first s>=.05.
For s<1/J the norm per layer by (3),(4) is O(poly(B) sqrt(J) s^1.5),
summable geometrically. For s>=1/J, (5) and (3) cost O(poly(B) s^1.5)
in norm for the rough part. The other part costs
O(poly(B)/sqrt(J s)) by the small-prime mass and (4), summable
from the lower endpoint. The remaining short length is covered
by the fixed-margin argument of VaughanJointSieve. Minkowski and
the original Fourier and m summations prove the claim.

## 4. Insertion into the five-slot branch

In the exceptional range of SharpThreeBin, choose the four
indicated slots together in one bin. In the other two bins put
two of these four slots each, one copy of the fifth in each bin,
and one copy of each remaining slot in each. For sufficiently
small fixed epsilon the latter lengths have exponent at most
 3(.5+2 epsilon) + 1/6 + 11 epsilon + o(1) < 1.8
in base A. Use ordinary fixed-margin joint bounds on those direct
products. Each bin has weight 1/2; every slot is counted twice.
The same translate fourth moment, Mellin cost and aggregate
conclusion as SharpThreeBin follow on this component. The cut
can be made on any fixed four slots by imposing U_i directly
before character separation; no summation over a growing number
of choices of U_i is asserted.

