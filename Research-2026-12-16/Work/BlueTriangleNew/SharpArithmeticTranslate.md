# Short translates with one arbitrary arithmetic sequence, either orientation

This paper argument extends SharpJointProducts to the actual signed
Heath-Brown free-factor application in SharpDistinctAliases section 18.
In its notation A=N^a is the size of the prime p, S=N^s the free
factor, u=a-s>=0, and X=N^(x+o(1)), x=1-s, the size of the arbitrary
arithmetic coefficient b_m. Thus a+x=1+u. Let h=log_N H.
With fixed positive margins, the signed block has a power saving if
 28h+27u + 5 max(x-a,0) + 7 max(a-x,0) < 1.                     (1)
This is an alternative to, not a replacement for, (36) there.
It covers, for example, a=.51, s=.50, h=.022, for which the
left side is .956; (36) fails. At a=s=.5 it permits h<1/28.

## Reduction

Use the Poisson expansion of section 18: the zero mode is removed
before absolute values and p|m contributes at most N^(1+h-a+o(1)),
which saves a power here. Keep 0<|k|<=N^(u+o(1)), |t|<=H L^4.
For fixed k,t expand the smooth multiplier in p/A and m/X only.
Its partial derivatives of any bounded order are polylogarithmic:
the arguments kS/p, m S/N of the transformed smooth functions are
polylogarithmic, and the original masks have the derivative bounds
of SharpDistinctAliases. Absolute Fourier expansion after smooth
extension as in SharpCenterKloosterman gives a common summable
majorant up to powers of L independent of k,t. Attach the normalized
coefficients to the k,t sequence, retaining identical prime and
integer sequences across the translate. Divide out the log and
divisor estimates N^o(1). Up to the prefactor S/A it suffices to
prove a power saving over A X in
 T=sum_{m~X} beta_m sum_{p~A prime, (m,p)=1} alpha_p
       sum_{k,t} v_{k,t} e(k(N+t) inv(m)/p),
for arbitrary sequences of modulus <=1 and supports as above,
because (S/A)AX=N^(1+o(1)). Write Y=N^(h+u+o(1)) for an upper
bound on the number of (k,t). All c=k(N+t) are distinct by rounding
c/N and then solving for t.

## Amplification

Let b=x-a, choose z=h+u+max(b,0)+tau with a sufficiently small
fixed tau>0, and take Z=N^z. In this notation (1) says
 2(h+u)+1.5z-b < a/4
with a fixed margin for small tau. This also gives z<min(a,x),
h+u+z<1, and Z A/X=o(A); these ensure all steps below.
Use the same amplifier primes l~Z excluding divisors of any N+t;
all |k|<Z. For EACH integer m let U_m count the eligible primes
coprime to m. This count is uniformly >>Z/log N because passing
from the entire eligible set to the one for m deletes O(log N)
primes. Absorb the bounded factor (min U_m)/U_m into beta_m.
Cauchy over m and then over the classes of lp modulo m gives
the same normalized square bound as (2) in SharpTranslateAmplification:
the factor outside the sum of squares, after division by (AX)^2,
is N^o(1)/(A^2 Z^2). The arbitrary beta sequence is now absent.

## A long prime interval causes no equal-amplifier obstruction

For the entire l1=l2 contribution use Cauchy inside each residue
class, since that class contains at most O(1+A/X) possible p.
Before the normalized factor this costs at most
 C Z (1+A/X) sum_{p~A} sum_{m~X, (m,p)=1}
      |sum_{k,t} v_{k,t} e(c inv(m)/p)|^2.
The primes p remain prime in this formula. The inner two outer
sums are at most
 N^o(1) [A X Y + A Y^2 (X/A+sqrt(A)) + X Y^2].
Indeed the diagonal costs A X Y; for unequal c,c' the exceptional
p dividing c-c' cost O(X) apiece and number O(1) for each pair.
Otherwise Ramanujan periods and prime Weil completion apply to m.
The normalized result is
 N^o(1) (1+X/A) Y/Z * (1+Y/A+Y sqrt(A)/X).
Here Y sqrt(A)<X by a power margin: if x>=a this follows from
h+u<a/2, while if x<a we have h+u+(a-x)<a/4 by the amplification
inequality. Thus the whole equal-amplifier contribution saves a
power without requiring p1=p2. This is important when X<A.

## The remaining terms

If l1!=l2, p1=p2 is impossible by the unit condition and Z=o(X).
Set d m=l1 p1-l2 p2. The derivation of the unequal-amplifier
estimate in SharpTranslateAmplification and SharpJointProducts
uses no primality of m; all unit restrictions are automatic
since the four primes are distinct and divide at most one
summand. Its parameter X there for the d range is now O(ZA/X).
The two real corrections have variation N^o(1) because
N max|k|/(AX)<=N^o(1); the recovery proof applies because
max |k t| Z=o(N) and all k and translate lengths are o(Z).
The bound for the normalized square is consequently
 N^o(1) [Y/Z + (ZA/X) Y^2 sqrt(Z) A^(-1/4)].
Both terms have fixed power savings by construction. No use of
Dirichlet GRH is required for this estimate. It does not handle
every arithmetic block with all free factors short.

