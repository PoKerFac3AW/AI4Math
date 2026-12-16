# Joining the short-charge vector to the sharp small-mass projection

Ordinary RH. This is the exact unconditional-in-delta remainder
calculation for BlueHarperPrimeCharge (BPC) and SharpMirrorSmallMass
(SMS), not a claim about a moving constant in the latter proof.

Use X^.91<=T<=X, L=log(2X), l=log L, R=T^(4/7), and on each
side independently q in an interval I contained in [R,2R].
The notation log and all cutoffs in this note are real. Set
  Y(q)=product_{p^a||q, p<=T^.13} p^a,  0<z<=.05.
The masks of interest are the full I, its part Y(q)<T^z and
its part Y(q)>=T^z. Only squarefree q occur.

## 1. Delete the long signed charges before cutting the mask

Take the BPC alphabet threshold P0=X^.1. Its small-divisor alphabet
contains all primes <=L^C for X sufficiently large, and P0<T^.13.
Use its proof on the FULL intervals, deleting with error O(X L^-10)
all terms with d>H or with d<=H divisible by any prime p>L^C,
where H and C are as in BPC. What remains, in the original notation
and with m=X alpha, has the form
  int e(m) W(m/X) shell(m/T)
    sum_{D in S} mu(D) P_D(m/X) P'_D(m/X) dm/X,                 (1)
where P_D=sum_{D|q,q in I} Zq (q-ordering is not imposed),
D=d E squarefree, d<=H supported on p<=L^C and E supported on
p>P0. Both sides use the SAME set S. The flags before this
deletion were d dividing the P0-smooth part and E dividing the
complement. The representation of D is unique and |mu(D)|<=1.
In particular S is a subset of the ordinary divisor-vector
coordinates, not an enlargement or many-to-one reweighting.
The large-d deletion was made ONLY for the actual signed integral;
no positive-energy conclusion for the deleted terms is required.

Split the P_D sums now by the SMS masks. In fact even if this
were done first, writing q=b0 x0 for the BPC split gives
 Y(q)=x0 product_{p|b0,P0<p<=T^.13}p=x0 y0(b0).
Thus for each b0 the two conditions are complementary interval
cuts in x0 inside I/b0, including any arbitrarily small interval.
We do not replace y0(b0) by 1.

## 2. The full remainder with tiny small-prime part

For the part Y(q)<T^z, the squared norm
 sum_{D in S} int |P_D(m/X)|^2 phi0(m/T) dm/T
     << X L (z+1/L) log L + O(X^(1-c))                          (2)
for the usual smooth shell majorant phi0 and some absolute c>0.
Indeed use VHW's positive bound on exactly this vector. A given q
is charged at most 2^10 times
    tau0(Y(q))=#{d|Y(q): p|d implies p<=L^C}
since q<=X has at most ten prime factors >P0. Write now
x=Y(q), b=q/x; this is a SECOND split at T^.13, not at P0.
For fixed x<T^z, the b have all prime factors >T^.13 and
b in [R/x,2R/x], so b>1 and
        sum_b 1/phi(b) << 1/L.
For proof choose a prime p|b and write b=p v. Each v is rough,
v<=2R. For fixed v sum over p in the doubled interval clipped
at T^.13, at cost O(1/L) by Chebyshev, since 1/(p-1)<<1/p.
The v reciprocal-phi sum is bounded by the Euler product over
T^.13<p<=2R. Overcounting is harmless.
On the other side
 sum_{x<T^z} tau0(x)/phi(x)
  <= sum_{d supported on p<=L^C, squarefree} 1/phi(d)
                sum_{n<=T^z} 1/phi(n)
  << log L (1+z L)
when x is restricted to squarefree integers. Use Mertens for
the first sum and phi(dn)>=phi(d)phi(n). This proves (2),
uniformly even when z varies. In particular z=C0/l for any
fixed C0>0 costs O_{C0}(X L).

## 3. Precise remaining input, including the mixed terms

For z=C0/l it suffices that the complementary Y>=T^z mask obey
the SAME vector estimate O(X L) restricted to D in S on each
side independently. An O(X L) bound on the unrestricted positive
SMS divisor vector automatically suffices by restriction.
Add the two square-root norms inside their common Hilbert space;
then Cauchy in D,m on (1), since W(m/X) dm/X is bounded by
a constant times the positive shell measure, proves O(X L) for
the full two-interval coprime pairing. This pays both mixed terms
and uses no subtraction of bounds for incompatible signed sums.
The original lcm condition is automatic since R^2>>X L.
Only the positive complementary bound with the moving z and
uniform constants is needed beyond the inputs above. A theorem
with a completely uncontrolled constant depending on fixed z
does not imply that step.

