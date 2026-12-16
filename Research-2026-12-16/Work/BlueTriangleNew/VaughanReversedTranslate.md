# Transpose the true prime pair before spectral completion

Paper continuation of VaughanHeckeTranslate. For R<=S,
RS=K^(1+rho), t=log_K(S/R), the balanced branch t<=h+beta
there admits the improved sufficient condition
                  540h+515rho+103t < 25                             (1)
with a fixed margin. In particular one may take the full union
 YZ>=K^(1-eta), delta<=h<=25/643-delta
for eta and the grid exponent sufficiently small, retaining the
same s on the whole union. This is a paper-level estimate under
the same assumptions; it does not bound all remaining entries.

## 1. The reversed orientation

In VaughanCRTTranslate section 2 exchange the original roles of
the distinct primes, their small divisors and their masks, choosing
now A=S, X=D E R, B=X/A, with D,E the original small coprime
divisors. The congruence and reciprocity expansion is unchanged.
We still need a saving over AX for T in VaughanSpectralTranslate.
Write Y=K^(h+rho+o_margin(1)), where o_margin(1) denotes adjustable
small positive fixed losses, and choose
                  Z=Y max(1,B) K^tau.
The equal amplifier estimate of SharpArithmeticTranslate holds
also for B<1. Namely a fixed class of p modulo m contains at most
O(1+1/B) terms. Using Cauchy inside that class and completing the
m sum for each prime p gives the normalized bound
   K^o(1) (1+B) Y/Z (1+Y/A+Y sqrt(A)/X).
This saves since Y sqrt(A)<<X by a power. All k,u are smaller
than Z by a power, and rounding remains valid. The different
amplifiers still force distinct p, as Z=o(X). Now the complementary
divisor satisfies
                  1<=|d|<<Z/B=o(A),
but it need not be smaller than Z. The separate conditions
(d,l1 l2)=1 are automatic on the original primes, exactly as before.

## 2. Keep cross-pair coprimality without restricting the sum

Before the second Cauchy partition the tuples into a polylogarithmic
number of classes as follows. Form the ordered list of distinct
prime divisors of |d| in [Z,1.01Z]. Its length is bounded in terms
of delta only, since Z>=K^delta. For each pair of different primes
in this list augmented by l1,l2 (in specified positions), record
the first differing binary digit and its orientation, also recording
the list length. There are O_delta((1+log K)^C_delta) records. Within
each class, the primes occurring in any two different positions
are necessarily distinct even across different tuples. Thus (b,r0 s)=1
after pairing, with b=lcm(|d|,|d'|), r0=lcm(l1,l1'), s=lcm(l2,l2'),
and (r0,s)=1. This is an exact partition, not a deletion of tuples.

Since x,w~A are primes larger than |d|, the original unit conditions
in (3) of VaughanSpectralTranslate are unchanged. The equality case
g_i=g_i' still recovers the reduced denominator l1 l2 by (d,l1 l2)=1.
Recovery, progression, Poisson and the gcd average in the other
case require precisely the cross coprimality just secured, not
|d|<Z. In particular the bound on sums over j,j' by divisor
averaging only increases upon dropping the record restriction.

## 3. Check the frequency length

Return to the local notation D~|d|, T0=Z/(D B), J0=T0 b s.
We have M J0<<r s^2 A^2 as before, since M<<A X D r0 s/Z.
Now J0/q=T0/r0 may exceed one. In the proof of
VaughanHeckeTranslate (3) keep the extra factor
                       (1+J/q)^(1/2)
from the J-side ordinary spectral large sieve in both spectra;
there is no J/q factor on the fixed coefficient side. This works
for all J<=J0, and the tails incur the same polynomial costs as
before. Accordingly the factor T0^(-1/2-theta) in (4) becomes
              T0^(-1/2-theta) (1+T0/r0)^(1/2) << 1,
since T0 is bounded below and r0>=1. All remaining estimates,
including the lcm treatment of repeated amplifiers, follow
unchanged. The resulting upper bound for this part of the
normalized square is
           K^o(1) A^(-1/2+theta) Y^2 Z^(2+2theta)/B.

In the limit B=K^(-t+o_margin(1)), log_K A=(1+rho+t)/2,
log_K Z=h+rho+tau+o_margin(1); the strict test becomes
      270(h+rho)+64t < 25(1+rho+t)/2,
precisely (1). The same fixed margins ensure the preliminary size
conditions, since h+rho<.049, t<=h+beta<.05 for beta small, hence
log_K X>=.47, log_K A<=.55, log_K(Z/B)<.11 for small enough losses.
The higher powers were disposed of before this transposition by
the same estimates as in VaughanHeckeTranslate section 3.
Finally for t>h+beta use VaughanPastProduct sections 2-5 with
rho<=eta chosen sufficiently small for the stated full union.
No factor-dependent change to the actual Vaughan coefficients,
no signed-to-unsigned substitution on the whole matrix, and no
additional zero hypothesis are used.
