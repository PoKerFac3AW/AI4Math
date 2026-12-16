# A signed continuation past the conductor cube

Paper estimate under ordinary RH, for the actual continuous sharp
setup of BlueMirrorAssembly. Use the notation of MirrorBeyondProduct,
MirrorBeyondTaper and SharpMirrorSmallNumerator. For fixed 0<delta<.01
there are rho,eta>0 such that the following boxes, summed together,
contribute O_delta(X^(1-eta)):
     q=gu<q'=gv,    q,q'>sqrt(XL),    D=g u v>X,
           V>=X^delta,          G U^3 <= X^(1+rho).                (1)
There is NO lower bound on the numerator scale Y~a>=1, and no
fixed power lower bound on P=GUV/X. This strictly passes the earlier
GU^3<=X^(1-delta) restriction; the gain rho is very small. It
does NOT reach the full sector V>=U^2, nor mixed small-large terms.

Correction to an earlier draft: the opening coefficient mu(f)
multiplies the mu(f) from mu(v), producing mu(f)^2. No cancellation
in f is available that way. We work BEFORE the second restoration
for large f, keeping a congruence which saves 1/F.

Boxes with P<=4, including all crossings D=X, are treated
directly in section 4. In sections 1--3 we can take P>4 and
u>1 (u=1 forces gv<=3X).

## 1. Parameters and the common opening

We always take rho<delta/100, to be further reduced. Then
   G U >> sqrt(XL),   G V << X,    G >> X^(.24),
   P << U,     V/P=X/(GU)>=U^2 X^(-rho),  V/P >> U X^(delta/4).
Indeed G^2=(GU)^3/(GU^3) and if U<X^(delta/2) use V>=X^delta
and P<<U for the last assertion; more precisely V/(P U) is at
least a constant times max(U X^(-rho),X^delta/U^2), which suffices.
Use the opening in MirrorBeyondProduct through the second primitive
numerator inclusion-exclusion only, with the exact taper as in
MirrorBeyondTaper. The determinant gives f<<P L^3. For small f
only (defined in section 2), then restore the second kernel.

For fixed s|g, write g=sc, v=f b_0 and impose (u,b_0)=1 by
sum_{d|u,b_0} mu(d). Set u=d h z, b_0=d w and ell=h y with
h=gcd(u/d,ell). Group f~F in doubled intervals. Write
 C=G/s, Z=U/(dh), B=V/(Fd), J=X/(GV), Delta=Y F d/P.
Then z~Z, w~B up to constant factors covering the f block,
a~Y, y<<sFJ/h, (ay,z)=1, and
        B Delta=VY/P >> X^(delta/4).
The two true phases are
       e(X a/(s c u)),              e(-a y w/(s z)).                (2)
In particular neither depends on f.
We keep the common prefactor 1/(Y s F), moving F/f to a smooth
weight. Sum the real-space displacement and the two m_i expansion
indices as in the earlier notes; all their outside costs are
X^o(1).

Without extra divisibility or cancellation in f the sample count
for z,a,y is O(Z Y s F J/h); the squared Mobius sample cost is
 X^o(1) Delta (B+s Z^2) B                                          (3)
by (4') of SharpMirrorSmallNumerator. After Cauchy, multiplying
by 1/(Y s F), dividing by V J=X/G and summing the F possible
f trivially, this gives
    X^o(1) [1/(sqrt(s) d h)+ U sqrt(F/V)/(d^(3/2) h^2)].           (4)
This normalization is for a fixed c; when averaging over c~C
it is multiplied by C, and finally sum over s, so that
sum_{s<=O(G)} C << G L. The issue is exactly the sqrt(F) in (4)
when F is large. The factor 1/sqrt(s) also needs cancellation at
small s,F.

## 2. Large f: count first, with g still oscillating

For fixed f~F, do NOT expand (a',g)=1. Write v=f b, a'=f r,
k=f j. Then j=ab-ru is nonzero, |j|<<P L^3/F. For fixed
u,a,j,f we have b=j/a mod u, since (a,u)=1. There are at most
 O(V/(F U))
possible b because V/F>>U X^(delta/4)/L^3. The integer r is
determined, and we retain r>0. The proof of section 4 for the
g oscillation now applies identically with X a/(G u)>>X^(delta/4),
G>>X^.24 and |Xk/(guv)|<<L^3. In particular it gives a fixed
saving X^(-lambda), lambda>0 dependent only on delta and
independent of rho, against G. We retain mu(g)^2 with gcd tests,
including (g,f r)=1. All restrictions on g are interval cuts
or gcd tests. In particular v is already determined.

Thus summing the original amplitude X L^O(1)/(G V a) over g,
then over O(U) choices of u, over a with weight 1/a, over f~F,
j and b, costs
         << X^(1-lambda+o(1)) P/F.
Take kappa=min(lambda/3,delta/100) and rho=kappa/4. This treats
all doubled intervals F>=P X^(-kappa). On all remaining intervals
the second term of (4) saves a fixed power after summing d,h since
             U^2 F/V <= X^(rho-kappa).
So does the first if s>=X^(delta/8). The second kernel restoration
is used only here, and f is now fixed before any samples are taken.

## 3. Small s and retained f: move the common divisor into the frequencies

For s<X^(delta/8), F<P X^(-kappa) fix f and use the original weights. In (4)
the second term already saves a power by section 2. The remaining
issue is the first term. Expand the joint test (c,b_0)=1 by
sum_{e|c,b_0} mu(e). Since (c,u)=1 and d|u, necessarily (e,d)=1
and e|w. All mixed variation bounds for c,w in the previous note
still hold; the upper cut on gv is built into the log_+.

For e<=X^(delta/8) the interval maximum in c is
 <<(C/e) X^(-rho)
with fixed rho>0, by the proof of (6') of SharpMirrorSmallNumerator:
C/e>>X^(3 delta/4), and the real reciprocal parameter
X a/(s C u)>>V/P>>X^(delta/4). The w estimate with e|w is no worse
than (3). Summing 1/e therefore suffices.

For e~E>X^(delta/8)/2 write c=e c', w=e w'. The squarefree
conditions give mu(c)^2=mu(c')^2 and mu(dw)=mu(d)mu(e)mu(w')
with the corresponding coprimalities. In particular w' must
avoid e. Use the exact identity
 mu(w') 1_{(w',e)=1} = sum_{m|w', p|m implies p|e} mu(w'/m).
This follows prime by prime. For fixed e, the number of such m
up to X^C0 is X^o(1): for arbitrarily small fixed nu>0 Rankin's
bound is X^(C0 nu) prod_{p|e}(1-p^(-nu))^(-1)=X^(C0 nu+o(1)).
The last estimate follows by splitting off bounded primes and
using omega(e)=o(log X). Write m~M in doubled intervals and
w'=m w''. The w'' coefficients are now a fixed Mobius sequence
with coprimality to d s f m_2, independent of e,m,z,a,y. Indeed
e is already coprime to those integers in any nonzero term.
Conditions on c' are kept separately; no new requirement
(c',w'')=1 is imposed after inclusion-exclusion.

Fix c'~C/E or use a constant-factor enlarged interval. There are
at most O(C/E) choices. All e,m are now counted as PART of the
frequency sample:
        a y e m /(s z),    w'' of length B'=B/(EM).
The normalized first phase depends on e but has modulus one.
Since (e,u)=1 and every prime of m divides e, (a y e m,z)=1.
The spacing is again >>1/(s Z^2), and multiplicity at most
 X^o(1) (1+EM Delta)
by counting products a y e m in one class modulo s z.
The number of input tuples has increased by at most E X^o(1)
relative to section 1. All w'' interval restrictions are allowed
in the maximal estimate of SharpMirrorSmallNumerator; the original
taper and logarithm factors have bounded variation on the rescaled
w'' intervals uniformly in the other parameters.
Apply (4') without extra divisibility to B' and Delta'=EM Delta.
Their product is unchanged. The squared sample cost is now
 X^o(1) Delta' (B'+s Z^2) B'
      <= X^o(1) Delta (B+s Z^2) B.
Taking the square root of the increased sample count and summing
C/E possible c' in place of C thus improves BOTH terms of (4)
by E^(-1/2) up to X^o(1). This proves the saving for large e
without a restriction comparing G and P/Y.

## 4. Bounded products, including u=1 and the crossing D=X

Suppose 1/8<=P<=4. Keep the original primitive numerators.
Fix u,v,a and k=av-a'u, 0<|k|<<L^3. Zero is impossible since
the two reduced fractions have distinct denominators. Require
(a,u)=1, v=k/a mod u, and a'=(av-k)/u a positive integer.
The v congruence is vacuous for u=1. The remaining conditions
including the upper bounds on a,a', both denominator limits,
and D>X are interval restrictions on g, together with gcd tests.

Use t=X(alpha-a/(gu)) in MirrorBeyondTaper with both narrow
cutoffs in place. Expand b_q,b_q' with indices m_1,m_2 as before.
The kernel product, W, the change of measure and denominators
give total size and variation on the g interval
    << X L^O(1)/(G V a)
apart from the outside m_i weights, the phase e(Xa/(gu)),
and mu(g)^2 with fixed coprimalities. Indeed the second kernel's
scaled argument is t+X k/(g u v), with logarithmic derivative
O(L^3); the kernels have bounded fixed scaled derivatives after
division by X. The W-support gives alpha comparable to a/(gu)
and the logarithmic derivatives of W and both taper cutoffs
cost at most fixed log powers relative to gu/a for the combined
weight. The positive logarithms have bounded logarithmic slopes.
The limits |t|<<L^3 and m_i<=3X cost only log powers.

The same squarefree reciprocal estimate as section 3 now saves
a fixed power against the g length G, since G>>X^.24 and
X a/(G u)>>V>>X^delta while a<=4GU. For fixed k,u,a the number
of v is O(V/U), including u=1. Summing over O(U) possible u
and a with weight 1/a, then over k, proves the claimed power
saving. This argument requires no cutoff in f and no subtraction
of a D<=X estimate.
