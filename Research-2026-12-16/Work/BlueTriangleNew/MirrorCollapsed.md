# Mixed mirror: collapse all second denominators before sieving

Paper proof for the physical continuous mask of BlueMirrorAssembly.
This estimate is unconditional for the stated part of the rational
integral. It uses neither a conjecture about Mobius nor a restriction
on the size of D=lcm(q,q'). The region is DIFFERENT from
MirrorMixedCube; do not subtract two separately estimated sums
on their unverified intersection.

Let q<=Q=sqrt(X L)<q'<=3X, g=gcd(q,q'), u=q/g, and let a be
the numerator belonging to q. For every fixed 0<delta<1/4, the mixed
integral restricted to

                    a >= u X^delta                        (1)

is O_delta(X^(1-eta)) for some eta>0. The reflected exponential
is essential here. There is
no assertion for a<u or a small power of multiples
after it. All tildes on dyadic sums below denote [T,2T).

## 1. Exact arithmetic identity

Use M=3X, b_q and K of BlueMirrorAssembly, and
  c_q(n)=sum_{a mod q,(a,q)=1} e(an/q).
The q=1 convention is c_1=1. Only squarefree q contribute.
For fixed q=gu and n one has the exact identity

 T_{g,u}(n) := sum_{q'<=M, (q',q)=g} b_{q'} c_{q'}(n)
   = c_g(n) sum_{e|u} mu(ge)/(ge)
       sum_{f|n, (f,gu)=1} mu(f) log_+(M/(ge f)).             (2)

Here log_+(x)=max(0,log x). To prove it use
 b_{q'}=sum_{r<=M,q'|r} mu(r) log(M/r)/r.
For squarefree r contributing we need g|r. Write r=ge f with
e=(r,u), (f,gu)=1. The eligible divisors q' of r are exactly g b
with b|f. Their Ramanujan sums add to c_g(n) f 1_{f|n}.
This proves (2), with all multiples and signs intact.

## 2. Why this full sum is the desired one

For q,a in the first factor put z=a/q, y=X(alpha-z), so |y|<<L^3.
The middle support imposes alpha>=L^8/X and alpha<=1/L^2.
In particular g>=X^delta in (1), since a<q.
Two distinct reduced fractions with q,q'<=Q and (q,q')=g
have distance at least g/(qq')>=g/(XL), ruling out overlap
with the second cutoff. The identical fraction q'=q is an
exception when u=1; it must be SUBTRACTED after (2).
The q'=1 frequency contributes no overlap. Restoring all removed
K tails for the full family costs a negative power of X as in
BlueMirrorAssembly; this includes a frequency near 1 since
alpha>=L^8/X excludes wrap. The uncut second factor is exactly
  sum_n chi(n) exp(-n/X) T_{g,u}(n) e(-n alpha).
The exceptional diagonal is treated separately in section 4.

## 3. The additive sieve on the collapsed full family

Work on dyadic g~G,u~U,a~Y. For fixed y, first-kernel size,
Jacobian, W and b_q cost O(L/Y) by
  |K(y/X)|<<X, d alpha=dy/X, |W(alpha)|<<gu/a, |b_q|<<L/(gu).
The external phase is harmless. Fix g and expand
 c_g(n)=sum_{d|g,d|n} mu(g/d)d.
Write n=d m. Then f|m in (2) since (f,g)=1. Expand the remaining
test (f,u)=1 by sum_{l|f,l|u}mu(l). Fix d,e,l. The inner
polynomial in m has length <=2X/d, frequency a/((g/d)u), and
coefficients independent of u,a:
 chi(dm) exp(-dm/X)e(-dm y/X)
   sum_{f|m,l|f,(f,g)=1} mu(f)log_+(M/(ge f)).
Their modulus is at most C L tau(m) 1_{l|m}, where tau counts
positive divisors. Their squared norm is therefore
 << L^5 (X/(d l)) tau(l)^2
by tau(l b)<=tau(l)tau(b) and sum_{b<=T}tau(b)^2<<T log^3(2T).

These rational frequencies are distinct modulo one up to
O(1+Y d/(gU)) repetitions: reducing after multiplication by g/d
recovers u from (a,u)=1; then a agrees modulo (g/d)u.
Their spacing is at least a constant times d/(g U^2), because
g/d is shared. The large sieve constant O(X/d+g U^2/d)
is O(X L/d) since gu<=Q. In Cauchy there are O(UY/l)
possible (u,a), even without e|u. Including the outside d/(ge)
factor and O(L/Y), the resulting bound is
  C X L^4/g * tau(l)/(el) * sqrt(U/Y) * sqrt(1+Y d/(gU)).
The repetition factor matters for large d; ignoring it would
incorrectly give the full saving. We handle it using the first
mirror phase in section 4.

## 4. The exact progression phase, and the exception q'=q

Set H=Y d/(g U). For H>=1, at fixed u and residue a mod (g/d)u
the interior polynomial is unchanged as a varies in that class.
The conditions on a reduce to an interval, (a,(g/d)u)=1
(constant along the class) and (a,d)=1. The external phase is
e(Xa/(gu)), and W(a/(gu)+y/X) has supremum plus variation
O(gu/Y) there by its derivative bound and compact support. The
first K(y/X) and cutoff are independent of a. Expanding (a,d)=1
by divisors b|d and then summing the progression geometrically
therefore replaces the multiplicity in the amplitude by
 T_d=sum_{b|d} min(1+H/b,1/||X b/d||),
up to absolute constants. Use infinity for the reciprocal at zero.
Here (b,(g/d)u)=1 automatically since q is squarefree.
Terms b>H can be bounded by 2 each without a phase estimate.
There are O(U/l * Y/H) classes, and the large sieve for these
distinct classes no longer needs the repetition factor. The resulting
bound for fixed g,d,e,l is thus
  C X L^4/g * tau(l)/(el) * sqrt(U/Y) * T_d/sqrt(H).          (3)
When H<1 retain the original bound. All interval cuts in (1)
are permitted since there is no dependence on a inside T_{g,u}.

Here is the averaging step with no hypothesis on the arithmetic
of the given integer X. Put B=X^(delta/4). If H<=B, the original
bound saves X^(-3 delta/8) before log losses since Y/U>>X^delta.
For H>B, separate b>sqrt(B): their total is
O(tau(d) H/sqrt(B)). For each b<=sqrt(B), the same bound holds
per b unless ||X b/d||<sqrt(B)/H. Writing d=b j, the exceptional
case implies
      j>=H/(2b)>sqrt(B)/2,   |X-nj| < j sqrt(B)/H
for some integer n (here H<=2d by a<gu and u<2U). To show the exceptional d are sparse, it
suffices to use ||X/j||<1/sqrt(B), since H>B.
For j~J>=sqrt(B)/4, the number of such integers is
    << X^{o(1)} (1+J/sqrt(B)).
Indeed each divides X+k for an integer |k|<=2J/sqrt(B), and
X+k is positive and O(X) since d<=q<=sqrt(XL). Use the elementary
maximal divisor bound. Summing over g~G,d|g,b|d with weight 1/g
is harmless:
 sum_{g~G} 1/g sum_{d|g} sum_{b|d, d/b>=sqrt(B)/2, ||X/(d/b)||<1/sqrt(B)} 1
   << sum_{b<=2G} 1/b sum_{sqrt(B)/2<=j<=2G, ||X/j||<1/sqrt(B)} 1/j
   << X^{o(1)}/sqrt(B).
Each exceptional summand may simply use the unsaved estimate since
sqrt(U/Y) sqrt(H)=sqrt(d/g)<=1. For the nonexceptional terms use
(3) and T_d<<tau(d) H/sqrt(B). Finally sum 1/e, tau(l)/l over
e,l<=3X and average tau(g)^2 over g; these cost only X^{o(1)}.
The same holds for the length of the y integral and all dyadic bins.
This proves a fixed power saving for the full collapsed sum.

For q'=q (necessarily u=1) the second narrow kernel only meets
the identical numerator a, since 1/q is much larger than L^3/X.
For fixed q,y the signed a sum in the integral has size at most
 C X L^2/(q Y) sum_{b|q} min(1+Y/b, 1/||X b/q||).
Indeed the prefactors are b_q^2, two K kernels, the Jacobian 1/X
and W of size and variation O(q/Y). Apply the same argument with
d=g=q,H=Y and Y>>X^delta, summing with weight 1/q. It gives
O_delta(X^(1-eta)).
This proves that subtracting the diagonal is legitimate. No signed
bound is inferred for a conjugated square.

What remains is the first cell a<u and its neighborhood a/u<X^delta.
The geometric step is not uniformly available for tiny d or for
a noninteger center X; the stated estimate is for the true integer
center.
