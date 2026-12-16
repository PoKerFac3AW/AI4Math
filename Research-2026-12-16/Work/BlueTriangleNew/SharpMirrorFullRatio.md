# A full-numerator ratio operator below the five-sixths cutoff

Paper theorem under ordinary RH. Write L=ceil(log(2X)), l=log L.
This concerns the ENTIRE reflected middle square of the original
sharp triangle, not a submask with the former divisor weights.
Make the exact global divisor-weight change in section 1. For
any fixed 0<rho<.04 use a smooth doubled partition in the common
divisor g of the two reduced denominators. The portion with
               G>=exp(L^(3/4+rho))                                  (A)
costs O_rho(X exp(-L^.24)). There is no q,q',lcm or numerator
cut apart from the exact global support, and no ordering of q,q'.
This replaces a raw negative moment by the moving quotient in
SharpMirrorMovingRatio. It does not bound G=1 or finish the
triangle. In particular this theorem cannot be subtracted
locally from results for other coefficient systems.

## 1. Exact global convention

Keep X=N and the very same physical chi, exp(-n/X), middle
weight W and K of BlueMirrorAssembly. Set b>0 as small as
required in SharpMirrorMovingRatio and below .01. Take a fixed
smooth compactly supported real function B on (-1,2), equal to
3-t for 0<=t<=1, Gevrey of order d=1+b/4. Such steps are
standard: use exp(-t^(-4/b)) on positive t, zero otherwise,
then products, integration and rescaling. Cauchy's formula on
disks of radius c_b t gives derivative bounds C^(j+1)(j!)^d.
Set
       b'_q = sum_{m>=1} mu(qm)/(qm) L B(log(qm)/L).
For 1<n<=2X,
   sum_{r|n} mu(r) L B(log r/L) = sum_{r|n} mu(r)(3L-log r)
                                = Lambda(n).
Opening divisibility by ALL reduced fractions is exact and yields
b'_q, with q<=exp(2L)<<X^2. Hence this is a replacement from
the start, not a local alteration. The constant term b'_1-1 is
O(L^2) and the other coefficients are O(L^2/q).

Use a smooth narrow cutoff theta at |X beta|<=C L^3, with the
fixed constant C chosen sufficiently large, vanishing past
2C L^3. Outside the inner interval, up to distance 1/2 on the
circle, |K(beta)|<<X^(-100) follows exactly by the L short boxes
in BlueMirrorAssembly, increasing C. Increase C only once, not
with X. On the middle support L^8/X<alpha<1/L^2 the q=1 term
is negligible, and only 0<a<q with no wrap occurs. Write
k(t)=K(t/X) theta(t/L^3)/X and center it by subtracting
(int k) times a fixed smooth compact bump of integral one near
0. The removed integral is O(X^(-100)): the full period of K
has integral zero because chi(0)=0. Thus int_R k=0 exactly,
k is supported on |t|<=2C L^3 and its fixed derivatives are
bounded absolutely. All these errors stay negligible even
in absolute value after the O(X^4) numerator and denominator
counts and the two factors of the square. The original low and
high whole-triangle errors of BlueMirrorAssembly are unchanged.
No exceptional selections from the new middle square have been
removed. A typical rational kernel is now
                    psi_alpha(x)=X k(X(alpha-x)),  x>0.
Extend the numerator sum to all positive a, since the support
forces a/q in (0,1). Use a smooth partition in T~X alpha
with L^8<<T<<X/L^2. All doubled cutoffs can be Gevrey-2.

## 2. Full two-side Dirichlet identity

Write q1=g u,q2=g v, (u,v)=1. Fix g squarefree (other g vanish).
For r_i initially to the right and s_i initially with Re s_i<0,
replace each L B(log(q_i m_i)/L) by the factor (q_i m_i)^(-r_i)
inside its inverse Mellin integral, and each psi by
   (a_i/q_i)^(s_i-1) M_alpha(s_i),   M_alpha(s)=int_0^infty
                                          psi_alpha(x) x^(-s) dx,
again inside inversion with the usual 1/(2 pi) normalizations.
The r transform here is that of B alone with its exterior L.
Explicitly on r=(c+i v)/L the measure-weight is
   (L/(2 pi)) int B(t) exp((c+i v)t) dt dv.
Start e.g. Re s_i=-1, Re r_i=4, so all arithmetic sums converge
absolutely. The arithmetic factor is exactly
  g^(-s1-s2-r1-r2) prod_i zeta(1-s_i)/zeta(s_i+r_i) times
        prod_{p not dividing g} (1-D1(p)D2(p))
        prod_{p|g} E1(p)E2(p),                                    (2)
where
  D_i=(p^(-s_i-r_i)-p^(-1-r_i))/(1-p^(-s_i-r_i)),
  E_i=(1-p^(s_i-1))/(1-p^(-s_i-r_i)).
Indeed, off g, a p in m_i contributes -p^(-1-r_i), a p
in q_i contributes -p^(-s_i-r_i)(1-p^(s_i-1)) from the
primitive numerator, and the latter choice is forbidden on
both sides at once. Their unrestricted single-side sum is
1-p^(-s_i-r_i). At p|g, neither m_i can contain p, the two
Mobius signs cancel and both numerators must be units. This
also covers q1=q2. Crucially (2) has a paired zeta quotient,
not two unrelated truncated Dirichlet polynomials.

Shift both s lines to .6 first. The apparent pole at s_i=0
is removed by M_alpha(0)=0; all other factors are regular in
the strip. Move r_i to pure imaginary i v_i/L, using RH.
The product over p not dividing g converges absolutely
throughout, since each D_i is O(p^(-.6)) or smaller, and
there is no need to invert 1-D1D2. On the .6 lines first
discard |v_i|>L^(1+b/2) at arbitrary power accuracy. Indeed
the r weights apart from L have bound
              C exp(-c |v_i|^(1/d))
by integration by parts and the derivative estimates, with
(1+b/2)/d>1; all other costs are polynomial at fixed .6
by RH, elementary Mellin decay and the original support.
The individual M_alpha have rapid decay at infinity by
integration by parts; for fixed derivative orders their costs
are polynomial in X. This also justifies the preceding shifts
before truncation at each fixed X (the initial B transform
has constants depending on X for nonzero real parts).

Finally for each retained v_i put
  h_i=(1+|v_i|)^(1-b)/L,   sigma_i=1/2+h_i,   s_i=sigma_i+i tau_i.
These lines are to the left of .6 for sufficiently large X,
but strictly to the right of 1/2. The shifts are legitimate
for each fixed X by RH and absolute convergence. In particular
the zetas in the ratio
         zeta(1-s_i)/zeta(s_i+r_i)
       = chiFE(1-s_i) zeta(s_i)/zeta(s_i+i v_i/L)                  (3)
on the right have EXACTLY the same real part; chiFE is the
functional-equation factor. Uniformly its modulus is at most
C(1+|tau_i|)^h_i by Stirling.

## 3. Separating the moving gcd

Each product factor in (2) is expanded into absolutely summable
separated imaginary powers of the two tau_i, using the displayed
geometric denominators. Let norm denote the sum of the absolute
coefficients. Off g the factor is 1+O_norm(p^(-1-2/L)),
and at p|g it is 1+O_norm(p^(-.45)) for sufficiently large X.
Write the local expression as its off-g factor plus 1_{p|g}
times the difference. This gives a sum over squarefree l0|g
of products separated in tau_1,tau_2 with total norms B_l0
satisfying
          sum_l0 B_l0 l0^(-3/4) << L^C .                         (4)
Indeed the primes from a difference cost O(p^(-1.20)) after
weighting, and sum_p p^(-1-2/L)<<log L. All estimates are
uniform in the retained v_i and do not split the zeta quotients.
The arithmetic power g^(-s1-s2-r1-r2) is kept in the operator.

## 4. The continuous operator

In the two real Mellin integrals M_alpha use variables x1,x2,
and in the outer integral use alpha. Change variables to
     x=log(T/(X x1)), y=T log(x2/x1), t=X(alpha-x1).
Thus X x1=T exp(-x), X x2=T exp(-x+y/T), and
dx1 dx2 d alpha=x1 x2 dx dy dt/(T X). We have x bounded,
|t|+|y|<<L^3, x_i comparable to T/X. The two k factors have
arguments t and t+T exp(-x)(1-exp(y/T)). With W of size X/T,
the normalized transform takes out
          (X/T)^(1+h1+h2) G^(-1-h1-h2).
Indeed X^2 from the psi terms cancels the Jacobian and W up
to the two powers x_i^(-sigma_i). There is only one exterior
phase e(X alpha)=e(t) e(T exp(-x)). Up to outside unimodular
powers in the individual tau_i the remaining transform at
fixed t,y is a function of lambda=tau1+tau2 times
exp(-i tau2 y/T). In the lambda kernel put c_g=log(g/G).
Its form is
  sum_{g~G,l0|g} mu(g)^2 w(g/G) (g/G)^(-1-h1-h2-i(v1+v2)/L)
     int F(x,y,t) e(T exp(-x)) exp(i lambda (x-c_g)) dx.           (5)
Here w is the smooth partition; F includes all scaled smooth
physical factors and has fixed-order derivatives O_j(L^Cj).
It is independent of g. At fixed y,t the inverse multiplier
in lambda is the same sum with the integral replaced by
          F(z+c_g,y,t) e(T exp(-z) G/g)
evaluated at z. Only bounded z occur.

The L2 operator bound of SharpMirrorOperator section 3 applies.
For precision use dyadic rectangles as in BlueMirrorSubpower
section 3. In the initial square |tau_i|<=C T, each one-variable
norm from (3) is
    << sqrt(T) T^h_i exp(O(l^24+(1+|v_i|)^(1/3)))                   (6)
by SharpMirrorMovingRatio. Separated imaginary powers do not
affect these norms. In an outer rectangle with max |tau_i|
of order 2^m T, the two norms together cost additionally
O(2^(2m)) for polynomial heights, by that same lemma with
Z=O(2^m T). If |tau2| is comparable to the maximum, integrate
in y by parts six times first; otherwise |lambda| is comparable
to the maximum and integrate in x six times. This gives 2^(-6m)
at fixed log-power cost, leaving the carrier unchanged. The
smooth localized lambda multiplier can be imposed with the same
Fourier L1 cost by scaling; the translated inverse operator
satisfies the same sup estimate. There are O(1) rectangles per
level. All integrations by parts are before fixing t,y.

We record details to restrict the above to polynomial heights.
For |tau_i|>X^10 one can truncate before the rectangle argument:
the elementary bound exp(O((log(2+|tau|)) log L)) on the zeta
and reciprocal factors holds on sigma>=1/2+1/L up to .6 by the
logarithmic derivative formula as in MirrorFordCutoff section 2.
For every fixed t the derivatives in x or y of the full integrand
without the linear Fourier phase and arithmetic factors, at
orders j<=floor(L/4), are <=X^C (C T L^C1)^j with fixed C,C1.
Indeed K(r/X)/X has scaled derivatives bounded by C^j, the
cutoffs are Gevrey-2, and the arguments have analytic derivative
bounds C^j j! T; use the composition bound of SharpMirrorSmoothGlobal.
Integration by parts in the larger of |lambda| and |tau2|/T,
which is >>max|tau_i|/T, now gives arbitrary power decay even
after both elementary zeta losses. All original scale costs,
including trivial counts in g, are polynomial. This justifies
the finite height restriction.

## 5. Reciprocal bound used in (5)

Let gamma=3/4+rho, G>=exp(L^gamma). Uniformly in the bounded
z and fixed t,y the inverse multiplier of (5) is
      << G l0^(-3/4) exp(-L^.245).                                 (7)
The same estimate applies to the finitely differentiated
symbols from the rectangle argument. For l0>G^.1 the assertion
is trivial by the count G/l0. Otherwise write g=l0 n, put
N=G/l0, expand mu(n)^2 by a^2 and coprimality to l0 by b'|l0.
Steps m0=lcm(a^2,b')>N^.5 cost O(tau(l0) N^.75) absolutely,
by summing min(N^.5,N/a^2). Smaller steps give progressions
of length parameter M=N/m0>=N^.5. Their total length is
O(N tau(l0)); the factor tau(l0)<<l0^.25 is absorbed.
The twist (v1+v2)/L is O(L^(b/2)), so ordinary Abel summation
costs at most fixed log powers at high T.

If T>=exp(L^.4), apply MirrorFordCutoff section 1 to the phase
Q M/n with Q comparable to T. Here are the quantitative changes.
When log Q/log M<500 the fixed-order derivative test saves
exp(-c L^.4). Otherwise put k=ceil(2 log Q/log M), H=floor(M^.2),
s=ceil(3 k^2 log k). The Ford moment bound quoted in that file
has overhead exp(O(k^3 log^2 k)). This is exp(o(log M)) since
k=O(L^(1-gamma)) and 3(1-gamma)<gamma. The spacing calculation
and Taylor truncation there are therefore unchanged. The saving
in the exponent is >>log M/(k^2 log k)>>L^(3 gamma-2)/log L,
more than L^.245. This explains the three-quarters threshold.

If T<exp(L^.4), use smooth Poisson on each of the smaller steps,
not an interval maximum. The phase parameter T is at least a
constant times L^8, and the mesh 1/M is much smaller than 1/T.
For x' in the support of the doubled g partition the amplitude
as a function of x'=g/G has derivatives through order floor(L/8)
bounded by X^C (C L^3)^j. Indeed the kernel argument in F is
now t+T exp(-z)(1-exp(y/T))/x', whose variable coefficient
is O(L^3), not T. The other factors have the Gevrey bounds of
SharpMirrorSmoothGlobal section 3; the log twist costs at most
C^j (j+L^(b/2))^j. Fixed extra derivatives of the original
symbol affect only the polynomial prefactor. Thus exactly the
Poisson integration-by-parts bound of that section applies:
the h-th mode has size at most
    M X^C (C L^4/(T+|h| M))^floor(L/8).
This is negligible after summing over h, proving (7).

## 6. Final accounting

The two norms (6), the outside powers in section 4 and (7)
give in units of X, after (4) and the log-length t,y integrals,
   L^C exp(-L^.245+O(l^24))
    prod_i exp(h_i L+O((1+|v_i|)^(1/3))).
The dropped factor G^(-h1-h2) is at most one. The integrals in
v_i cost at most log powers, since h_i L=(1+|v_i|)^(1-b)
and the Fourier decay exponent 1/d strictly exceeds 1-b.
Summing all smooth doubled bins proves (A). Thus, up to
O(X log^2 X), only smaller common factors in the NEW full
square are needed. They are not the old restricted denominator
pieces, and their remaining cancellation is not proved here.


## 7. Improved finite cutoff with Suzuki's reciprocal bound

The exponent in (A) can be reduced to
                G>=exp(L^(2/3) l),       l=log L,                   (8)
at total cost O(X exp(-l^2.8)). This uses exactly the same
finite globally averaged B, no change of the physical sequence.
Here are two quantitative substitutions.

First in SharpMirrorMovingRatio one can replace the l^24 term
of (1) by l^2.5. In (2) of that proof take V>=l^2.1. Then
log log log H<=log(2l)<=.49 log V for large X, and the lower
threshold c1 V>=(log log(2H))^2 is still met. Thus (2) holds
with a possibly smaller absolute c; decrease the absolute b
once accordingly. In (3) the loss becomes (1+R) l^2.1 with
R<<1+b log(1+|v|). This is O(l^2.5+(1+|v|)^(1/3)):
split at log(1+|v|)=l^.35. The second exponential-in-R term
is unchanged with b sufficiently small. The small heights
cost O(l^2) in the log as before. This proves the replacement.

Second, in section 5 use T>=exp(l^3) as the high-frequency
threshold. In place of Ford apply Y. Suzuki, On error estimates
a la Walfisz for mean values of arithmetic functions,
https://arxiv.org/pdf/1811.02556 Lemma 3, page 7. On a doubled
interval of the remaining progression variable of length scale
M=N/m0, the phase is Q/n with Q comparable to T M, so his
bound relative to M is
      O(exp(-c (log M)^3/(log Q)^2)+1/T).
Here M>>G^.45, log Q<<L and M,Q>=4; subdivide the compact
range into O(1) doubled intervals, using the same estimate for
all partial sums. This costs O(exp(-c' l^3)) under (8).
The twist has variation O(L^(b/2)), paid by Abel summation.
The smaller T range still satisfies T>=c L^8 and M>>T^2,
so the short-step Poisson proof is unchanged. Consequently
(7) holds with exp(-c'' l^3) instead of exp(-L^.245).
The normalization of section 6 leaves exp(-c'' l^3+O(l^2.5))
apart from fixed log powers, proving (8). More generally
replacing l in (8) by l^(2/3+nu) for any fixed 0<nu<.1
is possible by using threshold V>=l^(2+nu) above and
log(1+|v|)=l^(nu/2) for the split; this gives the loss
O(l^(2+2nu)+(1+|v|)^(1/3)) against a saving c l^(2+3nu).

