# All denominators through 4/7 in the actual mirror square

Paper extension of VaughanMirrorSquare (sections 1,2,4) and
VaughanMirrorFactored. There is now NO distinguished-prime hypothesis.
Ordinary RH, no GRH. No 2026 preprint is needed for this extension.

On each smooth shell T~X alpha of BlueMirrorAssembly, fix any
0<eta<.01 and put
    θ=4/7-eta,   B=T^θ,   Q=sqrt(X L).
Then one may remove the ENTIRE large–large block
       Q<q,q'<=B,    q!=q',    lcm(q,q')>X                         (a)
at a combined cost O_eta(X L^2), summed over the shells. The lower
lcm threshold can also be X L^.05. The same holds with two different
intervals in (Q,B] on the two sides. We do not assert a bound for
arbitrary submasks, or for the set where just one denominator is in
this range. The Hermitian power-accuracy statement in section 4 of
VaughanMirrorSquare likewise extends to any two such intervals.
The primary gain is the 4/7 denominator exponent with the physical
Ramanujan coefficients, not a general trilinear Kloosterman bound.

## 1. Reduction and exact short-factor identity

Use (2)–(6) of VaughanMirrorSquare verbatim, replacing its upper
bound B by the one above. Now B>Q forces T>X^(7/8), H=X/T<X^(1/8).
Both the freezing error and the l=0,D!=0 bound X^(s+o(1)) B
remain power savings. The D=0 main term and error likewise persist.
We need only the part l D!=0 of (4). Fix g, i~I,j~J. For sufficiently
small fixed s>0 put U=C X^(2s) I J/T. Unless U>=1 the nonzero
products are absent up to negligible tails. Thus
  T^(1-θ) X^(-2s)/C <= I,J <= T^θ,
  U <= C X^(2s) T^(2θ-1).
By smooth separation as there, we need a power saving relative to
I J for sums
 sum_{i,j:(i,j)=1} a_i b_j sum_{1<=u<=U} c_u e_j(±u inv(i)),      (b)
where a_i=A_(g i) times a smooth scaled Fourier mode and the other
two coefficients are X^o(1) after removing the summable harmonic
decay. The prefactor is O(X/(g I J)). For the first weight preserve
a bounded variation norm on i/I in the Fourier modes by taking one
extra derivative in the separation. More explicitly on modes of
index k the variation costs O(1+|k|), absorbed by taking two more
derivatives in the integration-by-parts estimate for the coefficients.

Open A_(g i) exactly as in (6) of VaughanMirrorSquare. At fixed
m,r, remove the factor mu(m)mu(r)/(m r), impose (r,g m)=1, and
factor out mu(g m). The remaining weight is
  mu(i) 1_{(i,g m r)=1} 1_{g i m in the denominator interval}
                 log_+(3X/(g i m r)).
Both outer sums are harmonic. As in VaughanMirrorFactored (1),
the interval in the product and the positive-part log can be
separated into unit twists i^(it) at polylogarithmic l1 cost;
the Fourier mode in i/I can be included in the same way. Use
this separation ONLY on the factored case below. In the long free
case leave the interval and BV weights intact.

Let M(n)=mu(n) 1_{n<=T^.01}, 1 the constant sequence, ε the
Dirichlet convolution unit and Z=M*1. For i<=B one has
     mu(i)=[ M * sum_{r0=0}^{60} (ε-Z)^{*r0} ](i),               (c)
as ε-Z vanishes up to T^.01 and 1*mu=ε. Expand binomially.
Every resulting term is a Dirichlet convolution of at most 61
short M variables and at most 60 unrestricted integer variables.
Coprimality with g m r is imposed separately on every variable.
Split the variables into doubled intervals, allowing singletons at
1. The number of such partitions and all factorization counts cost
X^o(1). We use lower dyadic lengths for exponent arithmetic: the
product of lower lengths of variables is comparable to I within
absolute factors, and on nonempty terms it is <=B.

## 2. Dichotomy and the four-variable bound

Write z for the sum of the log_T lower lengths, z<=θ. Set
  b=2θ-1+eta=1/7-eta.
One of the following holds:
 * a subproduct has exponent v in [b,θ/2];
 * a single free variable has complementary exponent <b.
Indeed if one variable exceeds θ/2, the complementary product
either works or has exponent <b. Such a variable must be free.
Otherwise either a single variable works, or all are <b; in the
latter case accumulate up to b, possible since z>=1-θ-o(1)-3s
and sufficient since 2b<θ/2. All these inequalities have fixed
margins for sufficiently small s.

In the first case let i=v0 w0 have lower lengths V=T^v and
W=T^(z-v), within fixed factors. After the separation specified
in section 1, the coefficients of v0,w0 are independent and
X^o(1). Thus apply the Deshouillers–Iwaniec estimate stated as
Proposition 2, p.6 of Bettin, Chandee and Radziwill,
https://arxiv.org/pdf/1411.7764, with rho=1, lengths J,W,U,V
and exponent e_j(±u inv(v0 w0)). The signs are equivalent by
conjugation. As in VaughanFactoredEnergy section 3, after division
by I J the result is bounded by X^(s+o(1)) T^(-1/2) times
 [ (J W)^(1/2) +
   ((U+V)^2 J W (J+V^2) + (U+V) U V^2 W^2)^(1/4) ].
We have U<<V, V^2<=T^θ, W<=T^(θ-v), J<=T^θ. Therefore
  J W <= T^(2θ-b)=T^(1-eta),
  (U+V)^2 J W (J+V^2) << T^(3θ+v) <= T^(7θ/2),
  (U+V) U V^2 W^2 << T^(2θ+2v) <= T^(3θ).
Since 7θ/2=2-7eta/2 this saves a fixed power for s small enough.
There is no independence assumption between the complementary
coefficient and j after absolute values: all hard joint interval
cutoffs were already separated or confined to a single index.

## 3. The long free variable

Let i=n t with n free and t of size <=C T^b, fixing all short
and other free inputs in t. For fixed t,j,u with (t,j)=1,
sum first on n in its interval of length O(I/t), subject to
(n,j)=1 and (n,g m r)=1. The BV factors have total cost X^o(1)
as in section 1. Expand the latter coprimality with a divisor d
of g m r, costing X^o(1) choices. Drop terms with (d,j)>1.
Writing n=d n0, each interval sum in n0 is bounded by
 X^o(1) [ (I/(t j)) gcd(u,j) + j^(1/2) gcd(u,j)^(1/2) ].           (d)
Indeed each full period is a Ramanujan sum, of absolute value
<=gcd(u,j), and the final incomplete period costs the Weil
Kloosterman bound with logarithmic completion. In detail, the
Fourier coefficient v has complete sum K(v,±u inv(d t);j) of
modulus <=tau(j) sqrt(j) gcd(v,u,j)^(1/2); the normalized l1
norm of the interval transform is O(log(2j)).
Scaling d can shorten the interval, never lengthen it.

Both gcd factors sum over u<=U to O(U tau(j)) by opening common
divisors. There are O(T^b) choices of t with X^o(1) multiplicity
and sum_t 1/t<<X^o(1). Thus after summing j and dividing by I J
the relative cost of (d) is
 X^o(1) ( U/J + U sqrt(J) T^b/I )
      << X^(2s+o(1)) ( T^(θ-1) + T^(3θ/2+b-1) ).
Here 3θ/2+b-1=-5eta/2, so this also saves a fixed power.
The actual lower length of n need not exceed T^(1-θ);
its complementary product is what matters.

Combining the cases and summing g with weight 1/g proves (3)
of VaughanMirrorSquare with the enlarged exponent, and with
the power-accuracy formula of its section 4. Finally the interval
cuts in (a) are exactly of the form required for the shallow
lcm subtraction in its section 3. No new factorization restriction
has to survive there, since (c) was used only inside the proof of
the positive majorant. This proves (a).

Numerical example: T=X^.91 and eta=.002 admit all q,q'~X^.515,
including comparable prime or rough denominators with polynomially
large lcm. Once T<=X^(7/8) no nonempty enlarged square is claimed.
