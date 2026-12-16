# Coprime cofactor boxes and a deduplicated small-prime wheel

Paper theorem, not Lean. Read after AllNoncoprime.md. Here the
cofactors m,n are COPRIME. We bound the discrepancy only, on actual
full prime tails, not arbitrary prime boxes. No Goldbach asymptotic
or progression-PNT is assumed.

## Statement

Use the hypotheses of AllNoncoprime.md: smooth F of Shifted28.md,
N^eps<=H<=N^(1/6), 0<eps<1/6, N^(3/10)<=P<=sqrt(N)/H^(7/13).
Let eta=eps/100, theta=eta/4, R=N^theta. Define
 D(d,e)= sum_{|h|<=B} w(h)
           sum_{m,n>=2, gcd(m,n)=1, d|m, e|n}
              ( T_mn(N+h;P)-I_mn(N+h;P) S_mn(N+h) ).
Then, for every fixed A>0,
 sum_{d,e>=2, gcd(d,e)=1, de<=R} |D(d,e)|
     <<_{eps,A} N/(log N)^A    unconditionally,                         (1)
     <<_eps N^(1-eta/2)         under ordinary RH.                        (2)
In particular the coprime box 2|m,3|n is included for large N.
This is a summable bound over divisor tests, not a claim about
arbitrary unions of those tests. A precise removable union follows
in Section 5.

## 1. Scaling, including all Mobius intersections

Insert sum_{s|m,s|n} mu(s) for coprimality. At r=N+h only s|r
can contribute. Put
  X=N/s, t=r/s, D=d/gcd(d,s), E=e/gcd(e,s).
Thus gcd(D,E)=1, DE<=R, and m=sDa, n=sEb with a,b>=1. Even at s=1,
a=b=1 are allowed because d,e>=2; one of D,E may become 1 for s>1.
As in AllNoncoprime.md (4), the tail s>H N^eta costs N^(1-eta+o(1))
per box using the unrestricted absolute majorant at fixed s. There
are <=R(1+log R) ordered boxes. Retaining absolute values in d,e is
therefore harmless for this tail.

Take s<=H N^eta. Keep Q=max(P,N^(3/8)), Y=N^(1/4), L=log N,
G_t(x)=F(x/X)F((t-x)/X), and C,C0,B_j as in AllNoncoprime.md.
Here Q^2/X<=N^(-eps/20), so DE Q^2/X<=N^(-eps/25).
The true convolution now uses
  1_{D|u} A_P(u/D),  1_{E|v} A_P(v/E),  u+v=t,
with these functions zero outside the divisibility condition, and
the model uses
  sum_{a,b>=1} S_{Da,Eb}(t)/(DE ab)
             integral_{x>DaP,t-x>EbP} G_t(x) dx.                        (3)
The factor s in S_{sDa,sEb}(st)=s S_{Da,Eb}(t) cancels as before.

## 2. Exact reduced-denominator folding

For positive k let j_D(k)=k/gcd(k,D). The character identity
  c_k(Da)/phi(k) = c_{j_D(k)}(a)/phi(j_D(k))                            (4)
holds for every k. Indeed projection of units modulo k onto the
units modulo j_D(k) is onto by CRT with equal fibers, and D/gcd(k,D)
is a unit modulo j_D(k). In the opposite direction
  1_{D|u} c_j(u/D) = (1/D) sum_{k: j_D(k)=j} c_k(u).                   (5)
To see (5), lift each reduced fraction b/j modulo one to its D
preimages under multiplication by D. The sum of their exponentials
vanishes unless D|u and then equals D e(bu/(Dj)). The preimages
are exactly all reduced fractions with the indicated denominators,
including j=1, without multiplicity. In particular j_D(k)=1 iff k|D.

For real x on the support and any j put
  Z_1(x,D;C)=log(x/D)-C,
  Z_j(x,D;C)=-Lambda(j)/phi(j)  for j>=2.
We show that the true convolution and (3) differ by
  (1/(DE)) sum_{k|D or k|E} c_k(t) integral G_t(x)
     [ Z_{j_D(k)}(x,D;C) Z_{j_E(k)}(t-x,E;C)
      -Z_{j_D(k)}(x,D;C0) Z_{j_E(k)}(t-x,E;C0) ] dx
      + O(X N^(-3/16+o(1))).                                         (6)
The union counts k=1 only once. The same c_k(t) appears in both
models; no extra factor phi(k) occurs.

## 3. Verifying the uniform error

For the actual side discard higher powers as in AllNoncoprime.md (5),
at total O(X L^2/sqrt(Q)) or better: apply the multiples bound up to
2X/D on the first side and 2X/E on the other. Expand by (5).
The coefficient for a reduced fraction of denominator k is
1/D times log(x/D)-C if k|D, otherwise -B_{j_D(k)}/D. Its denominator
is <=DQ. The other side has denominator <=EQ. Matching fractions
contribute c_k(t); other frequencies and nonzero Poisson aliases cost
arbitrary inverse powers by DE Q^2/X<=N^(-eps/25) and smoothness,
as in AllNoncoprime.md. Derivatives of log(x/D) of positive order
are identical to those of log x, and constants are O(L^2).

For the model the first coefficient before the 1/D factor is
  sum_{1<=a<x/(DP)} c_{j_D(k)}(a)/(a phi(j_D(k))),
by (4), and likewise on the second side. The strict cutoff
M_D=ceil(x/(DP))-1 exceeds N^(1/3-eta-theta-o(1)) on support,
and similarly for E. The harmonic estimate of AllNoncoprime.md
therefore applies through k<=Y.

Here are error details that keep the ranges uniform. Since
1/phi(j_D(k))<=D/phi(k), both the model coefficient and its Z
replacement, before the 1/D factor, are bounded by
O(L^2 tau(k) D/phi(k)); the actual truncated coefficients obey
the same bound. Thus after the outer 1/(DE), the k>Y tails on
both sides cost O(X N^o(1)/Y) by (7) of LongPairLocal.md. For k<=Y
the actual substitution B_j -> Lambda(j)/phi(j) costs O(L/Q) per
coefficient before 1/D (zero error for j=1), so the product cost
is O(X N^o(1)/Q) using sum_{k<=Y}|c_k(t)|/phi(k)<=N^o(1).
The harmonic substitution costs at most
  O(k tau(k) D/(phi(k) M_D))
before 1/D, also valid for j=1. Thus the integrated product error
is O(X N^o(1)/min(M_D,M_E)) by the weighted divisor bound in
AllNoncoprime.md. These estimates prove (6). Summed over all boxes,
s|r and h, the error costs at most
  N H R N^(-3/16+o(1)) <= N^(1-1/48+theta+o(1)).
This is below (2).

## 4. Constant mismatch, without any AP distribution input

In each integral of (6) replace t by X (not in c_k(t)). The total
integral error per k is O(L^4 |h|/s) by BV translation. In the sum
over k, use |c_k(t)|<=k<=DE and tau(D)+tau(E)<=N^o(1). Thus the
full translation error is O(H^2 R N^o(1)), negligible. The frozen
integrals are independent of h. For k=1 the absolute integral
is << X L^2 |C-C0|. For k>1 dividing D or E exactly one Z involves
C, and the other is -Lambda(k)/phi(k), since gcd(D,E)=1.
The bound is therefore <<X L |C-C0|/phi(k), for k>1.

Expand c_k(t) into reduced additive phases. Poisson over all integers
t for w(st-N)c_k(t) gives zero when sk<=2H: a positive contributing
frequency is at least 1/k but must lie in (s/(4H),s/(2H)).
The truncation to |st-N|<=B has superpolynomially small error,
uniformly since s,k are polynomially bounded. For sk>2H use
  sum_t |w(st-N)c_k(t)|/phi(k)
    << sum_{b|k} (b+H/s)/phi(k) << tau(k)^2,                           (7)
by the divisor formula, Schwartz decay on multiples of b, H/s<k/2
and k/phi(k)<=tau(k). This also handles k=1. The total per s,d,e
after (7) is at most
  const * (N/s) L^2 |C-C0| tau(D)^3 tau(E)^3/(DE)
apart from negligible errors.

To sum without losing a power, note that d=Dg with g=gcd(d,s)|s.
Hence
  sum_{d<=R} tau(D)^3/D <= tau(s) sum_{j<=R} tau(j)^3/j
                         << tau(s) (1+log R)^8.
For example tau(j)^3 <= tau_8(j) by assigning each of three divisors'
prime exponents to nested subsets at each level (eight possible
membership subsets); summing the eight-fold divisor function with
weight 1/j gives the bound. Likewise sum_{s<=2N} tau(s)^2/s << L^4.
Thus the total constant error is << N L^22 |C-C0|. The estimates on
C-C0 from AllNoncoprime.md now give (1),(2), since the previously
discarded tail costs N^(1-eta+theta+o(1)). No uniform estimate for
primes in progressions or for individual binary representations was
used.

## 5. A genuine removable union

Take any squarefree W<=R. On gcd(m,n)=1 we have exactly
  1_{gcd(m,W)>1} 1_{gcd(n,W)>1}
   = sum_{d,e|W; d,e>=2; gcd(d,e)=1} mu(d)mu(e) 1_{d|m}1_{e|n}.
The two minus signs cancel. Every surviving pair has de|W and
therefore de<=R. Thus the discrepancy on this whole union obeys
(1),(2), with no multiplicity loss. In particular by the ordinary
PNT one may take W=product_{p<=theta log(N)/2} p for large N.
Combining with AllNoncoprime.md, the full discrepancy may be restricted
to
  gcd(m,n)=1 and (gcd(m,W)=1 or gcd(n,W)=1).
This is an OR, not an AND. It includes the case of one prime cofactor
above the wheel cutoff. The wheel has only logarithmic prime cutoff;
we have not proved the corresponding union over all primes up to R.
Nor does sparseness of the remaining cofactors itself bound their
signed prime-pair discrepancy. That estimate is still open.

