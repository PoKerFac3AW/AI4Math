# Fixed-j signed rational cluster reduction

Paper proof, using ordinary RH only for the genuine psi prefix estimate
already checked by BlueTruePrefix.prefix_estimate. No PCC, GUE, GRH or
random-phase assumption. This is a sufficient route to the sharp
triangle, not a proof of the remaining cluster bound or of Central.
It preserves the original j and every sharp interior integer window.
The notation differs slightly from FixedWindowMobius.md.

## Statement

Let X=2^j be sufficiently large, L=ceil(log(2X)), M=8X, Q=sqrt(X L),
and e(v)=exp(2 pi i v). All shifts h below are dyadic, 1<=h<X.
For a finitely supported sequence g on positive integers, put
  P_g(alpha)=sum_n g(n)e(-n alpha).
Let U_s be the probability mass uniform on {0,...,s-1}. Define
  chi = 1_{[X/4,2X]} * U_{X/8} * U_{floor(X/(16L))}^{*L}
with additive convolution on integers. Set K=P_chi. For q<=3X put
  b_q = mu(q)/q sum_{k<=3X/q,(k,q)=1} mu(k)/k log(3X/(qk)).
For 1<=r<=M/2 write alpha=r/M, and set
  Z(r)= sum_{Q<q<=3X} b_q sum_{1<=a<q,(a,q)=1,
                    ||a/q-alpha|| <= 2^20 L/X} K(alpha-a/q).
Here ||.|| is distance to the nearest integer. The constant 2^20 is
deliberately generous; it does not depend on X. The restriction q
squarefree is automatic, and no absolute values occur inside Z.

It suffices to prove the single, fixed-j estimate
  sum_{L^2 < r < M/L^2} |Z(r)|^2 / r << X L^2.                 (R)

Neither the model coefficients b_q nor the cutoff are asymptotic
substitutes. The phase of K matters. The proof also shows (R) is
equivalent up to absolute constants and additive O(X L^2) to a bound
on the full tapered physical-window budget in (1) below, under RH.

## 1. Taper and exact norm

The support of chi lies in [X/4,3X], it is 1 on [X/2,2X], takes
values in [0,1], and its consecutive differences are bounded by 16/X:
convolve first with U_{X/8}, then average. If ||u||>2^20 L/X,
  |K(u)| <= 2X min(1,1/(2 floor(X/(16L)) ||u||))^L << X^(-9).
Indeed floor(X/(16L))>=X/(32L) eventually and log(2^16)>11.

Use f(n)=chi(n)(Lambda(n)-1) on Z/MZ, extending by zero on the
unused residues. For U_h(g)(i)=sum_{0<=v<h}g(i-v), put
  A(g)=sum_h (Xh)^(-1) sum_{i mod M} |U_h(g)(i)|^2.            (1)
On X<=i<2X this window for f is exactly the sharp centered psi
increment, so short(j)<=A(f). No wrap affects the used windows.
Write D_h(u)=sum_{0<=v<h}e(-vu) and H(u)=sum_h |D_h(u)|^2/h.
Parseval gives
  A(g)=sum_{r mod M}|P_g(r/M)|^2 H(r/M)/(MX).
Represent frequencies by -M/2<r<=M/2. Uniformly,
  H(r/M) asymp M/(1+|r|).
For the upper bound sum min(h,1/(4h||u||^2)) geometrically,
or sum h at zero. At a nonzero frequency use h the largest dyadic
<=min(X/2,1/(2||u||)); then |D_h|>=2h/pi. The same argument
restricted to h<=L^2 suffices if |r|>=M/L^2. The real-valued f
has equal squared moduli at opposite frequencies.

## 2. The very low and very high frequencies are paid for

Let E(n)=psi(n)-n on nonnegative integers, extended by 0 for n<0.
The compiled prefix theorem at scale 2X gives sum_{0<=n<4X}E(n)^2
<< X^2. With Delta backward difference, f=Delta(chi E)-g,
where g(n)=(chi(n)-chi(n-1)) E(n-1). Thus sum |g(n)|^2 << 1
and sum |chi(n) E(n)|^2 << X^2. For |r|<=L^2 use
  |1-e(-r/M)|^2 H(r/M) << L^2/M,
  H(r/M) << M.
By Parseval their total contribution to A(f) is O(L^2), including
the exact DC. No amplitude estimate for a truncated Mobius mean
has been used.

For |r|>=M/L^2 bound H by a constant times its h<=L^2 part as above.
For each such h,
  sum_i |U_h(f)(i)|^2 << X h (log X+h).
Indeed chi<=1, so the square is at most twice the square of the
uncentered Lambda sum plus 2h^2 on O(X) indices. The diagonal
costs O(X h log X) by Chebyshev, and each shifted pair with gap
1<=k<h occurs at most h times. All n in the support are covered
by the dyadic blocks starting X/4,X/2,X,2X. Apply the unconditional
compiled BlueShiftSieve.average on each (h<=X/4 eventually).
Summing (log X+h) over dyadic h<=L^2 costs O(L^2).

## 3. Small rational denominators on the complete frequency axis

Exactly as in section 2 of FixedWindowMobius.md, use R=3X and
  Lambda(n)-1 = b_1 - 1
      + sum_{2<=q<=3X} b_q sum_{1<=a<q,(a,q)=1} e(an/q)
on the whole support (n>1). This time the truncation is on q,
not on the original divisor d, so ALL multiples kq<=3X are retained
in the coefficient of each selected reduced fraction. In particular
|b_q|<<1/phi(q), sum_{q<=Y}(q/phi(q))^2<<Y, and b_1=O(1).

Let V be the unweighted sum with 2<=q<=Q. We claim A(chi V)<<L^2.
For each i write by finite Abel summation
  U_h(chi V)(i)=chi(i-h+1) U_h(V)(i)
     + sum_{1<=k<h} (chi(i-k+1)-chi(i-k)) U_k(V)(i).
Here evaluate V on integers, not as a periodic function mod M;
for i in [0,M-1] the equality remains exact since chi vanishes
for negative indices and on the last X residues. For any selection
of denominators <=Y let V' denote its trigonometric polynomial.
For each k<=h the additive large sieve on i in [0,M-1] gives
  sum_i |U_k(V')(i)|^2
    << (X+Y^2) sum_{q selected} |b_q|^2
          sum_{1<=a<q} min(h,q/min(a,q-a))^2.
The bound is independent of k, and remains true for U_h(chi V')
by the preceding Abel identity and the triangle inequality in l2
since 1+16h/X <=17. The proof of the large sieve is in the
companion note. Divide by Xh and sum dyadically using
  sum_h min(h,q/min(a,q-a))^2/h << q/min(a,q-a).
For all q<=sqrt X this costs O(L^2) together; for each later
dyadic denominator interval (Y/2,Y] cost O((Y^2/X)L). Add the
square roots on these later intervals to get O(Q sqrt(L/X))=O(L)
in norm. This proves the claim including all taper effects.

## 4. Surviving signed clusters

For L^2<r<M/L^2 the b_1-1 term is negligible by the bound on K,
since eventually L^2/M > 2^20 L/X. Likewise discarding all
nonresonant fractions costs O(X^(-7)) pointwise even with the
crude O(X^2) count and |b_q|=O(1). Hence on this range,
  P_f(r/M)=P_{chi V}(r/M)+Z(r)+O(X^(-7)).
The comparisons for A(f) and (R) follow by the two triangle
inequalities in weighted l2 and sections 1-3. In particular (R)
implies short(j)<<L^2, sufficient by BlueUniformShort.triangle_log
after absorbing finitely many small j.

Remaining issue: a band of width O(log X/X) can still contain
many large-denominator fractions. The large sieve used above
cannot simply be repeated with Q=3X. A signed estimate for those
overlaps, or another genuine arithmetic input, is still required.
