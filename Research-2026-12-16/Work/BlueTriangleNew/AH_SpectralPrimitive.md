# Primitive near modes beyond the raw-height cutoff

Paper result, unconditionally for the full smooth U×U expansion of
AH_NewObservable.NearFull.md (B93C4C96), with exactly the common
Poisson extension in AH_ArithmeticDual.FullEquality.md (3996BD46).
Transferring the WHOLE scalar product to the original two prime colours
uses the high-zero RH assumption of NearFull; no such assumption enters
the estimate of the selected U×U modes. All constants may depend on the
fixed smooth profiles and δ; first let T grow with δ fixed.

## 1. New range

Use n=pac k₃k₄, m=ra'c' k₁k₂ as in NearFull. For n≠m put
g=gcd(n,m), v=n/g, w=m/g, j=w−v. In the retained Poisson sum:

* All modes with min(v,w)≤N₀ cost O(N₀/(T L²)+T^(-1/2)).
* All modes with 0<|j|≤H₀ cost O(H₀/L+T^(-1/2)) for 1≤H₀≤L.
* The union costs the sum of these bounds. They hold after inserting
  any scalar of modulus at most one depending only on the integers n,m.

In particular N₀=T L^(3/2), H₀=√L remove both sets at O(L^(-1/2)).
Neither n nor m is required to be below this size. For example a block
n,m≈T^1.6 and g≥T^.6 is covered, even though the raw shift can be of
order T^.6. The statement refers to the variables after Poisson, not
to common factors of the original semiprimes. It does not touch equality
or control all supercritical coprime pairs.

## 2. Gcd extraction before summing the folded coefficient majorants

Refer to AH_NewObservable.Near.md (21AC0116), §2 (I) and §3. The
retained indices satisfy n,m≤T^5. At Fourier parameter ξ put D=2+|ξ|,
Z=T^(c₀/D²). Use precisely its nonnegative majorants

 b(n)=∏_{3≤ℓ≤Z, ℓ|n} b_ℓ,     0≤b_ℓ=C₀D² log ℓ/L≤1,
 R(n)=∏_{ℓ>Z, ℓ^k∥n}(k+1)^3,      J(n)=b(n)R(n).

All ℓ here are prime. For both colours, after summing all factorizations
with the same n or m, |U_ξ(n)|,|U'_ξ(n)| ≪ J(n). We use this only for
the original n,m in their allowed ranges, not for the reduced labels.
The multiplicative function R is submultiplicative, since
1+i+k≤(1+i)(1+k). For gcd(v,w)=1,

 b(gv)b(gw) ≤ b(g)b(v)b(w).

Indeed if ℓ|g then the left exponent of b_ℓ is 2, and the right
exponent is 1 or 2, never 3. If ℓ does not divide g the exponents
match. In particular one may keep a full small-prime sieve weight on
each reduced argument, even when g shares a prime with one of them.
It follows that

 Σ_{g≤T^5} |U_ξ(gv) U'_ξ(gw)|/g ≪ D^C J(v)J(w),                (1)

where indices outside the retained n,m range on the left are understood
as zero. In fact the remaining cost in (1) is bounded by

 Σ_{g≤T^5} b(g)R(g)^2/g
 ≤ 2 ∏_{3≤ℓ≤Z}(1+b_ℓ/(ℓ−1))
     ∏_{Z<ℓ≤T^5}(1+64/ℓ+O(1/ℓ²)) ≪ D^C.

If 2>Z it is already included in the second product; the extra 2 is
harmless. The first product is bounded since Σ_{ℓ≤Z} log ℓ/ℓ≪log Z
for Z≥3. For the second, Mertens gives a constant times
((1+5L)/(1+log Z))^64 ≪ D^128, also when Z<2. This step would lose
logarithms if the residual b(g) were omitted.

## 3. Summing the reduced shifts

In (I), (nm)^(-1/2)=g^(-1)(vw)^(-1/2) and log(m/n)=log(w/v).
The height and oscillatory factors are therefore independent of g after
the upper bound in (I). Drop noncomparable pairs by arbitrary integrations
by parts there. When v,w are comparable and min(v,w)<T^.09, a nonzero
integer shift implies Y|log(w/v)|≫T^.71 since Y≥T^.8 up to fixed
constants. This costs arbitrarily little by (I) and crude polynomial
bounds on all coefficients and counts.

For the remainder take X≤v<2X, v/2≤w≤2v, |j|≈H≥1. The proof in Near §3
of (II) actually proves

 Σ_{X≤v<2X, v/2≤w≤2v, 0<|w−v|≤2H} J(v)J(w) ≪ D^C X H/L².       (2)

Indeed its large-divisor packing and the randomized two-class sieve
start with J itself and do not require that the reduced v,w contain a
designated short prime. One may drop coprimality AFTER (1), and the
auxiliary gcd of the packed divisors still cancels by the same shift
average. If 2H>4X the range is capped at 4X. The lower dyadic endpoint
X≥T^.09/2 is sufficient for the same choice of c₀.

Combining (1), (2), (I) and integrating ξ with enough fixed decay gives

 ≪ (Y/T) min((Y/T)^12,(Y/T)^(-20)) H/L² (1+YH/X)^(-3).

Summing dyadic H gives O(X/Y) in place of the last H-dependent factor,
or O(H₀) for the restricted shifts. Sum Y geometrically, then sum X≤2N₀
geometrically in the first case, or O(L) blocks in the second. This
proves the claims. Constants are not claimed uniform as δ shrinks.

After combining with the full equality bound δC+O(δ²) in the stated
order of limits, the remaining large modes must have **both**
min(n,m)/gcd(n,m)>T L^(3/2) and |m−n|/gcd(n,m)>√L. There is no estimate
here for that remaining signed sum.

