# A true-weight rank obstruction in the EE residual

Companion to lane1/DeltaFirstMerged.md §§4–7; paper result under RH, not a Lean proof. No random sequence is used. The point is to test separation **after** summation over the common divisor a, with the original two Haar signs. It does not rule out a useful expansion of rank three or larger, nor does it say that the total residual is large.

## Audit of §5

The squarefree count uses ∑_{d≥1} min(1,Z/(b d²)) ≪ √(Z/b) even when Z/b<1, so R₀(w) really suffices in the density error. With α<β<1/2 and 1<γ<β/α, the positive δ=β−αγ is available after extracting the large-divisor indicator. The Euler factors of R₀²/a^(2−2β) give a convergent product. Also the excess of each local F₀(p)² over 1 is O_δ(p^(−δ)), so the claimed bounded mean follows by expanding on squarefree divisors. In the physical gcd version apply this divisor majorant at B and C, not B/g and C/g, and use submultiplicativity: the cost at g is F₀(g)². The multiplicity 2h and the two-sided degree 1+4h/g then give the stated sum; γ>1 yields O(h/H₀) below H₀≥1. No extra logarithm is needed. We use that version, not an addition of the two overlapping cuts.

## 1. Exact residual on a genuine interior rectangle

Let θ=U/N→1 from below (θ=1 also works). Retain the top square and guards of DeltaFirstEE. Take M=N and any dyadic h with h=o(N) and h/(√N log²N)→∞, for example h of order N^(3/4). Assume the endpoint clip Y≤0.40N, Y≥2h; the same computation holds after any average of such clips. If a specific outer choice of scales excludes this h or clip, this is a test of the stated square estimate over its displayed parameters, not a claim about those excluded scales.

Use b=c=1 in B=bu, C=cv, thus u=B and v=C. Restrict B,C to odd, squarefree, mutually coprime values near

  B₀=27N/50,   C₀=23N/50−h/2.

Then g=gcd(B,C)=1, k=1, and for every fixed 0<α<1/2 the pair survives g(N²/(uv))^α<h/(1+log N). Write x=log(N/B), y=log(N/(2C))/2. The only s in (N/(2B),U/B] is 1; the only t in (N/(2C),U/C] is 2. Since BC is odd, (2,BC)=1. Put

  I=∫_{1/2}^θ log(1/t) dt/t,
  ρ(w)=ζ(2)^(-1) ∏_{p|w} p/(p+1),
  Cθ=I² ζ(2)^(-2) ∏_p(1−1/(p+1)²).

The full common-divisor EE weight, excluding μ(B)μ(C), is exactly

  J(B,C)=x y − I ρ(BC)(x+2y/3) + Cθ ∏_{p|BC} p/(p+2).                  (A)

Indeed LL=xy, the density against t=2 is Iρ(2BC)=2Iρ(BC)/3, the density against s=1 is Iρ(BC), and DD is the complete Euler product. This calculation retains all a, including a>N/u or N/v. In particular the formula would generally be wrong if only a=1 were kept.

## 2. Separation fails even with the actual offset weights

Take row types r=1,3,5 and column types s=1,7,11. Within each choose B=rP,C=sQ with P,Q primes, |B−B₀|,|C−C₀|≤ε h, 0<ε<1/20. For each fixed ε and sufficiently large N there are ≫_ε h/log N choices of each type by the RH prime number theorem θ_prime(t)=t+O(√t log²t); see Schoenfeld, Mathematics of Computation 30 (1976), https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1976_v030_n134/2005976.pdf . Alternatively use the classical RH estimate for ψ and the elementary O(√t) cost of higher powers. The six limiting prime centers 0.54/r and 0.46/s are distinct, so all the displayed coprimality conditions hold on the **whole Cartesian product**. The signs μ(rP)=−μ(r), μ(sQ)=−μ(s) are constant within each type.

For every such pair, d+d′=N−B−C lies between (1/2−2ε)h and (1/2+2ε)h. Every possible nonnegative d,d′ is below h, so both genuine Haar signs are positive. The position i=B+d is always within the required clip. There are precisely N−B−C+1 choices. At M=N−h,N−2h the same pair contributes zero, as B+C>N−h. Thus the other two shifts cannot annihilate this restricted contribution.

Let x₀=log(50/27), y₀=log(25/23)/2, I₀=log²2/2 and define R_j(t)=∏_{p|t}p/(p+j), so R_j(1)=1. On each of the nine rectangles the weight (A) converges uniformly to

  A_rs = x₀ y₀ − I₀ ζ(2)^(-1)(x₀+2y₀/3) R₁(r)R₁(s) + C₁ R₂(r)R₂(s).

This 3×3 matrix has rank three. All three diagonal coefficients in its displayed decomposition are nonzero. Each matrix with columns (1,R₁,R₂) on {1,p,q} for two distinct primes has determinant
  2(q−p)/((p+1)(q+1)(p+2)(q+2))
up to sign, by subtracting the row at 1 from the other two. Hence the rank remains three after multiplication by the row and column Möbius signs. The matrix formed by selecting one pair of primes per row and column and including the multiplicity (N−B−C+1)/h differs from half this signed limit by O(ε)+o(1), uniformly. Choose ε sufficiently small once and for all by continuity of the determinant. The minor is bounded away from zero. This also precludes uniform o(1) entrywise approximations of normalized weights by a sum of only two separated products, even if their factors depend on N or are complex. Multiplication by a **single** linear additive phase e(λ(B+C)) cannot change rank, as it is a row factor times a column factor.

## 3. What a triangle inequality would lose

At least one fixed type (r,s) has nonzero A_rs. On its entire rectangle J is eventually bounded away from zero with constant sign. The original Möbius signs and Haar signs are also constant there. Hence this one b=c=k=1 subrectangle of EE contributes in modulus

  ≫_ε h³/(log N)²

before the 1/h normalization, larger than N h log N in the stated range. This rules out an argument summing absolute values of all such separately selected signed rectangles or arbitrary isolated cofactor subfamilies at that target cost. The test uses a prime-type restriction; it does **not** prove a lower bound on a full unfiltered dyadic block. Cancellations with other cofactor terms, prime types or the rest of the B,C domain remain available and essential. This obstruction is for the EE residual, not a disproof of the triangle estimate.

## 4. Stronger version: all cofactors, all three shifts, all scales

This version is separate from §§1–3. Combine **all** b|B,c|C as in the last part of DeltaFirstMerged.md, with the physical gcd cut. Use its notation H for the largest dyadic scale and assume H=o(N), H/(√N log²N)→∞ and X+lJ=o(N). Use instead

  B₀=27N/50, C₀=23N/50−3H/8,
  r∈{1,3,7}, s∈{1,5,11}, B=rP, C=sQ, |B−B₀|,|C−C₀|≤εH,

with sufficiently small fixed ε>0, for example ≤1/32 before the final continuity restriction. Again all six limiting centers are distinct, and every Cartesian pair is coprime and squarefree. The condition H/(√N log²N)→∞ is used only to produce the required primes in these intervals with the stated multiplicities. There are ≫_ε H/log N choices of each type.

Write n=N−B−C. Then H/4≤n≤H/2. The exact normalized coefficient after merging the Haar offsets, three shifts and dyadic scales is 1−11(n+1)/(12H), by (13) of DeltaFirstMerged. For clarity, multiplying the shift polynomial by (1−x)^4 gives 11−36x+36x²−4x³−9x⁴+2x⁶. The sum of the dilates divided by h, below degree H, is 22−11/H−36x+18x²−4x³. Dividing by 12(1−x)² yields (13) at the indicated n. The clip is inactive since B,C are interior and X+lJ=o(N). At most five h contribute, all h>H/24, so the sum of the absolute normalized coefficients is bounded. These checks also confirm §7 of that note.

For b|B, c|C having b|r and c|s, g=1 and N²/(uv)=O(1), hence **every** such term is retained at every contributing h. Any other cofactor has b≥P or c≥Q and is either removed or bounded by O(N^(−1/4)) by §5 with β=1/4 in the unrestricted absolute a-sum (R₀(BC) is bounded because BC has at most four prime factors). There are at most 16 cofactor pairs. Thus after merging they contribute o(1) uniformly. In fact for the actual cut the same conclusion follows directly from this unrestricted bound. We do not drop any part of the a sum in computing the other terms.

The remaining finite matrix is as follows. Let
  w=(r/b)(s/c), Y=50b/27, Z=50c/23.
For V=Y,Z put
  L_V(i)=log(V/i)/i if V/2<i≤V, i squarefree and (i,w)=1, and 0 otherwise.
Neither endpoint is an integer for the b,c under consideration. The factors P,Q exceed every active i, so the coprimality tests with P,Q are automatic. By LL−DL−LD+DD, the limiting coefficient for (b,c), stripping μ(u)μ(v), is
  J_bc = ∑_{(i,j)=1} L_Y(i)L_Z(j)
       − I₀ ζ(2)^(−1) ∑_i (L_Y(i)+L_Z(i)) R₁(wi)
       + C₁ R₂(w).
Indeed for the mixed term against i the density factor is ρ(uvi); R₁(PQ)→1 and R₂(PQ)→1. These limits are uniform over the selected prime rectangles. As B,C are squarefree, μ(u)μ(v)=μ(B)μ(C)μ(b)μ(c).

Consequently the center matrix after removing the multiplicative signs and the common limiting offset scalar 1−11·3/96 is
  T_rs=∑_{b|r,c|s} μ(b)μ(c) J_bc.
The accompanying EEcert.py is a directed integer interval certificate that

  −0.000015701 ≤ det T ≤ −0.000012499,      T₁₁ < −0.04.

Reproduce with Python 3: python EEcert.py. All operations use integer enclosing intervals with denominator 10^16. For the two Euler products in ζ(2)^(−1) and C₁ the missing part above 2000 lies in [1−1/2000,1], by the sum of 1/n². The logarithms have inputs in [1,2]; for t=(x−1)/(x+1)≤1/3 the expansion of 2 atanh t through t^39 has remaining term between 0 and 3t^41. No floating-point threshold decisions occur. These are bounds for the limiting matrix, not a finite sample substituted for a proof.

For any one choice from each prime type the matrix of actual normalized merged coefficients is this fixed scalar times T up to row/column signs and entrywise errors O(ε)+o(1). Its determinant stays bounded away from zero for sufficiently small fixed ε. No rank-two separated approximation with uniform o(1) error can match the actual residual even after all cofactor terms are restored. The same minor survives multiplication by any single phase exp(2πiλ(B+C)) in the physical variables. This statement concerns B,C **after** cofactor summation; it is not a claim that every pre-summation factorization is impossible.

Moreover on the r=s=1 prime-prime rectangle, both Möbius signs are negative, their product positive, and the merged coefficient is uniformly negative. Thus even its **signed** sum has magnitude ≫_ε H²/log²N, which exceeds N log²N in the stated regime. A proof taking the absolute value of this specially selected rectangle after all shifts and scales have been merged must fail at the target budget. Outside that rectangle many opposite signs remain; no lower bound on the entire sum is claimed.
