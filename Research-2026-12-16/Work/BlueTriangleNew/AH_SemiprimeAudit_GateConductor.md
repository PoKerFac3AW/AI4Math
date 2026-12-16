# The actual p-divisible conductors on the Nyquist 2-axis

Read AH_SpectralGate and AH_SemiprimeAudit_Unconditional. Use the fixed unit six-uniform spline f supported on [.20,.30], centred at .25. Take the actual prime witness log p G_ε(u_p), u_p=log p/log T, L=log T. Keep Λ(d) log d and w,ŵ and the common d≤T³ of ShortBias. Use C=C_hi of Gate (zero below 2−ε/2, one from 2−ε/4 upwards), or
   C=C_mid=C_hi · B((u_d−2)/ε)
in the test, with smooth 0≤B≤1 equal to one up to 0 and zero from 1 onward. Use 0<ε<.004 and the order T→∞ then ε↓0. No unsmoothed one-sided 2-axis is meant.

## 1. The independent principal calculation

Let S(C) be the real finite sum of Long with f, G_ε and d weight C(u_d). Reversing the entire comb gives Long (2) with these weights. The same Taylor-free identity applies at the common cutoff because the full d comb is retained before splitting it. In the physical sum m≥1 and w(md/(TH))≠0, H=hp, force

   d≤2T^2.30,  H≥T^(1−ε/2)/2,  p≥T^(.70−ε/2)/2,  m≤2H T^(−1+ε/2).

So d can be cut off smoothly above 2.35 in log scale and p below .69. In particular h is squarefree by μ, p∤h, and H is squarefree. Group by H; p is determined as the unique prime factor of H larger than T^.69. The d nonunits are negligible by Unconditional §1 (R/D≤O(T^(1.30−2+ε/2)), R the dyadic H scale, D the d scale). On the units split the additive twist e(md/H) into characters of conductor q|H as in that note. Denote the normalized real contributions by S_q(C), summation over H restricted by the indicated divisibility of its conductor understood.

The principal term has the **unconditional** formula

   S₁(C)= −∫ f(b) G_ε(y) (1+b+y) C(1+b+y) dy db + o_ε(1).             (1)

Indeed ordinary PNT suffices after Ramanujan averaging, since ∑_{m≈M}|c_H(m)|≪Mτ(H), and the aggregate loss ∑_{H≍R}τ(H)/φ(H) is polylogarithmic by ordinary divisor estimates. Long (4)–(6) have no size restriction on H after this step. Equivalently open h=ab, use m=an or apn, and contract μ(a)μ²(b)1_{(a,b)=1}/φ(ab) as minus the first derivative at u_a=0. One can keep a fixed smooth p cutoff one above .695 and zero below .69. The contribution where 1+b+y<2−ε/2 vanishes, so this cutoff does not affect (1). Integration by parts in b in Long (1) has no f(0) term, and A(b)=(1+b)C(1+b) vanishes on supp f. This proves (1). Thus the successive value is 0 for C_mid and −∫ f(b)(2b+b²/2)db for C_hi. In particular the principal contribution above the axis cannot simply be neglected.

## 2. Nonprincipal q without p

Unconditionally the whole signed sum for q>1, q|h, is o_ε(1). To see this write H=qb, q≈K≤T^.30 and m=tn with t|b. In Unconditional (2) the restrictions on H, q, and whether p divides q are outside the leaf sums; the factor 1_{p∤q} can be retained on each character coefficient before taking absolute values of the separated leaf products. Only K, not R, has to be small. More explicitly, the coefficient is ≪L^C √K/(R Z), where Z=DN≍TR/t≫TK and N=M/t, M the m scale. For K≤L^B apply Siegel–Walfisz as there. For larger K choose the long leaf threshold Y=T^.8 rather than R√T in Unconditional §2. With the identical order-16 convolution, the long-leaf estimate becomes ≪L^C K²/Y, and the two-group estimate

   ≪ L^C [1/K+(K²/T)^(1/3)+Y/T+K²/T]^(1/2).

These are negligible for sufficiently large fixed B after all dyadic sums. In particular no T^.30 factor is paid again for h after summing b≈R/K, and the original m need not occupy a full residue system. These are estimates for the normalized sums, not for individual character values.

## 3. What a half-grid contradiction must test

Only now impose ordinary RH and strong AH. Gate §2 applies also to C_mid: the reflected centre is unchanged as C_mid(2)=1, the negative arm has length O(ε), and the positive arm has no matching integers. Therefore for BOTH tests S(C) has successive value −2. The same holds with the full gated Λ witness, since on these supports the upper g argument of Gate removes its proper powers in normalized mean square at fixed ε. Conversely the **ungated** Λ sum at each such C is o(1) by Complete §1: with H=h, all retained m≥1 miss the support. Consequently the contribution of the omitted gate 1−G_ε for the full Λ witness is +2, not −2. This last subtraction is not used to estimate the character sum in §§1–2.

In the prime version, let R_p(C) denote the total real contribution of all primitive conductors q=p s with s|h, including s=1. Sections 1–2 then force the successive limits

   R_p(C_mid) → −2,
   R_p(C_hi)  → −2 + ∫ f(b)(2b+b²/2) db.

Here and above successive values mean lim_{ε↓0} limsup_T of the absolute deviation is zero. For the portion C_hi−C_mid the p-divisible conductors must thus compensate the principal term with positive sign. There is no independent bound here on the p-divisible conductors themselves. The location at p|q concerns the gated physical decomposition, not a conductor decomposition of its complement.

