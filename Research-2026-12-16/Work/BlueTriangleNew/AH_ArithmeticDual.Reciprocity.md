# Arithmetic dual VI: one reversible formula for Axes and NearBC

Use AH_ArithmeticDual.Axes (positive height e(kx−lx′), negative by reversing signs), and the same common smooth averaged U of AH_NewObservable.NearFull. This note fixes algebraic compatibility, including hard cuts. It does not claim an independent second cancellation.

## 1. Exact synthesis on each progression

Fix all outer labels and first frequencies k,l>0, set g=(kB,lA), M=kB/g, N=lA/g and Nd≡1 mod M. Let P(y,y′) denote the exact smooth integral after x,x′ Poisson, before transforming y,y′, extended by zero on nonpositive real variables. At fixed parameters P is smooth compactly supported. Define

    P̃(j,j′)=∫∫P(y,y′)e(jy−j′y′)dy dy′,
    ψ(h,v)=M⁻¹∫P(y,(Ny+h)/M)e(−vy/M)dy,
    Q(ξ,v)=P̃((Nξ−v)/M,ξ).

Direct change h=My′−Ny gives the exact Fourier pair

    Q(ξ,v)=∫ψ(h,v)e(−ξh/M)dh,
    ψ(h,v)=M⁻¹∫Q(ξ,v)e(ξh/M)dξ.

For each integer v,

    Σ_{j′≡dv mod M} Q(j′,v) = Σ_{h∈ℤ} e(−dvh/M) ψ(h,v).           (1)

There is no asymptotic in (1). The left has j=(Nj′−v)/M and the four-frequency labels

    n=gN j′,   m=gM j,   m−n=−g v.

Thus the NearBC choice d_BC=gN, e_BC=gM, u_BC=j′, v_BC=j has shift j_BC=−v and progression Fourier index l_BC=−h in the convention e(−l_BC ξ/M). Nonzero modes are exchanged, not independent. Formula (1) remains exact before any dyadic truncation. If a second smooth localization to z₂,z₄ near 1 is desired, first replace P̃ by the corresponding localized Fourier integral, and define ψ by inverse transform. Do not silently assert equality termwise for different localizations. At the level of a full sum over signed integer dual indices, their complementary nonstationary parts satisfy the absolute estimates of FullEquality §2.

## 2. Projectors, hard edges and the double zero

For fixed labels set S=Σ_{h,v} e(−dvh/M)ψ(h,v), H=Σ_v ψ(0,v), V=Σ_h ψ(h,0) and Z=ψ(0,0). Here H and V name the contributions on h=0 and v=0 respectively. Then

    S=Σ_{h v≠0}e(−dvh/M)ψ(h,v)+H+V−Z,
    V=Σ_{j′≡0 mod M}Q(j′,0),   Z=M⁻¹∫Q(ξ,0)dξ.                  (2)

In particular a continuous zero coefficient is not the discrete equality. If dropping m=n first, the retained h=0 contribution is H−Z, not H. Summing over labels after imposing one common smooth profile preserves these identities. Hard restrictions on g change the arithmetic average and are not automatically covered by signed Euler estimates.

For a bounded integer selector r_v(j′), including indicator cutoffs in min(n,m), write a lifted function R_v(ξ) equal to r_v(j′) at the integers. For example use Σ_j r_v(j) κ(ξ−j), κ smooth compactly supported in (−1/3,1/3), κ(0)=1. Then Q_R=R_v Q is Schwartz in ξ at each v. The exact right side of (1) is obtained with

    ψ_R(h,v)= M⁻¹∫R_v(ξ) Q(ξ,v)e(ξh/M)dξ.                        (3)

For a finite selector and the compact bump lift this equals convolution of ψ with M⁻¹ κ̂(−h/M) Σ_j r_v(j)e(jh/M) in the real h coordinate. Infinite cutoffs can be taken by exhaustion using Schwartz decay. A different lift with identical samples gives the same full progression sum but can change its individual h=0 contribution. A sharp step function used directly under Fourier inversion may give half endpoint mass; the smooth interpolation avoids that error. A selector depending only on m−n is constant on a progression, hence no mixing arises in that special case. A selector in min(n,m) is not.

Consequently there are two legitimate strategies: add complete estimates on a partition made *before* either transform, or keep the convolution (3) after a four-frequency cut. One cannot apply an estimate for a complete axis to a hard-selected subaxis without justification.

## 3. The averaged Vaughan choice

The χ(u_a)ℓ(u_{ax}) identity of EulerAppendix and the joint-probability formula χ(u_a)−χ(u_{ax}) at integer x≥1 are each valid globally, but applying a mask in a before summation can distinguish them. For ax=m>1 the unmasked difference vanishes by Σ_{a|m}μ(a)=0 and by χ(u_a)=1 throughout any region where ℓ(u_m)≠1. At m=1 the two expressions vanish exactly. All masks in the same use of (1)–(3) must start with the identical choice. The proof of (1) requires no differentiation of μ labels. The joint-probability formula on positive integers can be continued smoothly to slightly negative log coordinates by the literal difference, not by its positive part; the chosen interpolation is part of any modal statement.

