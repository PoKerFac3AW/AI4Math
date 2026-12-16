# Shared four-label completion without a Ramanujan loss

Paper theorem for the same full smooth averaged U×U sum as
AH_NewObservable.NearFull and AH_NewObservable.Shared, after FOUR
Poisson transforms. No AH, RH or prime-pair input. Transferring the
whole scalar to the original prime colours uses high-zero RH as in
NearFull. The bound below removes a whole unequal-mode component,
including its progression zero frequency.

## 1. Range and example

Use NearBC notation n=du, m=ev, h=m−n,
d=pac u₀, e=ra'c' v₀; u,u₀ are k₃,k₄ in either order, and v,v₀
are k₁,k₂ in either order. Choose any fixed subproduct S₀ of the four
ordered labels of e and let R₀ be its complement. Put
x=log_T d, y=log_T e, σ=log_T S₀. Multiply by a fixed smooth log
mask on the ordinary labels, supported with fixed positive slack in

       x+y−1 < σ,                   y+σ < x.                      (A)

Then the entire h≠0 sum on this component is O_J((log T)^−J)
for every fixed J>0. No threshold on n or m is required.
In particular y<1/2 and x<1 follow by combining (A) and σ≤y.
A common example is S₀=r. The method also applies with multiple
small labels in S₀. Do not insert a moving hard cutoff on the
primitive quotient before this calculation.

For instance, use original log scales p=.11,r=.36,
a=.13,c=.645,a'=.025,c'=.020 and k₁=.015,k₂=.870,k₃=.015,k₄=.390.
Here u₀=k₃,v₀=k₁,S₀=r, x=.90,y=.42,σ=.36, log_T n=log_T m=1.29.
At central height the original smooth variables have log scales
.985,.130,.985,.610, and both original products have exponent 2.
The lower Vaughan gates and upper Möbius cutoffs are satisfied with
slack. This is a support example, not a claim of integer solutions
at any prescribed shift. Both the former 3(x+y−1)<y and the former
2(x+y−1)+σ+(y−σ)/2<x fail here.

## 2. Improved shared-factor inequality

Use M,N=RS,A as positive dyadic scales in Shared §1, with r₀≈R,
s≈S,a≈A,w≈M and |coefficients|≤T^o(1). Suppose RS²≤M T^−η
for a fixed η>0. Then

 |Σ_{(w,r₀s)=1} b_{r₀,s,a} α_{r₀,w} e(a w⁻¹/(r₀s))|/(MN)
          ≪_ε T^ε (√(A/S)+A/√(NS)).                              (1)

All sizes are bounded by fixed powers of T. Signs of the phase may
be reversed. Fix r₀, apply Cauchy in w using a smooth nonnegative
majorant ψ(w/M), expand the square, and put
q=r₀s₁s₂, c=a₁s₂−a₂s₁. The two unit conditions become (w,q)=1.
Reduction of the inverse modulo q gives e(c w⁻¹/q) even if the
factors of q are not coprime.

The c=0 tuples number O(AS log(2AS)) by the proportional-pair
count in Shared §1 and cost O(M) each. For c≠0 complete in w.
Every nonzero frequency of

       M/q Σ_b ψ̂(bM/q) Kl(b,c;q)

is negligible in aggregate by q≪M T^−η, rapid decay, and even
|Kl|≤q. At frequency zero use |Kl(0,c;q)|≤gcd(c,q), but NOT
the pointwise replacement by |c|. Instead

   Σ_{s₁,s₂,a₁,a₂:c≠0} gcd(c,q) ≪_ε T^ε A S² (S+A).              (2)

Indeed fix s₁,s₂, put d₀=gcd(s₁,s₂), t_i=s_i/d₀. Expand
gcd(c,q)=d₀ Σ_{b|q/d₀, b|a₁t₂−a₂t₁} φ(b).
For each such b the nonzero difference equals λb with
0<|λ|≪AS/(d₀b). At each λ the number of pairs is O(1+A d₀/S),
since t₁,t₂ are coprime and the solution step is (t₁,t₂).
Using φ(b)≤b and the divisor bound costs O_ε(T^ε(AS+A²d₀))
for the fixed s's. Now Σ gcd(s₁,s₂)≪S²log(2S), proving (2).

Thus the normalized square after Cauchy costs
 T^ε [A/S + A(S+A)/(NS)].
Here q≈NS and the factor M/q has been retained. Since N≥S, (1)
follows. In particular no separate condition A³<N is needed.
The nonzero-frequency estimate is uniform after an arbitrary power
of T loss by choosing enough derivatives of the fixed majorant.

## 3. Applying (1) without discarding the height weight

Work dyadically at t≈Y, T^.8≪Y≪T^1.01, d≈D,e≈E,n≈X and
m≈X. Use the smooth comparable cutoff and K of NearBC §1; all
derivative bounds, including its zero integral to arbitrary precision,
follow from the phase before any use of the size restrictions in
NearBC (A). Noncomparable pairs are rapidly negligible.
Fix a sufficiently small κ>0 relative to all margins. We can restrict
g=gcd(d,e) to g≤T^κ X/Y, since h≠0 is a multiple of g and K has
rapid decay in hY/X. This is a restriction on g at fixed dyadic
scales; it is NOT a cutoff in j=h/g in the progression zero mode.

Apply NearBC (C), whose prefactor is
 (Y/T) w₀(Y/T)/(gMN),   w₀(z)=min(z^12,z^−20),
with M=D/g,N=E/g. For nonzero progression frequency ℓ and j≠0,
group a=|jℓ|≈A≪T^(2κ)DE/(g²Y), with signs separated. The remaining
weight admits smooth Fourier separation as in NearBC §2, since scaled
derivatives cost only powers absorbed by the two Fourier tails.
For R₀≈R*, S₀≈S*, put g_R=gcd(g,R₀), g_S=g/g_R.
Then R≈R*/g_R, S≈S*/g_S, r₀=R₀/g_R, s=S₀/g_S, w=d/g.
The extra condition (r₀,g_S)=1 fixes the gcd assignment exactly.
Only (w,r₀s)=1 couples the two sides after separation. All ordered
label multiplicities are bounded by fixed divisor functions; there
are T^o(1) choices of g_R at fixed g, as in Shared §2.

Here RS²/M ≪ E S*/(D g_S) ≪ T^−η for some fixed η by (A).
Also A/S ≪ T^(2κ)DE/(S* Y) ≪ T^(−η) T/Y upon decreasing η.
Thus (1), including its second term ≤A/S, gives a power saving
after restoring (Y/T) w₀(Y/T), even if A>S at low heights.
Sum over g harmonically and over the logarithmically many dyadic
blocks. No cost from a low-height cut or an artificial x≤.57
constraint remains.

## 4. Progression zero, with both Möbius slots available

For ℓ=0 sum all j≠0. As in NearBC §3, a direct Schwartz estimate
if gY/X≥1 and Poisson including then subtracting j=0 otherwise
give O(1) with bounded scaled derivatives at fixed g, using
∫ K(s,z;…)dz≪_J Y^−J. This leaves the outside g/(DE) and height
weight. We need a Möbius sum with no large forced divisor.

In log coordinates write u_Z=log Z/L for positive quantities.
The first original product gives, on support,
 u_{u₀}+u_{v₀}=x+y−u_m+2(u_Y−1)−(u_{pq}−2)+O(1/L).
Indeed k₁k₂=v v₀ and v=m/e. Consequently
 u_a+u_c ≥ u_X−y−.18−O(1/L)
since u_p≤.15, u_Y≤1.01+O(1/L), δ<.01 and u_{v₀}≥0.
As g≤T^κ X/Y and y<.5,
 u_a+u_c−u_g ≥ u_Y−y−.18−κ−O(1/L) > .10
for large T and small κ. Dyadic blocks with no support can be
dropped before performing the progression Poisson sum.

Fix e and its labels and w₀'=p u₀. Write
 t₀=gcd(w₀',e), e₀=e/t₀, g_a=gcd(a,e₀), g_c=gcd(c,e₀/g_a).
Then g=t₀g_a g_c exactly. For fixed divisors g_a,g_c, put
 a=g_a a₁,c=g_c c₁. The restrictions (a₁,e₀/g_a)=1 and
 (c₁,e₀/(g_a g_c))=1 are separate. Nonzero Möbius factors also
require g_a,g_c individually squarefree and (a₁,g_a)=(c₁,g_c)=1.
Neither g_a nor g_c depends on the free labels after this partition.

At least one of a₁,c₁ has dyadic scale ≥T^.049. Sum that variable
with its actual Möbius coefficient and the stated coprimality by
the uniform restricted PNT of NearBC §3, saving arbitrary logarithms.
For original dyadic sizes A₁,C₁ of a,c, including the g factor,
the cost is ≪_J t₀ A₁ C₁ τ(e)² L^−J. Sum w₀',e with their divisor
multiplicities using (w₀',e)≤Σ_{b|w₀',b|e} b, as in NearBC.
The total cost before division by DE is ≪_J DE L^−J after enlarging
the input log saving. All fixed dyadic and Fourier losses are absorbed.
This proves the full claim, including both signs of height.

