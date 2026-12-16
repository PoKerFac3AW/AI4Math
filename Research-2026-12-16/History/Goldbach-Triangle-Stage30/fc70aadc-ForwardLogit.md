# Forward ratio: complete logit inversion and the coherent radial remainder

Paper calculation. Use EulerModulus, EulerOrientation and EulerNonlinear
in lane4. Write L=1+log K, Y=√K, T=K/L², take w real even smooth,
supported on [−1,1] and identically one near zero. On Y<x≤2K let
 dM(x)=∑_{p>Y, j≥1} log p δ_{p^j}(dx)−dx.
Take any real measures dA,dC dominated in total variation by |dM| there.
This allows distinct cutoffs, including hard edges and the near intervals
[K/L²,2K]. Put B_A(t)=∫ x^{−it} dA(x)/(x log x) and likewise for C.
These are the **forward** branches, not real cosines. Set
 W(t,s)=∂_a∂_c [K^{a+c} Γ(a)Γ(c)/Γ(1+a+c)] at a=1+it,c=1+is.
Use a total-height window in the following statement:
 R(A,C)=(2π)^{-2} ∫∫ w((t+s)/T) B_A(t)B_C(s) W(t,s) dt ds.

## 1. Fixed total height: no loss in the angular variable

Let u=t+s, v=log(K/(x+y)), D_u(v)=exp((2+iu)v)/(2+iu), and
D^{[j]}=(−i∂_u)^j D. Exactly
 R(A,C)=∫∫ dA(x)dC(y) (2π)^{-1} ∫ w(u/T)
   [D + (1/log x+1/log y)D^{[1]} + D^{[2]}/(log x log y)] du.             (1)

Indeed let a=α+it, c=γ+i(u−t) with α,γ near 1. For fixed real u,
 (2π)^{-1}∫ (x/y)^{−it} Γ(a)Γ(c)/Γ(a+c) dt
     = (x/(x+y))^α (y/(x+y))^{γ+iu}.
This is ordinary Fourier inversion in r=log(z/(1−z)) of the beta
integral on 0<z<1: its density in dr is z^α(1−z)^{γ+iu}, evaluated
at r=log(x/y). The function and its derivatives decay exponentially
at either end. Multiplication by y^{−iu} K^{a+c}/(a+c) gives
 x^α y^γ exp((α+γ+iu)v)/(α+γ+iu).
Differentiate in α and γ, THEN divide by xy log x log y and evaluate
at α=γ=1. This gives (1), with no derivative applied to either input.
For fixed K and |u|≤T the absolute tails for |t|>2T+2 have exponential
decay by Stirling, also after both derivatives. All interchanges follow.
In particular t ranges over the whole line. Replacing it by [0,u]
for u>0, or inserting separate t,s windows, is NOT this identity.

## 2. The full derivative error costs at most O(L³) under RH

In (1) integrate the last two terms by parts in u. This puts
i w'(u/T)/T and −w''(u/T)/T² on D respectively; there are no endpoint
terms. Both derivatives of w vanish near zero. By u=Tz and repeated
integration by parts in z, for j=1,2 and any fixed D₀>0,
 |(2π)^{-1} ∫ T^{−j} w^{(j)}(u/T) D_u(v) du|
    ≪_{D₀,w} T^{−j} (K/(x+y))² (1+T|v|)^{−D₀}.                          (2)
There is no logarithmic loss: T/(2+iTz) has uniformly bounded
derivatives where the derivatives of w are supported.

On K/2≤x+y≤2K the square factor is bounded and |v|≍|x+y−K|/K.
For 0≤h≤K/5, EulerModulus (6) under RH gives
 ∫_{|x+y−K|≤h}|dA||dC| ≪ K(h+L²).
Thus dyadic strips starting at h=K/T=L² show that the integral of
the spatial factor in (2) is O(KL²), with D₀=8. On the rest, including
any fixed distance in relative units from K, use total mass O(K²),
square factor O(K) from x,y>Y, and T^{-8}. Since log x,log y≫L, we get
 R(A,C)= (2π)^{-1} ∫ w(u/T) e^{iu log K}/(2+iu)
     ∫∫ (K/(x+y))² e^{−iu log(x+y)} dA(x)dC(y) du + O_w(L³).              (3)
Without RH the error is O_w(L⁴): at fixed x, dominate the y mass in a
strip by O((1+h)L) and integrate over x by Chebyshev. These estimates
are on the derivative corrections, not on the leading expression.
Even the diagonal x+y=K is included. For the narrower statement with
only K/L²≤x,y≤2K one can also ignore the rapid decay in (2), since
on dyadic x+y≈S the mass is O(S²) and there are O(log L) such S;
the resulting O(K L log L) still fits the triangle budget.

## 3. Why this is the relevant forward term

Take A=C=M₀, the restriction to Y<x≤K. The integral of D in (1)
alone against w(u/T) equals
 ∫ φ_T(h) exp(2h) 1_{h≤v} dh,   φ_T(h)=T/(2π)∫ w(z)exp(iTzh) dz.
Indeed the transform of exp(−2r)1_{r≥0} is 1/(2+iu); the value at a
single endpoint does not affect convolution. Thus at v=0 this gives
1/2+O_w(1/T), not the full closed boundary. For |h|≤1/20 replacing
exp(2h) by 1 costs O_w(K²/T) in total and the change of indicator
is confined to |x+y−K|≤2K|h|. Integrating EulerModulus (6) against
|φ_T| costs O_w(KL²), with the exact boundary mass included in this
error. For larger |h| retain h≤v when estimating the exponential:
exp(2h)≤exp(2v)≤K, so the Schwartz tail is harmless. By EulerModulus
§1 the closed mass for M₀ gives the original triangle within O(KL²).
Consequently, under ordinary RH,
 tri(K)=R(M₀,M₀)+O_w(KL²)
       = (1/2) Re J_pp(B)+O_w(KL²),                                      (4)
where the second equality uses EulerOrientation (2), EulerNonlinear
(4), with B the infinite forward input in those notes and their
original separate windows. This comparison is for the real signed
total, not a pointwise identification of the two cutoffs at fixed u.

Formula (3) spells out the issue with proposed almost orthogonality:
at fixed u the complete angular integration makes EVERY pair with
the same x+y exactly coherent in the leading term, not approximately
orthogonal. Its dependence on x/(x+y) has disappeared. The logarithmic
corrections do not supply the missing cancellation, since their full
signed contribution is already O(L³). What is not bounded here is the
signed radial integral in (3) for M₀, which can still cancel between
different sums. No pair-correlation or extra GRH input was used.
