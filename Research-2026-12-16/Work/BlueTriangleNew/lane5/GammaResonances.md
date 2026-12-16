# Demodulating the actual gamma phases: a dyadic resonance criterion
Companion to MellinPairs.md. Paper result; the sufficient condition (D) is NOT here proved from RH.

Write F(x,R)=sum_{0<γ,γ'≤R} x^{i(γ−γ')} 4/(4+(γ−γ')²), with multiplicity. Its exact nonnegative integral is
 F(x,R)=∫_R exp(−2|u|) |sum_{0<γ≤R} exp(iγ(log x+u))|² du,
where the integral is over the real line. Put
 Q(x,T)=(F(x,T)+F(x,2T)+log²(2T))/T
for T dyadic ≥1. This uses the ordinary Montgomery form factor, not a conjectured asymptotic. In particular Q(x,T)≪log²(2T) by MellinPairs (3) and a unit interval partition. The log²(2T) term in the numerator takes care of exact dyadic endpoints.

## 1. The actual gamma multiplier does not move mass far after demodulation

For T≤Y, 0<γ~T put
 a(γ)=Γ(1/2+iγ) exp(πγ/2),
 P_T(w)=sum_{γ~T} a(γ) exp(iγ w).
Then for any real x>0 and fixed C>0,
 ∫_{|u|≤C}|P_T(log x−log T+u)|² du ≪_C T Q(x,T).                        (A)

Proof. Take a smooth cutoff η equal to 1 on [1,2], supported inside (1/2,3), and form
 m_T(s)=η(s/T) Γ(1/2+is) exp(πs/2−is log T).
It is uniformly bounded; its Fourier transform is rapidly small outside a fixed interval:
 |m̂_T(v)| ≪_A T^(1−A) (1+|v|)^(-A),  |v|≥4.
Indeed after s=Tz the Stirling phase is T(z log z−z−zv), with derivative T(log z−v) separated from zero there. The remaining amplitude has derivatives of every fixed order bounded uniformly on this compact set by sectorial Stirling with derivatives. Repeated integration by parts proves the assertion.

Let J(w)=sum_{γ~T} exp(iγ(log x+w)). Then P_T(log x−log T+u)=(2π)^(-1)∫ m̂_T(v) J(u+v)dv. Localize J to |w|≤C+4. The error for |u|≤C is O_A(T^(2−A) log(2T)) by the previous bound and the number of zeros. On the localized part Plancherel gives an L² operator bound sup|m_T|, NOT the L¹ norm of m̂_T. The localized L² norm squared of J is at most a constant times F(x,T)+F(x,2T)+log²(2T), by writing the shell as a difference of prefixes; any endpoint mismatch has O(log(2T)) terms. This proves (A), enlarging constants for bounded T. A rough constant-orientation replacement of the gamma phases without this demodulation would not justify (A).

## 2. A pointwise exceptional-rectangle reduction without a conjecture

Use precisely T,U,N,Y,L,B of MellinPairs.md (R) and write U=T/2^j, x_j=N/2^j, n_j=ceil(x_j). Then
 |B(T,U;N)| ≪ 2^(−j/2) sqrt(Q(N,T) Q(n_j,U)) + O(T^(-3)).                (B)

Indeed in the Fourier inversion of W_T at (5) of MellinPairs, |v+log T|≥4 has an arbitrary T-power saving by repeated nonstationary integration by parts (choose order 8 and bound both P polynomials trivially). In the remaining interval the envelope is O(1/T). For the T polynomial take x=N in (A). For U note log x_j−log U=log N−log T. The error |log n_j−log x_j|≤1 just increases C from 4 to 5 in (A). Now apply Cauchy; this proves (B).

In particular, without extra assumptions, one can **delete all rectangles** in (R) with
 Q(N,T) Q(n_j,U) ≤ L² 2^(j/2).                                            (C)
Their absolute cost after (B) is O(L 2^(−j/4)) per rectangle, hence O(L²) after summing O(L) sizes and the geometric j weights. This deletion gives a new exact signed residual at the original tolerance. Only rectangles violating (C) can matter. A low resonance on just one side is not in general enough unless its actual product passes (C). This tests ordinates at their actual phases; it is not a bound on a generic model with prescribed variance.

## 3. An averaged sufficient condition at ordinary integer arguments

Suppose, in addition to RH, that for each sufficiently large integer n one has
 sum_{R dyadic, exp((log n)^(2/3))≤R≤2n/log² n} F(n,R)/R ≪ log² n.           (D)
Then the full frozen triangle bound holds.

Indeed (D) implies
 sum_{T dyadic, 1≤T≤n/log² n} Q(n,T) ≪ log² n.
Below the lower endpoint use the unconditional-in-x bound Q≪log²(2T) and sum the cubes of the log cutoff as in MellinPairs. For the remainder both prefix heights occur in (D), with a factor 2 at most; the extra log²(2T)/T is summable. At fixed j the map T↦U=T/2^j is injective. Since j<2 log₂ L in (R), n_j is large; and U≤x_j/L²≤n_j/log² n_j since n_j≤N. Apply Cauchy in T in (B) to get O(2^(−j/2)L²) for that j apart from summable negligible terms. Summing j proves (R)'s missing bound. No interpolation in the height variable and no hypothesis at noninteger spatial points was used.

This condition is implied by Goldston–Suriajaya Theorem 5(B), (29), https://arxiv.org/pdf/2110.14250 : their hypothesis is F(x,T)≪T log x uniformly for T≤x≤T^{log T}. Every test in (D) lies there for large n since (log R)^2≥(log n)^{4/3}. The present sufficient estimate is summed, not a claim that their conjecture holds, nor a proof that it is logically inequivalent. For example (D) permits individual dyadic ratios F(n,R)/R of order log² n at a bounded number of heights, provided the remaining summed budget allows it. The result does not identify any actual violations of (C), and the unsolved signed residual cannot be declared negligible on the basis of (D) without proving it.

