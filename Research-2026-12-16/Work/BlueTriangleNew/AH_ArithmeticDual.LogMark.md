# Arithmetic dual XIX — the numerator log mark and its missing common-prime contraction

Paper calculation under RH and strong AH. It resolves a false imbalance; it is **not** an independent contradiction. Use Inner, UpperG and RoughGap_Ratio (M). All means are E_w of UpperG. Put u_m=log m/L, s=1/2+it and λ=log(t/(2π))/L. Fix 0<η<.04 and smooth f=1 on [0,1+η], zero above 1+2η, smoothly extended on the left. Put c=∫₁^∞ f(v)dv. Fix a smooth real cutoff K near 2, K(2)=1, supported inside (1.95,2.05).

For a weight A on two positive integers write
    B(A)=χ(t) Σ_{h,n} μ(h) f(u_h) A(h,n) (h/n)^(-it)
                         K(λ+u_h−u_n)/√(hn).
The physical numerator H=h/(h,n) is reduced. The following limits are of E_w B(A) conjugate(Φ_T). The prime columns mark each p dividing the indicated integer with log weight u_p, below and above T respectively. Interpret the split by smooth exhaustion leaving small bands about log frequencies 0 and 1; §2 shows their smooth contribution vanishes. No abrupt T-dependent discontinuity is claimed.

    A                          0<y=u_p<1     y>1          total
    u_h                         −1+c          −c             −1
    u_(h,n)                       c            0              c
    u_H                         −1            −c             −1−c

The common-prime mark is an **additive** term on the second row, subtracted in the third. The unreduced weights are used throughout, without applying a pointwise Abel approximation in a mean value beyond its spacing range.

## 1. Two transfers

For smooth a supported on the nonnegative axis up to 1.1 (meaning a smooth extension, possibly nonzero at zero), let U(a,J)=Σ_{d,l} μ(d)a(u_d)J(u_d+u_l)(dl)^(-s), J smooth compactly supported in (.6,2.3). The UpperG (5) calculation before gcd reduction gives
    U(a,J)=χ Σ_{d,n} μ(d)a(u_d)J(λ+u_d−u_n)(d/n)^(-it)/√(dn)+o(1).
The Stirling cost on |h_shift|≤T^.05 is O(T^(-.90+.25+.55+o(1))); tails and contour sides are rapidly negligible as there. Errors are uniform in bounded smooth families, also after fixed derivatives of shift parameters. No separation of d/n is needed.

For J supported near 2,
    E_w U(a,J) conjugate(Φ_T) → J(2)[a(2)−a(1)].                  (1)
Indeed for a(v)=exp(−2bv), b>0, the multiplier in UpperG §3 is J(u) exp(b(1−u)). Inner (4) gives the 2 atom with coefficient −exp(−b)(1−exp(−2b)); joint translation covariance makes the other frequencies orthogonal to Φ. Approximate on [0,2.3] in a sufficiently high C^m norm by finite sums of such exponentials; (M) controls the errors using a fixed extension and cutoff as in UpperG. Taking a(v)=vf(v) gives the total −1 directly.

## 2. The unrestricted prime mark

For a smooth log test G supported in [0,1.12] on the nonnegative axis, first use
    −Σ_{p^j} u_p G(j u_p) (p^j)^(-s) U(f_y,K_y),
    y=j u_p,   f_y(v)=f(v+y),    K_y(v)=K(v+y).                  (2)
At G=1 over the active range this is exactly U(vf,K) by μ log=−μ*Λ. More generally for the genuine prime mark one takes j=1 and restricts p∤d inside U: in the rational expression this simply implements h=pd, μ(h)=−μ(d). At fixed p the forbidden p|d in that expression costs O(p^(-1/2)) in L² before the outer factor. Indeed removing p from the μ-series equals multiplying it by Σ_{j≥0}p^(−js); on each summand shift the arguments of f_y,K_y by j u_p and apply the preceding transfer and (M). Nonzero terms have y+j u_p≤1+2η, so all shifted masks still lie in the stated range (lower endpoint ≥.87). Thus deleting the forbidden terms requires more than summing their norms against u_p/√p.

For clarity the j≥2 terms instead vanish in the first moment by common Fourier separation in y of U(f_y,K_y): use a smooth compact extension in y, with summable L² Fourier coefficients by (M) and differentiation. The p² polynomial has L² norm O(1/L) by mean value in the variable 2t (p≤T^.56); higher powers cost O(1/L) absolutely. The same argument covers the forbidden terms: after the geometric expansion they are prime powers p^k with k≥2, parameter k u_p and coefficient u_p G(u_p), up to sign. For k≥3 one may sum norms directly. Transfer errors here are taken **after** separating parameters or after the geometrically weighted expansion: for the j=1 unrestricted prime the uniform transfer error and its y derivatives yield o(1) in first moment by Fourier separation and the bounded prime L² norm below, not by summing p^(-1/2).

The L² norm of the prime polynomial with any fixed smooth weight on this range is bounded. Near zero (width ε) it is O(ε) in the limit by the ordinary short diagonal. At the unit edge (width ε) it is O(√ε): to see this, the Λ/L polynomial with cutoff J near 1 equals U(−v,J) by the same convolution identity. Approximate −v by (exp(−2bv)−1)/(2b) in (M), letting b↓0 **at fixed J**. By Inner (1) the squared norm limit is the integral against |J|² of u below 1 and 2−u above 1: multiply the E_b density by exp(2b(1−u))/(4b²) and let b↓0. No unit atom is present. The same computation applies away from zero on the whole indicated range; remove higher powers as above. Smooth modulations exp(iξy) have the same limiting norm, and for dominated summation (M) gives polynomial dependence on ξ for each fixed cutoff. Consequently the two discarded endpoint bands in (2) cost o_{ε→0}(1) after T→∞. The smooth family U(f_y,K_y) has derivatives bounded independently of ε.

## 3. Evaluating each open side

For tests G with fixed positive gap from 0 and 1, one may narrow K in (2) arbitrarily about 2 preserving K(2). Indeed insert a smooth multiplier J₀ about 2 with J₀(2)=1 on the **total product** (thus replacing K by KJ₀); its limiting tested mean is unchanged by translation covariance of Φ. To justify the shift, the height weight changes negligibly, Φ(t+h/L)=exp(−2ih)Φ(t)+o_{L²}(1) at fixed h, and the product has bounded L² by (M), smooth Fourier separation in y and the uniform explicit-formula bound for smooth prime bands away from zero (polynomial dependence on modulation follows from fixed kernel seminorms). Equivalently use (M) for the Λ test and remove prime powers in first moment. The tails follow by proportional interval bounds and Schwartz decay. Use this narrowing only **after** discarding endpoint bands at the original fixed K.

For y<1 choose the narrowed support so that K_y is inside (1,2). Apply UpperG (7) to the whole U(f_y,K_y). As in §2, separate y smoothly first; the reflection is used on fixed Fourier coefficients with common label support strictly inside (1,2), approximating smooth two-label functions by finite separable tests with bounded (M) errors. On multiplying by the prime polynomial the surviving short diagonal is n=p. The minus sign of (2) cancels the reflection sign. The coefficient at n=p is
    K_y(2−y)[f_y(1)−f_y(1−y)]=f(1+y)−1.
Hence the answer is ∫ G(y)[f(1+y)−1]dy.

For y>1 the U polynomial is already short. Reflect the **Λ/L** band first by Stage102's explicit formula on the same Φ; on (1,2) its reflection is +Φ times the conjugate low Λ/L band with weight G(2−u). There is no extra y/(2−y) multiplier, since Λ/L is used on both arms. This can also be obtained by UpperG (7) applied to −v, for which both the direct and reciprocal coefficients on n>1 are Λ(n)/L and −Λ(n)/L respectively. After Fourier separation and removal of powers, the matched low prime has logarithm 2−y. Thus the signed coefficient is
    −K_y(2−y)[f_y(0)−f_y(2−y)]=−f(y).
This gives −∫ G(y)f(y)dy. All matching here uses ordinary short mean on both sides with fixed gaps; smooth shifted parameters are restored on the diagonal by Fourier inversion. Smooth exhaustion proves row one.

## 4. Common labels are not negligible

For p|h,n write h=pd, n=pm. The p-phase cancels; its amplitude is **1/p**, not 1/p². The term in the common mark becomes
    −Σ_p u_p G(u_p)/p · U(f_{u_p},K)
in first moment up to o(1). Indeed the excluded p|d contribution now costs O(Σ_p u_p/p^(3/2))=O(1/L) by the same geometric expansion; all k-shifts are at most 1+2η, so the shifted K remains in (.6,2.3). The unshifted sum of u_p/p is bounded on the support, allowing the uniform transfer. Formula (1) is uniform on this compact family by (M) and a finite net. Thus the common term is
    ∫ G(y) f(1+y) dy.
The endpoint strips present no difficulty by the same harmonic weights. Since μ(h) vanishes unless h is squarefree, subtracting the common mark gives the exact u_H mark without any remaining prime-power factor. In particular the compensating c is already present before trying to approximate the reduced arithmetic coefficients. No numerical disagreement between the two descriptions remains.

