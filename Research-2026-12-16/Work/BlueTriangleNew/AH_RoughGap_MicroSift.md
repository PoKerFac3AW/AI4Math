# Simultaneous small-prime removal from the full true microbox crossing

Use AH_RoughGap_MicroCross's two boxes and their true Y_i. Only RH and
high-zero separation are used for the estimate below (through the smooth
prime bound), not strong AH. All parameters are fixed before T→∞. Put

   P=∏_{r prime≤T^κ}r,    M=∏_{r|P}(1−1/r)^−1,
   Z_i=M Y_i[ (DN,P)=1 ],                0<κ<.001.

The bracket imposes the indicated condition inside each original reduced
sum, leaving the prime label and original support unaltered. Then

 limsup_T |E_w Y_i conjugate(Y_j) − E_w Z_i conjugate(Z_j)| ≪ κ/δ      (1)

for i,j=1,2, including i≠j. The constant is independent of small κ,δ.
Use κ=o(δ) after the limit in T. If strong AH also holds, the true
mixed mean of Z₁,Z₂ consequently differs from 1 by O(κ/δ)+o(1), by
MicroCross. This result removes all small primes simultaneously, not
only a common gcd. In particular D and N on each remaining arm have
at most .72/κ prime factors **with multiplicity**. It does not permit
removing all common primes in the remaining two arms by the large-prime
bound of RationalGCD: the latter's constant is not uniform as κ→0.

## 1. Short input before the last filter

Write k(D)=μ(D)D/φ(D), L=log T. Use a redundant smooth H_i equal to one
on [0,13η_i/4] and zero above 4η_i. Drop D>N: the support after the
last filter enforces this, and the H_i is then exactly one. Put

 R_i(v)=−L^−1 Σ_{(D,N)=1} k(D) f_i'(u_D) H_i(u_N)
                   (D/N)^(-it) exp(iv(u_D−u_N))/√(DN),
 R_i^>(v)=M R_i(v)[(DN,P)=1].

Recover Y_i by integrating R_i(v) P_i(t−v/L) exp(−iv) against the
inverse Fourier weight of D_δ, where P_i=Σ_p u_p G_i(u_p)p^(−1/2−it);
similarly for Z_i. The Fourier weight has absolute mass O(1) and first
absolute moment O(δ^−1). P_i are uniformly bounded on the height range
for |v|≤T^.05, and the remaining tails are negligible by fixed-δ Schwartz
decay and polynomial bounds.

All inputs here have bounded height L² norm uniformly in v,κ as T→∞.
The log spacing in each reduced sum exceeds a constant times T^−.73.
For the rough input, each D,N harmonic sum costs O(1/κ) by the Euler
product over T^κ<r≤T^.72 and Mertens (also for the D weight c_r²
at primes, c_r=r/(r−1)). The factor M/L is O(κ) for fixed κ as T→∞.
The ordinary input uses the unrestricted harmonic bounds.

## 2. The exact small-prime phase and a genuinely short surrogate

Use independent uniform unit-circle variables X_r for r|P, extended
multiplicatively. With z_r=X_r/√r, y_r=conjugate(z_r), the local series
for the small reduced part is

    (1−1/r) [1/(1−y_r)−c_r z_r] = (1−z_r)/(1−y_r).                 (2)

In particular the product U of these factors has modulus one exactly,
not up to primewise O(1/r). Its coefficients on reduced pairs d,e with
all factors in P are k(d)/(M√(de)). Let S be the same series multiplied
by F(u_d) F(u_e), for a fixed smooth compact F=1 near 0, supported below
ρ=.03 on the nonnegative axis. We claim

                    ‖S−U‖₄ ≪ κ.                                   (3)

For clarity this statement is on the independent circles, not yet on
heights. For real ξ,τ modulate z_r by exp(iξu_r), y_r by exp(iτu_r)
in the left side of (2), and call the product U_{ξ,τ}. Its local ratio
to (2) is 1+V_r. With B=|ξ|+|τ| and m_r=min(1,Bu_r),

     |V_r| ≪ m_r/√r,     |E V_r| ≪ m_r/r.

Indeed the unnormalized difference has mean zero, being a sum of
nonconstant powers; multiplying by the conjugate of (2) changes it by
O(m_r/r). All constants include r=2. Prime harmonic summation gives
Σ m_r/r ≪ Bκ and also ≪1+log(1+B), and Σ m_r²/r ≪ B²κ².
For Bκ≤1 the product differs from one in L⁴ by O(Bκ).
Here are details for this last bound. Remove the mean factors 1+E V_r
when Bκ is sufficiently small; their product differs from one by
O(Bκ). For the remaining centered independent terms W_r with
|W_r|≤C m_r/√r expand
 E |∏(1+W_r)−1|⁴.
Each of the four copies selects a nonempty subset. Every surviving
prime must occur at least twice and the total degree is at least four.
The contribution using just one prime is ≪Σ m_r⁴/r². Using two or
more primes costs ≪(Σ m_r²/r)² exp(C Σ m_r²/r), by the finite local
binomial expansion. These give the fourth power bound. For larger Bκ
one has ‖U_{ξ,τ}‖₄≤exp(C Σ m_r/r) by expanding each local fourth
moment, hence a polynomial in 1+B. In combination
‖U_{ξ,τ}−U‖₄ ≪ κ B (1+B)^C for all ξ,τ. Fourier inversion of the two
fixed F's proves (3). In particular ‖|S|²−1‖₂≪κ.

## 3. Returning to the genuine height measure

Use S(t) by putting X_r=r^(−it); do NOT replace U blindly by its
independent distribution on heights. The actual finite polynomials obey

   ‖R_i(v)−S(t) R_i^>(v)‖₂ ≪ κ(1+|v|)+o(1),
   ‖(|S(t)|²−1) R_i^>(v)‖₂ ≪ κ+o(1),                              (4)

with height L²(E_w), uniformly in v. For the first, split each reduced
D=dA,N=eB into small and rough prime parts. The products are automatically
reduced across these two groups. In the coefficient difference one
must compare the true smooth weights at (u_A+u_d,u_B+u_e), with the
two unshifted ones times F(u_d)F(u_e). Include the phase modulation.
The difference is bounded by C(1+|v|)(u_d+u_e) everywhere, using
F=1 near 0 and boundedness of the tests outside that region. One may
restrict A≤T^.702, B≤T^.020 in either term. The actual numerator and
denominator lengths after inserting S are at most T^.732 and T^.050;
hence height integration equals the diagonal up to o(1) by spacing
and smoothness. In the diagonal bound the rough harmonic mass with
prefactor M²/L² is O(1). The small mass is the probability distribution
|k(d)|²/(M²de) on reduced small pairs, by (2). Its second moment of
u_d+u_e is O(κ²): the independent local exponents have first and second
moments O(1/r) by the geometric series and one uses
Σ_{r|P}u_r/r≪κ, Σ_{r|P}u_r²/r≪κ². These statements are uniform for
fixed κ as T→∞. This proves the first estimate.

For the second estimate reduce the finite products first. Their lengths
are bounded by T^(.702+2ρ) and T^(.020+2ρ), whose product is <T^.85.
Thus the real height diagonal is exactly the independent circle mean
up to o(1), even if several representations of a small ratio coincide.
The small and rough primes are disjoint, so this diagonal factors as
the squared small norm from (3) times the rough squared norm. Smooth
off-diagonal errors in both estimates are uniform since all coefficients
before cancellation have a polynomial absolute sum independent of v.
No growing-prime equidistribution assumption is being used.

Finally integrate (4) with the same prime multipliers as in §1. This
gives ‖Y_i−S Z_i‖₂≪κ(1+1/δ)+o_δ(1) and
‖(|S|²−1) Z_i‖₂≪κ+o_δ(1). The product S Z_i has bounded norm by the
second inequality and Cauchy. Apply Cauchy to the two replacement
errors and to E_w (|S|²−1)Z_i conjugate(Z_j); this is (1).

The remaining genuine arithmetic sum has rough D_i,N_i in the original
bands, μ(D_i) and the identical smooth weights, normalized by M²/L².
In the mixed term only
 0<|p₁D₁N₂−p₂D₂N₁|≪T^(δ+.001) N₁N₂
is needed, as in MicroCross. No inter-arm independence or saving on that
remaining sum has been proved.

