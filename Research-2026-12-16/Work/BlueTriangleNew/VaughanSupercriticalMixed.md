# Constant-product mixed correction beyond the physical spacing barrier

This is a paper estimate under ordinary RH, at fixed K on each smooth
interior shell K^delta<=M,H=K/M<=K^(1-delta), L=log K.
No requirement H<=sqrt K is imposed. In particular H can exceed
sqrt K by a fixed power. Compared with VaughanConstantRMS we smooth
the upper Lambda cutoff and obtain a smaller extension in log length.

Choose fixed xi>0, U0>=K^xi and s in a unit grid S of length comparable
with L. Write U1=exp(s), requiring
 U1/U0>=K^xi,   U1<=min(sqrt(H),M^(1-xi)).
Let 0<=J<=L^(1/3), Y=H exp(J), V=Y/U1. Let w be fixed smooth on
the positive half-line, one up to 1/2 and zero beyond 1. Define
 v(r)=Lambda(r) w(r/V), z=lambda*1, c_s=z*v,
 I_s=lambda*log-c_s-1, T_s=(mu-lambda)*(Lambda-v)*1
with the same lambda as VaughanWholeFirst. On the support of the
fixed interior profile f=Lambda-1=I_s+T_s exactly, since V=o(K).
For normalized averages on S we prove
 E(I_s) << K(1+J)^2,                                                    (1)
 E(average_s h_s I_s) << K(1+J)^3/L    if average |h_s|^2<=1,           (2)
 (average_s |B(f,f)-B(T_s,T_s)|^2)^(1/2)
                  << K sqrt(L) (1+J)^(3/2) << K L.                     (3)
This covers active aliases for products above H even when Y^2>K.
It does not estimate B(T_s,T_s) or the sharp triangle. Here E uses
the normalized frequency-shell norm from VaughanWholeFirst.

## 1. Truncation and the explicit formula

Since U1<=sqrt(H), the logarithm and constant transforms are rapidly
small by Poisson. In c_s write n=yr. Only y>=c M U1 exp(-J)
contribute, with c>0 the lower endpoint of the physical support.
Truncate y smoothly at Z=M U1 H^(1/4) with a cutoff theta(y/Z)
equal to one up to 1, zero beyond 2. The discarded part is negligible
as in VaughanLongCofactor section 1: opening y=dj, the j length is
at least a constant times M H^(1/4), and w(r/V) is fixed in j.
On the remaining range K/y >> H^(1/4).

Apply the smooth explicit formula in r, with x=yr/K and physical mask
 b(x) w(x M U1 exp(-J)/y).
All fixed derivatives in x are bounded uniformly since x stays in a
fixed compact positive interval, and the weights are zero unless y
is large enough. The pole, trivial zeros and ordinates outside a
fixed c0 M<=|gamma|<=C0 M have rapid total decay on the shell as in
VaughanExtremeTail section 3. Thus the transform of -c_s is, to
rapidly small errors,
 sqrt(K) integral b(x) x^(-1/2) e(mx) sum_gamma (K x)^(i gamma)
                                            P_s(x,gamma) dx,
 P_s(x,t)=sum_y z(y) y^(-1/2-it) w(x M U1 exp(-J)/y) theta(y/Z).
After taking a linear combination let P=average h_s P_s or P=P_s.
Plancherel and two integrations by parts in log x in each Gram entry
give the normalized energy bound, up to rapid errors,
  C K L/M sum_{i=0}^2 integral_{supp b} sum_gamma
                             |(x d/dx)^i P(x,gamma)|^2 dx.             (4)
Indeed the pairwise integral has decay (1+|gamma-gamma'|)^(-2)
times a constant times the sum of the two squared Sobolev norms on
the displayed compact set. Use the unit-interval zero count for row
sums. This argument does not freeze the s-dependent amplitude.

## 2. A narrow rational support after Poisson

For c0 M<=t<=C0 M repeat VaughanSignedSampling section 2 with a
smooth dyadic partition in y. The lower support bound is >>M.
The stationary value is y=t d/(2 pi k) and the upper cutoff is 1
there. The weights and their x derivatives through order two have
uniform scaled smooth bounds on each block. Thus for i=0,1,2
 (x d/dx)^i P_s(x,t)
 = Omega(t) sum_{a,b coprime} sqrt(b/a) F_b(s) (a/b)^(it)
                 w_i(2 pi x M U1 exp(-J) a/(t b)) + O(U1/M),
where F_b(s)=sum_{b|d}lambda(d)/d, Omega(t) has modulus one and
is independent of x,s, and w_i(v)=(v d/dv)^i w(v).
Negative t works by conjugating the individual transforms before
forming any linear combination. The remainder is uniform by the
O(U1/sqrt(MY')) error on each block of size Y'>>M in the cited
proof. It is power saving even after averaging by Cauchy.

For a fixed constant C1 we have
 b<=U1,   1<=a<=C1 exp(J) b/U1,   b>=U1 exp(-J)/C1.
The coefficient mass at each s, before inserting w_i but on this
support, is
 sum_b b |F_b(s)|^2 sum_{a<=C1 exp(J)b/U1} 1/a
       << (1+J)^2/L^2.                                                 (5)
Use |F_b|<<1/(phi(b)L) and sum b/phi(b)^2<<1 per doubled block,
with O(1+J) blocks. Each fixed fraction occurs for only O(1+J)
grid points s because log b<=s<=log b+J+log C1.

For clarity, separate t/M first by a smooth Fourier expansion of
w_i(2 pi x v/(t/M)) with v=U1 exp(-J)a/b in [0,C1]. Use a compact
cutoff equal to one on the stated positive height interval. Its
Fourier coefficients are bounded by a summable rapid envelope
uniform in x,v; v=0 is harmless since w is constant near zero.
This gives common height modes across s. For each mode apply
Cauchy to average h_s times the coefficients on their sparse grid
support. By (5) the averaged coefficient mass is
 << (1+J)/L average_s |h_s|^2 (1+J)^2/L^2 << (1+J)^3/L^3
apart from the squared mode envelope. The UNION rational box has
numerator bound C1 exp(J) and denominator bound max U1; their
product is at most M^(1-xi/2) for large K. Hence VaughanSignedSampling
section 1 gives a squared ordinate norm O(M L) times these masses.
Sum the norms over modes and insert in (4). This proves (1) and (2).

## 3. Signed consequence

Apply L2 duality on the s grid to B(f,I_s), using (2) for arbitrary
normalized complex weights and E(f)<<K L^2 from RH. The RMS is
O(K sqrt(L) (1+J)^(3/2)). Repeat on the other side if profiles
differ. The individual square B(I_s,I_s) costs O(K(1+J)^2) by (1),
within that budget. Expanding T_s=f-I_s proves (3). As in
VaughanConstantRMS the same s grid can be used across O(L) shells
with uniform margins, V varying by shell. This is a fixed-center
bound on mixed errors, not a claim of Lean verification.
