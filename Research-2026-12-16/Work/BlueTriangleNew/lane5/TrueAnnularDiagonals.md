# True shifted cofactor diagonals in the physical annulus, including D below M

Paper proof under ordinary RH. This is a signed estimate at one K, not
an average over K. It retains the actual primes. No GRH or prime pair
conjecture is used. We use the notation of lane1/SignedCentralStrip
and lane4/AllPowerCoprime but impose a new arithmetic mask.

Let \(K^\delta\le M\le K^{1-\delta},\ H=K/M,\ P=H/(CK^\nu)\),
\(0<\nu<\delta/4\), and let \(b,\omega\) be the fixed smooth cutoffs
there. Use a fixed smooth odd Schwartz profile \(\psi\), in particular
a compact odd annulus supported on \(1/2\le |u|\le2\); also allowed is
the odd Fourier transform of a smooth band separated from frequency 0.
Write \(V(r)=\psi((r-K)/H)\). For integers \(d,e\ge2\) let
\[
 T_{de}=\sum_{p,q\ {\rm prime}}\log p\log q\,\omega(p/P)\omega(q/P)
 b(dp/K)b(eq/K)V(dp+eq),\quad
 I_{de}=\frac K{de}\sum_{r\ge1}{\mathfrak S}_{de}(r)
 (F_d*F_e)(r/K)V(r),
\]
where \(F_d(v)=b(v)\omega(Kv/(dP))\), and the series is exactly the
coprime local prediction in SignedCentralStrip. No exclusion of \(p=q\).
Set \(X_d=K/d\), and let
\[
 \mu_d=\sum_p \log p\,\omega(p/P)b(p/X_d)\delta_{p/X_d},\qquad
 \lambda_d=X_d F_d(v)dv,\qquad R_d=\mu_d-\lambda_d,\quad
 [A,B]=\iint\psi(M(v+w-1))dA(v)dB(w).
\]
For \(M^{.70}\le D\le K/P\), \(1\le |h|\le M^{.01}\), take \(d\)
in any subinterval of \([D,2D]\), \(e=d+h\), and require \((d,h)=1\).
We can also impose \(d,e\le K/P\), since other terms vanish. Write
\(\sum_d^*\) for this sum; the interval may depend on h.

**Claim.** With any \(\epsilon>0\),
\[
 \sum_{1\le|h|\le M^{.01}}
 \left|\sum_d^*[R_d,R_{d+h}]\right|\ll_\epsilon K^{1+\epsilon} M^{-.03}.
 \tag{1}
\]
If \(\int u^j\psi(u)du=0\) for \(0\le j<l\) (\(l=1\) always works), then
\[
 \sum_{1\le |h|\le M^{.01}}
 \left|\sum_d^*(T_{d,d+h}-I_{d,d+h})\right|
 \ll_\epsilon K^\epsilon\big(K M^{-.03}+K^{3/2} M^{-l-1-.34}\big).
 \tag{2}
\]
Thus a genuine power saving on these **true discrepancy** masks for
\(M\ge K^{.23}\) for every such odd annulus, and for the whole
power-separated range when \(l+1.34>1/(2\delta)\), in particular
on the original band profiles. The strips do not exhaust all pairs.

## 1. Removing the density without mistaking it for a negligible term

The prime-only discrepancy transform for \(\sigma=1/2+\eta\), small
fixed \(\eta>0\), is exactly
\[
 \widehat R_d(m)=\int e(mv)dR_d(v)
 =\frac1{2\pi}\int_{\mathbb R} X_d^{\sigma-it}
 A(\sigma-it) B_m(t)dt,\quad
 B_m(t)=\int b(v)v^{\sigma-1-it}e(mv)dv.
\]
Here \(e(x)=\exp(2\pi i x)\), and \(A(s)\) is the entire centered prime
polynomial of SignedCentralStrip §1 (prime-only sum minus the integral
with exactly the same cutoffs \(\omega(y/P)\xi(y/K)\)). This is direct
Mellin inversion; \(\xi\) is one on the relevant supports.
The RH smooth explicit formula on dyadic p blocks, as detailed there,
gives \(|A(\sigma-it)|\ll_\eta K^\eta(2+|t|)^\eta\) uniformly,
including small t. In particular for fixed smooth tests f on the support,
\(|\int f\,dR_d|\ll_\epsilon K^\epsilon \sqrt{X_d}\) with constants
controlled by finitely many derivatives, by choosing \(\eta\) small.
No \(\zeta(s)\) factor is needed since d has not been summed.

For the mixed term the function of v obtained by integrating against
\(\lambda_e\) is \(X_e M^{-1}\int\psi(u)F_e(1-v+u/M)du\). Every needed
derivative is \(O(X_e M^{-1-l})\) by Taylor and the moment conditions;
all \(F_e\) have uniformly bounded seminorms. Hence mixed terms cost
\(O_\epsilon(K^{3/2+\epsilon} D^{-1/2} M^{-1-l})\) per h.
By SignedCentralStrip §3 the coprime series has interval sums equal to
length up to \(O_\epsilon(K^\epsilon)\) uniformly inside \([1,2K]\);
the same divisor argument works on this full interval, not only around K.
Summation by parts with the bounded-variation product in \(I_{de}\) gives
\(I_{de}=[\lambda_d,\lambda_e]+O_\epsilon(K^{1+\epsilon}/(de))\).
Thus its total error is \(O_\epsilon(K^{1+\epsilon}M^{.01}/D)\).
These estimates and (1) imply (2).

## 2. A chirp with slowly sheared second input

Fourier invert the Schwartz profile. Split m into both signs and smooth
dyadic intervals \(|m|\asymp T\), with normalized weight
\(\varphi_T(m/T)dm/T\), also keeping the factor \(e(-m)\).
Every fixed seminorm of \(\varphi_T\) is
\(O_A(w_T)\), \(w_T=\min((T/M)^2,(T/M)^{-A})\), by oddness.
For \(|m|\le2\) the preceding test bound suffices, costing
\(O_\epsilon(K^{1+\epsilon}M^{-2})\) per h. For \(T>M^2\) use
the trivial \(O(K^2)\) product bound per h and arbitrarily large A.
For \(1<T\le M^2\) take positive m, reflecting the other sign.
Restrict both Mellin variables to \(I=[c_b T,C_b T]\) with fixed
extra margins. The neglected integrals for each factor are
\(O_B(X_d^\sigma K^\eta T^{-B})\) by nonstationary integration;
the retained factors cost at most \(O(X_d^\sigma K^\eta T^{1+\eta})\).
Together these errors cost \(O_\epsilon(K^{1+\epsilon} w_T/T)\)
per h by taking B large.

In the retained bilinear integral put \(r=t+t'\). The stationary
calculation of AllPowerCoprime (5), unchanged for the present B,
gives up to separable unit phases
\[
 T^{-3/2} \exp(i(r\log(r/(2\pi))-r))F(t/T,t'/T).
\]
The smooth amplitude has bounded seminorms times \(w_T\), hence
absolutely summable separated Fourier coefficients with that budget.
This is uniform stationary phase for each v,w then m with smooth
cutoffs, using the exact integrated amplitude as in FarCofactor §2.
The d-dependent factors after extracting \(K^{2\sigma}\) are
\[
 d^{-2\sigma} (1+h/d)^{-\sigma}\exp(i r\log d)
       \exp(i t'\log(1+h/d)).
\]
Partition \(I\) on the \(t'\) side into \(O(1+T|h|/D)\) disjoint
intervals of length at most \(D/|h|\). On one interval centered at a,
expand the last exponential at a. Its n-th term introduces a bounded
separated multiplier \(((t'-a)|h|/D)^n\) and a d multiplier
\((iD\log(1+h/d)/|h|)^n/n!\), whose supremum plus total variation
is \(O((1+n)C_1^n/n!)\). Keep \(\exp(i a\log(1+h/d))\) as part of
the phase. We show that the remaining operator in \(t+t'\), with a
smooth cutoff on \(r/T\) equal to one where required, has norm at most
\[
 C_\epsilon K^\epsilon T^{-1}
 \left(T^{-1/2}+\sqrt T/D\right)
 \tag{3}
\]
apart from the displayed summable n factors and the profile budget.

Indeed its continuous L2 norm is at most the supremum modulus of its
Fourier transform in r. At Fourier variable \(\xi\), the saddle is
\(r_0=2\pi\exp(\xi)/d\). Outside \(\exp(\xi)\asymp TD\) the integral
is \(O(T^{-2})\) or better after the \(T^{-3/2}\) prefactor, by integration
by parts with large fixed margins. Inside, one-dimensional stationary
phase gives a \(T^{-1}\) smooth amplitude with bounded scaled derivatives,
times \(\exp(-2\pi i\exp(\xi)/d)\), and \(O(T^{-2})\) error uniformly;
the weights \(d^{-2\sigma}\) sum to \(O(1)\).
The angular phase
\[
 -2\pi\exp(\xi)/d+a\log(1+h/d)
\]
has second derivative of magnitude comparable to \(T/D^2\), since
\(|a|\ll T\) and \(|h|/D=o(1)\). Expand coprimality by divisors
\(s\mid h,\ s\mid d\). On \(d=sj\) the second derivative test gives
\(O(\sqrt T+D/(s\sqrt T))\) on every subinterval (also by the trivial
bound when curvature is large). Partial summation with the smooth weights,
including \(d^{-2\sigma}\), and \(\tau(|h|)\ll_\epsilon K^\epsilon\)
prove (3).

The two t inputs have L2 norms \(O_\epsilon(K^\epsilon\sqrt T)\)
before partition, with the same bound for the square root of the sum
of the squared restricted second norms. Hence Cauchy on the intervals
costs only \((1+T|h|/D)^{1/2}\). Summing the absolutely convergent
expansions, the resulting bound per h and scale is
\[
 \ll_\epsilon K^{1+\epsilon} w_T
 (1+T|h|/D)^{1/2}(T^{-1/2}+\sqrt T/D).
\]
Summing dyadically with \(A\ge4\) reduces this expression to its
value at \(T=M\) up to a constant. The smallest saving after the h sum
is \(M^{.01+.155+.5-.70}=M^{-.035}\). This proves (1) with room.
No claim about generic pairs outside the displayed mask is made.

