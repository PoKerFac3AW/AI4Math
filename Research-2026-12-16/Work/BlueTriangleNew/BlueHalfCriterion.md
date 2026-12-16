# An exact, signed, band-limited-in-scale alternative to Central

Lean checked under ordinary RiemannHypothesis. No statistical zero
assumption. The phrase band-limited-in-scale refers to a soft long-lag
damping and a short box average, not to literal compact Fourier support.

Put f(a)=Lambda(a)-1 for positive a and f(0)=0, k=ceil(log_2 N),
b(d)=binom(2d,d)/4^d. Pick ANY dyadic M=2^a <= min(2^k,(k+1)^2)
and 0<=r<=1 with (1-r)*2^k <= (k+1)^2. For instance, one may maximize
M and use r=max(0,1-(k+1)^2/2^k). Define

  h(i) = sum_(1<=a<=i) f(a) b(i-a) r^(i-a),
  q(i) = (1/M) sum_(0<=s<min(M,i+1)) h(i-s).
  q_+(i) = [q(i)+q(N-i)]/2,   q_-(i) = [q(i)-q(N-i)]/2.

There is a constant independent of N, M, r such that

  S(N) = sum_(0<=i<=N) q(i) q(N-i) + O(N log^2 N)
       = ||q_+||^2 - ||q_-||^2 + O(N log^2 N).

The error bound holds simultaneously for ALL these choices. Thus an
upper bound for the absolute energy difference for just ONE admissible
choice per N suffices. Conversely the target implies the difference
bound for every admissible choice. No positivity test on total energy
is necessary. Nonzero contributions require coherent overlap with the
reflected trace at the very same N. This is not a proof of their
cancellation. In particular the legal degenerate M=r=1 recovers
S(N) exactly; it is the nondegenerate parameters that remove short
and long scales. Taking M roughly log^2 N and 1/(1-r) roughly N/log^2 N
does NOT require any strengthening of the RH hypothesis.

## Lean chain and verification

1. BlueDiscreteHalf.square proves b*b=1 by a finite recursion. The
   series product identity in reflect gives the inclusive triangle,
   including a+b=N with coefficient one. imbalance is direct algebra.
2. BlueHalfDamp: the damped series g_r has coefficients r^d. Its
   square root has coefficients b(d)r^d. For any numerator P, if the
   coefficients before n of P*g_1^2 are bounded by B, those at n of
   P*(g_1-g_r) are bounded by 2(1-r)B by the first-order recursion.
   BlueHalfRH.rh_damp applies this with P=F^2 and F the f-series.
   The coefficients of P*g_1^2 are mirrored correlations of psi(i)-i,
   bounded at indices below n by C*n^2 via RH discrete Cramer.
3. BlueHalfShort.short_smooth: the short triangular smoother is within
   C*2^k*(k+1)^2 of S(n) for all n<=2^k. For block j and width 2^m,
   the estimate is A*2^j*2^m*(j+1+2^m). Its m<j large-j case comes
   from the verified shifted-prime sieve in BluePrimeWindow.price.
   All j<=m and the finitely many small j follow by Cramer. Sum in j,
   telescope only the dyadic lengths 2^m<M, apply BlueSeparatedRows.
4. BlueHalfBox: box M has coefficients 1/M on [0,M) and zero elsewhere.
   Multiplication is a sup-norm contraction on every coefficient prefix.
   Its product with the undamped triangular series realizes precisely
   smooth(...,M)/M. wave_eval identifies q, including the endpoint.
   BlueHalfBand uses the contraction twice, for the second box and
   the damped difference, to prove the uniform claim on n<=2^k.
5. BlueHalfCriterion.uniform_band and .equivalent convert to N log^2 N
   and the original expanded sum. The proposition SignedTest remains
   an open sufficient AND necessary criterion, not an additional result
   claiming a proof of the final bound.

Compile the seven .lean files in this order (the first is BlueDiscreteHalf)
with Lean 4.36.0 and existing mathlib + MG1 + TriangleDec12 + lane3 + lane5
+ project root in LEAN_PATH. lane3/BlueCramer imports lane5/RelativeRH
and lane5/BlueRHBase. Check the matching .out files and #print axioms;
the only dependencies there are propext, Classical.choice, Quot.sound.

