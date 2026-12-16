# Goldbach Centered Triangle / Stage 12
Paper results; they use the earlier Lean comparisons but are not a new
Lean proof, a complete proof of the frozen statement, or a submission.

1. The whole true coefficient interval, after the comparison in
   TrueSquareMellin, has one window realization with the true endpoint
   X=4H. For T=exp((log N)^(2/3)) and lambda=1+log N, all h>=N/T
   are settled at target order under RH. At smaller h, the frequency
   bands |t|<=T/N and |t|>=1/lambda^2 are also settled for this same
   realization. The remaining middle-frequency signed sum is stated
   explicitly in MicrolocalRH §5 and §6. The high-frequency proof
   in MicrolocalHigh uses a finite two-prime upper sieve.
2. Independently, for the completed whole top box (including both
   coprime and noncoprime pairs), terms with a small divisor on either
   side can now be removed at all scales and over the whole frequency
   circle, extending Stage 11's resonant-band result. ReducedCofactor
   also gives the analogous survivor with the actual gcd(B,q) after
   exact regrouping and centering. For fixed delta>0, the error is
   O_delta(N^(1-delta/4)). The two long-divisor factors remain signed.

Do not intersect the two reductions as if they had the same denominator
domain, and do not apply signed bounds to arbitrary subintervals of the
surviving coefficients. See previous archives for dependencies.
