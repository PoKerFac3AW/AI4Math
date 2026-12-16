# Position-dependent symplectic shear in the hard mixed area

2026-12-14. Paper-level. This gives an independent target-sized bound on the coefficient-matched parallel channel of the true prime mixed term. It does not bound the genuine singleton discrepancy or its joint deterministic centering.

For finite real columns u,v on a hard integer interval J=[l,b], put
Omega(u,v)=sum_(x<y in J) (u_x v_y-u_y v_x),
U_t=sum_(l<=x<=t)u_x,  M=sum_(x in J) u_x.
For any real coefficient alpha(x), exactly
Omega(u,v+alpha u)-Omega(u,v)
 = sum_(l<=t<b) [alpha(t+1)-alpha(t)] U_t(M-U_t).
Indeed each ordered pair contributes u_x u_y[alpha(y)-alpha(x)]; expand this difference over the integer steps between x and y and interchange finite sums. Thus when M=0, an increasing alpha gives a nonpositive area change and a decreasing alpha gives a nonnegative change. The statement holds with hard endpoints; it does not assert that arbitrary area is sign-definite.

For the true middle triangle use the clipped interval I from Triangle_Hard_Double_Wall_Reflection_20261214.md and its hard one-sided upper calibration. The higher prime powers may be dropped at O(N log^2 N), as justified there with the actual hard row prefix. One may equivalently perform the upper calibration using f_P=P-1, P(n)=log n on primes and 0 elsewhere: its RH prefix has the same pointwise bound; its once-integrated prefix differs from the Lambda version by at most N times the total prime-power mass, O(N^(3/2)). Thus the rigorous calibration proof has the same error at this stage. In lower physical coordinates t<N/2, after calibration the columns can be written
u_t=P(t)-1,   v_t=P(N-t)-1-mu,
where mu is the constant upper-half calibration. The even-N midpoint costs at most O(sqrt(N)log^3 N) in the oriented reduction; it is not included in J. The clipped start is l=y+1, y=floor(r)=O(N^(2/3)), with y comparable to N^(2/3) for large N.

Take the exact coefficient ratio alpha(t)=log(N-t)/log t. Its derivative is
alpha'(t) = [−log t/(N-t) − log(N-t)/t]/(log t)^2 <0
on J, and |alpha(t+1)-alpha(t)| << 1/(t log N). Ordinary RH gives |M|<<sqrt(N)log^2 N. Write A_P(t)=sum_(n<=t)(P(n)-1); importantly, U_t=A_P(t)-A_P(y), NOT A_P(t). The RH Cramer mean-square bound gives sum_(X<=t<=2X)|A_P(t)|^2<<X^2: for Lambda it is the standard bound for psi(x)-x (the replacement by integer x changes the continuous integrand by at most 1 inside each cell); for P the omitted higher-power total is O(sqrt(X)). See Cramer, Ein Mittelwertsatz in der Primzahltheorie, Math. Z. 12 (1922), and Brent--Platt--Trudgian, The mean square of the error term in the prime number theorem, https://arxiv.org/abs/2008.06140 .

Summation on dyadic t-blocks using Cramer and Cauchy gives
sum_t |Delta alpha(t)| |A_P(t)|^2 << N/log N,
sum_t |Delta alpha(t)| |A_P(t)| << sqrt(N)/log N.
Since the total variation of alpha in J is O(1) and |A_P(y)|<<sqrt(y)log^2 N, it follows that
0 <= −sum_t Delta alpha(t) U_t^2 << N/log N + y log^4 N,
|M sum_t Delta alpha(t) U_t| << N log N + sqrt(Ny) log^4 N.
Thus
Omega(u,alpha u)=O(N log N).
In particular the entire smooth parallel-log channel is bounded independently of any two-prime conjecture, using a signed area flux rather than an estimate of two absolute point sums.

The exact complement has the form
v_t-alpha(t) u_t
 = log(N-t)[1_(N-t prime)-1_(t prime)] + alpha(t)-1-mu.
The deterministic centering alpha-1-mu must stay coupled to the singleton prime difference. Nothing here gives a target-sized estimate for the oriented area against that coupled discrepancy. This is an exact removal of the parallel channel, not a claim that the remaining hard mixed form is small.
