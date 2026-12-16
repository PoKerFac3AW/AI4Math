# Two-sided linear oscillation at genuine hard Goldbach endpoints

Paper-level ordinary-RH result. No upper bound is claimed, and no external priority or novelty is asserted. The exponentially weighted series is an exact sign test, not a stand-in for the hard endpoint or a numerical approximation.

Let a(n)=Lambda(n)-1 and S(N)=sum_{a+b<=N}a(a)a(b), with the first a in the subscript a positive integer index. Then under ordinary RH,
S(N)=Omega_+(N) and S(N)=Omega_-(N).
That is, there are constants c_+,c_->0 and two unbounded sequences of integer endpoints with S(N)>=c_+N and S(N)<=-c_-N, respectively. In particular the true hard sequence cannot be eventually one-sign and cannot be o(N).

## Exact Abel square and Mellin residues
For t>0 let F(t)=sum_{n>=1}a(n)exp(-nt). The Cauchy product and exact geometric series give
F(t)^2=(1-exp(-t)) sum_{N>=0} S(N)exp(-Nt).
All rearrangements at fixed t converge absolutely, using |a(n)|=O(log(2n)). For sigma>1, the Mangoldt part has Mellin integral
(2pi i)^(-1) integral_(sigma) [-zeta'(s)/zeta(s)] Gamma(s)t^(-s) ds.
Shift to Re s=1/4. On RH the crossed poles are s=1 (residue t^-1) and nontrivial zeros rho (each counted with multiplicity and residue -Gamma(rho)t^(-rho)). No Gamma pole or trivial zeta zero is crossed; in particular there is no extra contribution from s=0 on this contour. On Re s=1/4 the logarithmic derivative is O(log²(2+|Im s|)) by its local partial fractions, since real-part distance from the zero line is 1/4, and bounded on low compact segments. For horizontal contours choose heights T in successive unit intervals a constant multiple of 1/log T from the O(log T) nearby zero ordinates, again giving a polylog bound on the segment; the exponential Gamma decay makes horizontal integrals tend to zero. On the new line the integral is O(t^-1/4), since the Gamma factor is integrable against the polylog bound. Subtracting the background sum 1/(exp(t)-1)=t^-1+O(1), the pole at 1 cancels. Consequently as t approaches 0,
F(t) = -t^-1/2 G(log(1/t)) + O(t^-1/4), 
G(u)=sum_rho Gamma(rho) exp(i gamma u), gamma=Im rho.
The latter series converges absolutely uniformly by Gamma decay and the standard O(log T) local zero count. It is real by conjugate pairing.

## Nonvanishing, both signs, and recurrent exact zeros
There is no zero at ordinate zero under RH: zeta(s)=eta(s)/(1-2^(1-s)) is strictly negative for real 0<s<1 by positivity of the alternating eta series. There exist nontrivial zeros, and grouping repeated ordinates gives a nonzero coefficient m_gamma Gamma(1/2+i gamma) at each such ordinate; Gamma has no zeros. Uniform convergence allows ordinary long-interval averaging, yielding mean(G)=0 and mean(|G|²)=sum_gamma |m_gamma Gamma(1/2+i gamma)|²>0. If this bounded real G were always nonnegative or always nonpositive, its squared mean would be at most its supremum norm times its average absolute value, which would be zero. Thus choose two points a<b with opposite nonzero signs.

These two signed values recur jointly at arbitrarily large common translates U_j: keep finitely many frequencies with uniform omitted tail smaller than one eighth of the smaller magnitude, and use recurrence toward the identity for their finite-dimensional torus rotation. For completeness, an infinite sequence of time-integer rotation points has an accumulation point in the compact torus, so pairs arbitrarily far apart can be chosen with arbitrarily close rotations; their positive differences tend arbitrarily large and return near the identity. Taking a fixed small neighborhood suffices to make the finite Fourier part close at BOTH a and b, and the omitted tails remain uniformly small. Hence both G(U_j+a) and G(U_j+b) have fixed opposite signs and magnitudes bounded below. For large j the Mellin remainder is smaller than the leading magnitudes. Continuity of the real F therefore gives an exact zero at t_j=exp(-U_j-c_j), c_j in (a,b), while at t'_j=exp(-U_j-a) one has |F(t'_j)| >> (t'_j)^(-1/2). In particular 1<=t'_j/t_j<=exp(b-a) and t_j tends to 0.

## From the exact sign test to hard integer endpoints
Define P(t)=sum_N max(S(N),0)exp(-Nt) and M(t)=sum_N max(-S(N),0)exp(-Nt). At the exact zeros, P(t_j)=M(t_j). By monotonicity of the nonnegative-coefficient series P and the Abel square,
P(t_j)>=P(t'_j)>=P(t'_j)-M(t'_j)=F(t'_j)^2/(1-exp(-t'_j)) >> t_j^-2.
Thus BOTH weighted parts are >>t_j^-2 along the same sequence. If, for example, max(S(N),0)=o(N), then for every epsilon>0 its Abel sum is bounded by a finite initial constant plus epsilon sum_N N exp(-Nt), and hence is o(t^-2). The same argument applies separately to max(-S(N),0). Each contradicts the displayed lower bound. This proves the two Omega statements with positive constants at unbounded genuine integer endpoints, not merely for a smoothed function. Nothing here implies a lower order larger than N, nor an N log²N upper estimate.

