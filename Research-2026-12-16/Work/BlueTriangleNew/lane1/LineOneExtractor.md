# Reading a prime needle from the magnitude on Re s=1

Paper lemma under ordinary RH. Here K is a large prime cutoff, L=log K.
The user's word "needle" has no formal definition in the frozen triangle;
we test the strongest common-direction alignment of p^(-it) on
sqrt(K)<p<=K with reciprocal prime weights. The height range matters.
No averaging in the height is used in the conclusions.

## 1. A one-sided extractor from a real-valued input

Write F(y)=log |zeta(1+i y)|, with its locally integrable singularity at 0.
For complex smooth W compactly supported in (0,infinity) write
 W_hat(s)=integral W(x) exp(-i s x) dx.
Then for **each real t**
  2 integral_R L/(2 pi) W_hat(Lv) F(t-v) dv
   = sum_{p,j>=1} W(j log p/L) p^(-j(1+it))/j.                         (1)
Here and below p runs over primes only. The convolution is exact, not
a statistical assertion about neighboring heights. In particular no
argument or branch of log zeta is needed on the left. For sigma>1 this
follows by absolute Euler expansion of log |zeta(sigma+i y)| and Fourier
inversion: after doubling, the conjugate frequencies vanish because W
is supported on positive inputs. Let sigma decrease to 1. Near zero the
pole is bounded on the logarithmic scale by C+|log |y||, uniformly for
1<sigma<=2. For |y|>=1 the real part of the Hadamard logarithmic
derivative on [1,2] is O(log(2+|y|)) under RH: the zero terms are bounded
by C sum_gamma (1+|gamma-y|)^(-2), using the horizontal distance >=1/2,
and the gamma and polar terms satisfy the same logarithmic bound.
The standard unit zero count and integration horizontally from 2
therefore give a polynomially dominated limit against the Schwartz
kernel. The right-hand sum is finite.

## 2. Uniform quantitative exclusion in the prime annulus

For any sqrt(K)<=A<B<=K put
 P(A,B;t)=sum_{A<p<=B} p^(-1-it).
Uniformly for all real t,
 P(A,B;t) = integral_{log A}^{log B} exp(-itu) du/u
          + O((1+A^(-1/2) log(2+|t|))/L).                              (2)
The estimate is useful even at individual zero heights. To see it using
(1), choose w(u)=W(u/L) by smoothing the indicator of (log A,log B]
in u at fixed width <=1, **inside** that interval. For instance take the
product of smooth steps at each endpoint with transition width 1.
All its derivatives of fixed positive order are bounded and supported
in the two end strips. Replacing the sharp sum and integral by w costs
O(1/L), by Chebyshev on the strips. Prime powers j>=2 contribute
O(A^(-1/2)): for p>sqrt(A) sum the geometric tails; for p<=sqrt(A)
the tail past A is at most 2/A per p.

Apply the positive-support explicit formula (2) of Zeta23FiniteArc.md,
based on anthropics/formal-math, zeta23/Zeta23/Final.lean, zetaEF,
to f(x)=w(log x) x^(-1-it)/log x. It gives for (1) exactly
  integral w(u) exp(-itu) du/u
  - sum_gamma integral w(u) exp(-u/2+i(gamma-t)u) du/u
  - integral_{1}^{infinity} f(x)/(x(x^2-1)) dx.                         (3)
Zeros are counted with multiplicity. The last term is O(A^(-2)/L).
Two integrations by parts, or the trivial integral for |gamma-t|<=1,
give O(A^(-1/2)/(L(1+|gamma-t|)^2)) for each zero. The unit zero count
(as used in Zeta23FiniteArc) proves (2). The proof controls every height
at once. It does use RH, not merely a pointwise upper bound on |zeta|.

Define the optimal common-phase defect
 D_K(t) = min_theta sum_{sqrt(K)<p<=K} (1-cos(t log p-theta))/p
        = P(sqrt(K),K;0) - |P(sqrt(K),K;t)|.
By (2), for |t|>=1,
 D_K(t)=log 2 + O((1+K^(-1/4) log(2+|t|))/L).                            (4)
Thus even at 1<=|t|<=exp(K^(1/4)) the deficit tends uniformly to log 2,
the largest possible asymptotic value. If 0<delta<1/4 and
1<=|t|<=exp(K^(1/2-delta)), restriction to A=K^(1-2delta), B=K,
by nonnegativity, gives
 D_K(t) >= -log(1-2delta) - O(1/L).
The same conclusions hold for |t|L tending to infinity if the additional
error O(1/(|t|L)) is kept. At t=0 the defect is exactly zero. Moreover for
t=z/L bounded on that scale, (2) gives the full transition
 log 2 - |integral_{1/2}^1 exp(-izx) dx/x| + O(1/L).
For K>=exp((log N)^(2/3)), |t| polynomial in N and |t|>=1,
(4) always applies. This includes the actual mesoscopic heights if K
is taken to be a retained scale V. This is not an identification of
a zero-pair phase with a prime needle.

Without any upper restriction on t, the assertion for all heights is
false for a fixed K: simultaneous Dirichlet approximation of log p/(2 pi)
over this finite list gives positive integers t<=Q^(#primes in the list)
with D_K(t)<=2 pi^2 P(sqrt(K),K;0)/Q^2. There are arbitrarily large
returns, by exact repetition if a simultaneous period exists and by
unbounded approximants otherwise.

## 3. The numerical loss in a transfer to the zero table

Let J(t)=sum_gamma integral w(u) exp(i(gamma-t)u) du/u.
This is the **undamped** zero response to the indicated test, not a
sum of moduli. The zero response accessible after subtracting the pole
and elementary terms from (1) has multiplier exp(-u/2) instead, by (3).
For an exact translation-invariant linear reconstruction valid for all
finite point measures of ordinates (already for one atom), any finite
complex convolution measure nu mapping the damped response to J must
satisfy
  integral exp(i v u) d nu(v) = exp(u/2)      wherever w(u) is nonzero.
Indeed apply ordinary Fourier uniqueness to the one-atom test. Hence
  ||nu||_TV >= sup_{w(u) != 0} exp(u/2).                                  (5)
In particular this costs at least K^(1/4), and order sqrt(K) if the
support reaches log K-O(1). An exact recovery is possible with a smooth
cutoff times exp(u/2) in Fourier space; the point is its cost in the
supremum norm. For the matching w=1 on [log A+1,log B-1], multiplying
the test in (1) by exp(u/2) directly turns the prime weight into
p^(-1/2-it), not p^(-1-it). In (3) the single-zero integral then has
no A^(-1/2) saving. This is why (4) does not exclude a spike in the
undamped table. The limitation (5) is for a universal linear transfer;
it is not a no-go result for arithmetic identities on the actual zeros,
nor does it exclude using their fixed nonlinear correlations.
