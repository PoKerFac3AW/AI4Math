# Hard blocks of the actual signed reflection: a summable error and a surviving identity

Paper proof under ordinary RH, not Lean. Not the full triangle bound.
Use NearResonance.md and WeightedReflectionStep.md for notation.
In particular Q=floor(sqrt N), L=log(2N), delta=1/L, c_l=Uhat(l/L)/L,
sum c_l=1, M_q=1-W(q alpha)+U(q alpha/delta), and T_N uses z_q
with the data always frozen at N. Let f=Lambda-1 on positive integers,
C(r)=sum_{u,v>=1,u+v=r} f(u)f(v).

**Claim.** For any integer 1<=B<=Q and N/2<=m<=N,

 T_N(m)-T_N(m-B) = (1-c_0) sum_{0<=j<B} C(m-j)
                      + O(N L + N L^2 sqrt(B/(Q L))).                (1)

Thus the errors for ANY choice of one such interval per dyadic length
sum absolutely to O(N L^2). The theorem covers an actual growing hard
interval and does not multiply an MRT exceptional-set estimate by B.
In particular at B=Q it costs O(N L^(3/2)), not Q N/log^A N.
For every dyadic Besov decomposition into a bounded number of such
intervals per scale and bounded coefficients, the same scalar 1-c_0
survives on the entire test. No signed choice of those coefficients
can remove the zero translate while preserving the hard test.

## 1. Elementary endpoint sieve and interval energy

Uniformly on a segment of T>=Q/4 successive integers in an arithmetic
progression of step q<=2Q, with positive entries <=3N, the sum of
theta(n)=log n on primes and zero otherwise is O(T q/phi(q)).
For a nonreduced progression there is at most one prime. For a reduced
one here are details of the elementary upper sieve. Put R=floor(N^.05).
Use squarefree d<=R coprime to q, G=sum 1/phi(d) over these d. Then
 G >= sum_{n<=R,(n,q)=1} 1/n >= (phi(q)/q) sum_{n<=R} 1/n.
The first bound groups by radical, the second splits off all primes
dividing q. Put y_r=mu(r)/(G phi(r)) on this set and
 lambda_d=d sum_{r:d|r} mu(r/d)y_r.
Then lambda_1=1, |lambda_d|<=d, sum_{d:r|d} lambda_d/d=y_r.
Each prime >R contributes 1 to the sum of (sum_{d|n} lambda_d)^2.
Counting each lcm progression with error at most 1 gives total
 T sum_{d,e} lambda_d lambda_e/[d,e] + O(R^4)
 = T sum_r phi(r)y_r^2 + O(R^4) = T/G + O(R^4).
Here [d,e] means lcm. Adding <=R small primes and multiplying by
O(L) proves the assertion. We will also use
 avg_{Q<=q<2Q} (q/phi(q))^2 << 1:
expand the square into a divisor sum with factor (p/(p-1))^2-1=O(1/p)
and use <=2Q/d multiples of each d. For q=1 segments shorter than Q
may be padded to length Q. The contribution of all higher prime
powers through 3N is O(sqrt N) by Chebyshev and summing exponents.

Write z=theta-1 restricted to [1,N] and zero elsewhere,
 Z(alpha)=sum z(n)e(n alpha), D_h(alpha)=sum_{0<=j<h} e(j alpha).
For 1<=h<=Q L we have

 integral |Z D_h|^2 << N h L^2.                                      (2)

Integrals are over one period. By Parseval this is the sum of squares
of length h sliding sums. Interior intervals follow from Saffari-Vaughan
under RH as cited in NearResonance.md, Goldston-Yang Lemma 6 (6.4),
https://arxiv.org/pdf/1601.06902 . Replacing Lambda by theta costs
at most h times the square of the total higher-power mass, by positivity.
At the two ends O(h) partial intervals cost O(h Q^2) for h<=Q by padding,
and O(h^3) otherwise by the sieve, both acceptable. The same result
holds for the discrete normalized sum on the 2N grid, by no aliasing.
For h=lQ, l>=1, dividing into at most 1+2l/L blocks of length at most
Q floor(L), Cauchy gives integral |Z D_h|^2 << N h L^2(1+l/L).

## 2. Genuine signed translates over the whole hard interval

Let C_z(r) be the ordinary convolution of the zero-extended z. We show

 |sum_{0<|l|<=L^2} c_l avg_q sum_{j<B} C_z(m-j-lq)|
                  << N L + N L^2 sqrt(B/(Q L)).                      (3)

All j sums start at zero. By continuous Fourier inversion its modulus
is at most the integral of |Z|^2 |D_B| times
 sum_{0<|l|<=L^2} |c_l| |D_Q(l alpha)|/Q.
Write x=||alpha||. For |l|x<1/2 we have
 |D_Q(l alpha)|/Q <= C |D_{|l|Q}(alpha)|/(|l|Q)
by factoring the longer geometric series. Thus Cauchy and (2) give
 N L^2 sqrt(B/Q) sum_{l!=0} |c_l| sqrt(1/|l|+1/L)
 << N L^2 sqrt(B/(Q L))
by Schwartz decay of Uhat.

For |l|x>=1/2, we prove a uniform bound O(1) for the multiplier
including |D_B|. Split |l| into dyadic ranges [J,2J), so Jx>=1/4
if this part is nonempty. For 0<t<=1/2 the count with ||l alpha||<=t
is O((1+Jx)(1+t/x))=O(J(x+t)), by counting nearest integers first.
Since |D_Q|/Q <= min(1,1/(Q||l alpha||)), splitting at 1/Q then
dyadically to 1/2 gives sum over that range O(J(x+L/Q)).
Here x>=1/(2L^2), so this is O(Jx). Multiply by
 |D_B|<=1/x and |c_l| << L^(-1)(1+J/L)^(-3) and sum J dyadically.
This gives O(1) and costs O(N L) by Parseval. This proves (3),
without assuming cancellation of two unknown prime factors.

## 3. Actual sample means and the restored central bump

Fourier inversion of 1-W gives d_l=1_{l=0}-c_l times the shifted
convolution of z_q. For |l|<=L^2 all m-j-lq are strictly between
0 and 2N. To justify discarding larger l for HARD blocks, not merely
one step, first truncate at |l|<=N^(1/8). Beyond that the O(B N L^2)
trivial periodic bound is negligible by Schwartz decay. Through
N^(1/8) there is still no alias and the following endpoint argument
applies. Write z_q=z-B_q on [1,N], where B_q is periodic and
|B_q|<<q/phi(q) by the sieve. For fixed j the difference
 (C_{z_q}-C_z)(m-j-lq) - (C_{z_q}-C_z)(m-j)
is O(|l|q (q/phi(q))^2) for l!=0. Indeed each mixed term has unchanged
periodic factor, and at most two altered intervals of length <=|l|q,
to which the padded q=1 sieve applies. The two-periodic-factor term
has the same bound. Since sum d_l=0, the total cost after averaging is
 O(B Q sum |l c_l|)=O(B Q L)=O(N L).
For (3) extended from L^2 to N^(1/8), the low-argument proof applies
unchanged. In the high-argument part x may be smaller than L/Q;
instead of 1/x one can use the bound 2J times a fixed constant
since Jx>=1/4. The dyadic cost is then
 O((J/L)(1+J/L)^(-4) (1+J L/Q)) per range,
summable. Thus the needed tail is controlled even after summing B
steps; arbitrary logarithmic decay alone times B would not suffice.

The restored central bump costs at most
 B avg_q (1/(2N)) sum_{|alpha_k|<=1/(Q L)} |hat z_q(k)|^2 << N L.
For z use (2) on the grid with h=floor(Q L/8), giving O(N L/Q)
before multiplying by B. For the unequal-length correction D_q of
SmallModulusReflection.md use its full Parseval bound O(q^2 L/N).
For P_q the pointwise square is O(q L W_q/N) as in
WeightedReflectionStep.md; there are O(N/(Q L)) grid points and
avg W_q << N L, so this costs O(L) before multiplying by B.

Finally the unshifted sum of C_z differs from that of C by O(N):
each higher-power weight meets an interval of length at most Q
with total absolute mass O(Q) by padding and the total power bound.
This proves (1).

## 4. Exact zero-translate obstruction

Write H_{m,B}(r)=1_{m-B<r<=m}. For any finite linear combination
a=sum t_i H_{m_i,B_i}, the l=0 coefficient as a function of r in the
periodic part is exactly (1-c_0)a(r), irrespective of overlap,
signs or telescoping. Formula (1) bounds the other contributions in
total by O(N L^2) if sum |t_i|=O(L) and
sum |t_i|sqrt(B_i/Q)=O(sqrt L), e.g. one bounded term per dyadic scale.
As 1-c_0 tends to 1, this is a scalar identity, not an estimate for
the remaining signed sum. This obstruction concerns one fixed mask
and these norm budgets only, not arbitrary nonlinear methods. The
argument gives no hard prefix estimate at length N.

