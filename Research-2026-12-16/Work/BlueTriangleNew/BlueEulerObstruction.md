# A single multiplicative obstruction with a zero-free, Lindelof Euler product

Paper countermodel under ordinary RH, for the enlarged sign class in
MirrorCoprimeObstruction (MCO), NOT for actual Mobius or the triangle.
The model keeps one deterministic completely multiplicative sequence
for infinitely many X, and includes analytic control of its Dirichlet
series in the WHOLE open half-plane Re s>1/2. It is not a zeta
functional equation or a prime-by-prime identification with Mobius.

Let I_X(epsilon) be the real part of precisely the paired shell in
MCO section 4 with squarefree sign epsilon_m mu(m)^2, same sign
sequence on both sides, including coprimality, p/(p+1) and log
slots. Fix T=X^(1/5), the MCO parameters (for example delta=1/10)
and the same nonnegative shell test with positive value at 3/2.
There is a SINGLE epsilon_p in {-1,1} at every prime, extended
completely multiplicatively, for which infinitely many integers X
satisfy
             |I_X(epsilon)| >> X log^4 X.                         (1)
Nevertheless the two Dirichlet series with coefficients epsilon_n
and mu(n)^2 epsilon_n have zero-free holomorphic continuations to
Re s>1/2. For either series F and each eta>0, uniformly on
1/2+eta <= sigma <= 2,
     |F(sigma+it)| + |1/F(sigma+it)| <<_(eta,nu) (2+|t|)^nu
for every nu>0. The same holds after inserting prod_{p|n}p/(p+1)
into the squarefree series. In particular the respective partial
sums are O_eta(x^(1/2+eta)). This last fact follows from truncated
Perron at a half integer x, initial line 1+1/log x, height x^2,
shifting to 1/2+eta/2 and choosing nu<eta/8; coefficients are
bounded by one and the ordinary truncation error is O(x^-1 log x).

## 1. Freezing the signs while retaining the quadratic response

Work in prime boxes [N,2N), N a power of two. At stage j choose
X=6N with N so large that the block [N,2N) is not yet assigned.
Fill all unassigned boxes up to and including [8N,16N) at that
stage; all of I_X then uses assigned primes since m,n<=2X.
Use independent signs of mean zero except on (.24X,.26X)
inside the selected box. There prescribe means
   m_p=r theta b(p/X) cos_p log p/log X,
   theta=sqrt(T/X) log^3 X,   r in {-1,0,1},
with b,cos_p from MCO section 1 and 0<=b<=1. These are admissible.

Regardless of prior choices the expectation is a quadratic polynomial
in r: coprimality and squarefreeness make each prime occur at most
once, and only one marked prime per side fits. Its quadratic
coefficient is the MCO sections 4-5 main term times theta^2,
    >> theta^2 X^2/(T log^2 X)=X log^4 X.
In fact m=p a,n=q b' with both primes marked forces
k a+j b'>=6 if either cofactor exceeds one, and k+j>=5
for the other nonresonant slots. As in MCO these terms are
negligible by integrating in the shell variable, independently
of all frozen or unmarked signs. Thus one choice of r gives
absolute expectation at least half this coefficient by the
second difference. The following probability control allows
the signs to be chosen to meet this AND the analytic constraints.

Assign all gaps below N in advance by separate unbiased boxes,
so only four new boxes from N through 16N need be sampled for
the expectation just taken. In each large box of scale M require
simultaneously for all prefixes and every real t
  |sum_{M<=p<=y, p<2M} (epsilon_p-m_p) p^(-it)|
       <= C sqrt(M (log M + log(2+|t|))).                         (2)
This has failure probability O(M^-12) for an absolute C by the
bounded independent sum inequality for each real and imaginary
part: take a mesh of spacing M^-3 in each unit interval of t,
at most 2M prefixes, then sum the polynomial tails in the integer
interval index and use the deterministic O(M log M) derivative.
It applies also in gap boxes with m_p=0. The trivial shell bound
O(X^2 log^C' X) makes failure negligible for the four new boxes.
Therefore a good realization attains (1) with a smaller constant.
Continue inductively, using arbitrary signs in finitely many
initial boxes. The resulting sequence and chosen means are fixed
once and for all, and satisfy the deterministic estimates (1),(2).

## 2. The deterministic bias has small Mellin transform

For clarity let D be a selected X and Q=D^(1/5). Uniformly for
sigma in [1/2+eta,2] and t real the full marked block satisfies
 |sum_p m_p p^(-sigma-it)|
   << D^(1/2-sigma) log^2 D
       + Q D^(-sigma) log^2 D log(3+Q+|t|).                     (3)
To see this remove the factor theta D^(-sigma-it)/log D,
write the cosine as two exponentials and replace the primes
weighted by log p by von Mangoldt at error O(sqrt D log^2 D).
For each sign use the compact smooth test
    w(x)=b(x)x^(-sigma-it) e(+/- 2 z0 Q x).
The omitted constant phase has modulus one. Its Mellin transform
at s=a+i gamma, -1<=a<=1, is O(Q^-1/2) uniformly by the second
derivative test in log x, and O_j((1+|gamma-t|)^(-j)) for
|gamma-t|>100 Q by repeated integration by parts (fixed support).
Mellin inversion against -zeta'/zeta shifted from Re s=2 to -1
therefore gives a pole term O(D/sqrt Q) and, by RH, a total zero
term O(sqrt(D Q) log(3+Q+|t|)): use the O(log(3+|gamma|)) zero
count per unit interval with multiplicities. The remaining line
costs O(D^-1 sqrt Q log(3+Q+|t|)), by the functional equation.
The shift uses standard heights avoiding zeros, with the compact
test rapidly decreasing for fixed t; no trivial zero is crossed.
Reinserting theta yields (3).

## 3. Analytic verification

By (2) and partial summation the centered prime series converges
locally uniformly for sigma>1/2, of size O_eta(sqrt(log(3+|t|)))
in the indicated strip. By (3) the bias series grouped in full
boxes also converges locally uniformly. The first term of (3) is
summable; the second divided by log(3+|t|) has summable majorant
O_eta(D^(-.3-eta) log^3 D) and for each fixed finite box its true
contribution divided by log(3+|t|) tends uniformly to zero by
the trivial finite bound. Equivalently, discard finitely many
initial boxes, take the limsup, then increase that cutoff.
Thus the total prime series is o_eta(log(3+|t|)).
The higher Euler logarithm terms converge absolutely and uniformly
on these strips; the extra factors p/(p+1) change the first prime
series by an absolutely convergent correction. Exponentiation
establishes all analytic claims, agreeing with the ordinary
Dirichlet series on Re s>1.

The construction does not contradict the true target. It shows
that generic squarefree multiplicativity plus subpower analytic
growth and a zero-free open half-plane do not by themselves give
a uniform log-square estimate for this coprime signed shell.

