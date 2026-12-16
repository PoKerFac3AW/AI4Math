# A joint shallow sieve and simultaneous dualization of long slots

Paper argument for the nonprincipal expression (34) in
SharpDistinctAliases, using the mask freezing and HB expansion of
SharpRoughBands. No GRH. This is an alternative to the rough-band
recursion: do NOT impose its original rough restriction as well.
Write L=log N, J=log(2L), A=N^a the prime scale, H=N^h,
a=(1-h)/2+o(1), .19<=h<=1/3+o(1), H<=4A. All power margins
are fixed. In an HB term take boundedly many smooth exponent bins
as in SharpRoughBands. Denote their upper exponents by x_i and
choose bin widths <=gamma, for sufficiently small fixed gamma.
There are boundedly many slots, including all Mobius variables, and
at most one factor log. The latter costs L once. For Mobius slots
keep the original upper bound .01 and the original hard cutoff.

One may choose for each free or log slot either length exponent
       x_i                       (direct)
or     max(0,a-x_i)+10 gamma      (dual).                          (1)
The Mobius slots use their actual upper exponents x_i. A free slot
above a+10 gamma makes the term negligible by itself. With these
lengths, if one can choose finitely many subproducts of the slots,
allowing repetitions, with weights w_j>=0 such that
 * every slot occurs with total weighted multiplicity 1,
 * each subproduct has total exponent <=2a minus a fixed margin,
 * sum w_j <= 3/2,
the nonprincipal contribution is
                     O(A sqrt(N H) L J).                           (2)
Here use SharpTranslateFourth and the low-H fourth moment from
SharpRoughFour, as appropriate. For sqrt(A)/L^4<H<sqrt(A) allow a factor L^(1/4) in (2)
when using a fourth moment; see the aggregate bound below. Summing through
A<=sqrt(N/H)/J gives the required aggregate cost in this region.

Example: four smooth free weights at exponents 1/4+O(gamma) with
any bounded number of remaining slots of total weight O(gamma).
For .19<=h<=1/3+o(1) each dual weight is at most .155+O(gamma),
so their total is <=4a-1+O(gamma)<2a with fixed margin. Take one
subproduct containing all slots and weight 1. This application
requires only the SECOND moment of the shift, from orthogonality
or Poisson (H<=4A). It covers the four balanced free case in the
actual joint arithmetic expansion, not a product of four arbitrary
rough sequences. The criterion is not asserted for all partitions.

## 1. Exact sieve on the product and separation across slots

Choose psi smooth, supported in (-gamma,gamma), psi(0)=1. Insert
       Z(n)=sum_{d|n} mu(d) psi(log d/L)
on the full Lambda input, before expanding HB. This preserves all
primes on the frozen support n>=N/(2L^2); any errors at higher
powers cost O(H sqrt(N) L^C) by the progression count in
SharpRoughWhole, since on a power |Z| is bounded. Subtract the
principal and nonunit terms on this whole input as in
SharpRoughBands section 4, not term by term.

Use psi(x)=integral psiHat(t) exp(i t x) dt with normalization
absorbed into psiHat. At each prime p write z=p^(it/L). For k
slots, the generating function of sum_{d|product n_i} mu(d) d^(it/L)
in their p-adic valuations is
 [1+z(prod_i(1-T_i)-1)] prod_i (1-T_i)^(-1).
Separate this as
      C_p(T,z) prod_i (1-z T_i)/(1-T_i),
 C_p=(1+z(prod_i(1-T_i)-1)) prod_i (1-z T_i)^(-1).
The correction coefficient at valuations e_i, total E>0 and
support size r, is exactly
      z^E + sum_{j=1}^r (-1)^j binom(r,j) z^(E+1-j).
It vanishes if r=1. Otherwise every z exponent is at least
max e_i, and the coefficient is O_k(|1-z|), by cancellation
at 1 after extracting z^(E+1-r).

Expand only the correction into a vector of integers m_i dividing
the respective slots, writing n_i=m_i v_i. The remaining v_i get
the separate factors sum_{d|v_i} mu(d) d^(it/L). After integration
against psiHat(t), one may impose m_i<=N^gamma and multiply EACH
slot divisor weight by a smooth cutoff theta(log d/L), one on
[0,gamma] and zero above 2 gamma (extend smoothly with compact
support below zero too). Indeed on expanding all local polynomials,
the argument of psi has exponential at least each m_i and each d
when exponentiated with base N. Every discarded term was zero.
This justification is made before absolute values and uses only
finite sums. Write C(m,t) for the product of correction coefficients.
The cost in the normalized Mellin expansion is
        sum_m |C(m,t)| / sqrt(prod m_i) <<_k (2+|t|)^O_k(1).        (3)
In the Euler product the E=2 term costs O_k(|1-z|/p); higher
degrees cost O_k(p^(-3/2)) by polynomial growth of compositions.
Use |1-z|<=min(2,|t| log p/L), partial summation of the elementary
Chebyshev bound up to exp(L/(1+|t|)), and Mertens above, to obtain
a log of the product O_k(1+log(2+|t|)). Repeated prime powers and
primes shared by different slots have NOT been deleted.

## 2. Mellin and one free slot

Separate the frozen profile F(n/N) by Mellin inversion on the
one-half line as in SharpRoughWhole: apart from sqrt(N), its
absolute cost is O(J). The common slot weight is now n_i^(-1/2-i u)
times a smooth function of log n_i/L with fixed support and smooth
norms. The normalized logarithm can be included there. We may
restrict |u|<=N^gamma with negligible total error by log-variable
integration by parts, as the original profile has derivatives
bounded by log powers per order. The fixed exponent bins have
bounded derivatives independently of N, including an extension
through zero if necessary. Remove the outside factors
chi(m_i) m_i^(-1/2-i u), using (3). Direct slots already have
the required length. In a dual slot suppress its subscript and put
       lambda_t(d)=mu(d)d^(it/L) theta(log d/L).
For a nonprincipal character modulo p~A the exact slot is
 sum_d lambda_t(d) chi(d) d^(-1/2-i u)
           sum_{j>=1} chi(j) j^(-1/2-i u) W(log(m d j)/L).
Apply Poisson to j, with the smooth function extended by zero to
nonpositive inputs. The Gauss prefactor is tau(chi)/p of modulus
1/sqrt(p), and the modes are nonzero integers l with conjugate
character. We may restrict, by a smooth redundant cutoff,
       |l| <= N^(max(0,a-x_i)+6 gamma).
Indeed physical length is at least N^(x_i-4 gamma) since
m<=N^gamma, d<=N^(2 gamma). Repeated integration by parts in the
physical variable on doubled intervals handles |u|<=N^gamma
and all larger modes with a power gap. The cutoff can be chosen
one up to exponent max(0,a-x_i)+5.5 gamma. If x_i>a+10 gamma
all modes are negligible. The one-slot errors here and below
can be made smaller than any fixed inverse power after summing the
polynomially many parameters, by (3) and the fixed slot count.

For each sign of l, write l now positive. Fourier inversion of W
in its log argument gives the Fourier integral at frequency +/-l/p
as the integral over v with weight WHat(v) of
    (m d)^(iv/L) (l/p)^(-1/2+i u-i v/L) G_+(u-v/L)
or the analogous G_-. Here
    G_±(t)=Gamma(1/2-i t) (2 pi)^(-1/2+i t)
                                   exp(∓i pi (1/2-i t)/2).
These functions are bounded by the gamma reflection identity.
The formula follows rigorously by damping the integral with
exp(-epsilon x), evaluating the gamma integral, and passing to
the limit. Its modulus after removing (l/p)^(-1/2) stays bounded
uniformly since the damped complex argument has angle <=pi/2
in absolute value. The original W has compact physical support.
The v integral has bounded absolute cost independent of u.

Put u'=u-v/L. After removing scalars of modulus <=O(1), including
the Gauss factor times sqrt(p), the absolute value inside is
 |sum_d lambda_t(d) chi(d) d^(-1/2-i u')|
       times |sum_l W0(log l/L) conj(chi(l)) l^(-1/2+i u')|.
Conjugate the ENTIRE second polynomial only inside its absolute
value. We get the modulus of an ordinary chi polynomial on n=d l
with coefficients
 n^(-1/2-i u') sum_{d|n} lambda_t(d) W0(log(n/d)/L),              (4)
supported through exponent max(0,a-x_i)+8 gamma. This step does
not assert any pointwise signed replacement before absolute values.
All slot polynomials now have a COMMON character orientation and
their coefficients (for fixed continuous variables and m) do not
depend on the modulus. All copies of a repeated slot may use the
same polynomial in the moment estimate.

## 3. Coefficient masses and the prime-modulus sieve

For (4) retain the redundant hard support on n. Expand theta and
W0 by Fourier inversion in the log variables. For each resulting
mode the modulus of the inner divisor sum is
                   prod_{p|n} |1-p^(i b/L)|,                         (5)
where b is t plus a signed sum of mode parameters. The same applies
to the direct coefficients, including a Mobius slot: its extra
factor mu(m_i v_i) and its cutoff are bounded individually by 1.
These expansions have finite cost against any fixed polynomial
in the mode parameters. Constraints n_i in direct slots do not
depend on p or chi.

For any fixed number of such coefficient sequences and repetitions
in a subproduct, its squared coefficient mass is at most polynomial
in 2+max|b|. Indeed the absolute convolution coefficient at n,
after removing 1/sqrt(n), is at most tau_k'(n) times the product
over primes dividing n of
        C_k' min(1,(1+max|b|) log p/L),
where k' now counts slots with repetitions. At each prime at least
one factor in (5) occurs; the others cost at most 2 each. Sum
squares by an Euler product as in (3), using convergence of the
degree >=2 tails. Moreover the mass restricted to n divisible by
some p<=A^(gamma'/J), for any fixed gamma'>0, is
                     O(poly(2+max|b|)/J^2).                          (6)
Indeed sum the local cost bounded by a constant times
(1+max|b|)^2 (log p)^2/(p L^2) over that prime range; use Chebyshev
and partial summation. Both statements persist for the original
coefficients by Minkowski and the rapid Fourier weights.

Use dmu=sum_{p~A} log(p)/(p-1) sum_{chi nonprincipal}. For each
subproduct with the length margin in (1), the integrated squared
norm is O(A poly(2+|t|)). Use SharpPrimeModulusSieve on (6), whose
loss J is absorbed. On its complement use SharpRoughPrimeSieve
section 7 with fixed base exponent and moving parameter c J for
sufficiently small c; choose the constant gamma' in (6) large
enough to give the required roughness there. This costs no J.
Hölder on the subproducts with reciprocals w_j/2, and on the
true translate with reciprocal 1/4, inserting a constant if needed,
proves (2) after integrating the Fourier profiles and (3). For
the translate fourth moment, H>=sqrt(A) is covered by
SharpTranslateFourth. For H<=sqrt(A)/L^4 the direct
product-count bound there or SharpRoughFour suffices. In between,
the argument of SharpTranslateFourth for k=A/H<=sqrt(A)L^4
needs care for nonzero multiples: the direct fourth moment instead
has at most O(1) prime divisors per nonzero product difference
but a log from prime weights. Alternatively restrict use of this
criterion to the two proved ranges and use the following observation.

For the intermediate interval alone take its direct fourth moment
with bound O(A H^2 L), by the product count. At fixed h with
A within the transition strip sqrt(M)/L^C to sqrt(M)/J this
intermediate interval requires |5h-1|<<log L/L. Thus only O(J)
doubled H shells are involved. On summing geometrically in A the
additional L^(1/4) loss on these O(J) shells fits O(N L^2)
in aggregate. This interpretation of (2) in the intermediate
window is an aggregate statement, not a loss-free pointwise
fourth moment. The four-slot example above is pointwise throughout.
