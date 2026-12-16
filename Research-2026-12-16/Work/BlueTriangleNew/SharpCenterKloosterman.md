# Sharp centered triangle: a signed power saving at and above the prime-product transition

This is a paper argument for the real-prime residual in SharpVaughanBridge.md,
not a proof of the full triangle. The estimate on this residual is
unconditional; ordinary RH is used upstream in the sharp reduction. We
apply Bettin--Chandee, Trilinear forms with Kloosterman fractions,
Theorem 1, (1.2), p. 2, https://arxiv.org/pdf/1502.00769 .
No independent Lean verification of that external theorem is claimed.

## 1. Result

Use L=log(2N), M dyadic with exp(L^(2/3))<M<N/L^2 and H=N/M.
The physical cutoff w0(x) is the mask of SharpDistinctAliases section 2,
so w(n)=w0(n/N). Its support lies in [1/(2L^2),2], its supremum is
bounded, and every derivative of order j is O_j(L^(2j)). Write
 e(x)=exp(2 pi i x), W(y)=integral psi(v)e(-v y)dv,
 psi(v)=-b(|v|)/(2 pi i v)
as in SharpVaughanBridge section 4. Thus W is Schwartz with transform
supported away from 0. For doubled prime intervals A<=B, B<=N/(8L^2)
let p in [A,2A), q in [B,2B), both >floor(H/4), p!=q. Set P=AB/N,
R0=max(1,P), and consider the actual ordered contribution
 S=sum_{p,q} log p log q sum_{i,j>=2}
       w0(ip/N) w0(jq/N) W((N-ip-jq)/H).
For every P>0 we have, for every fixed epsilon>0,
 |S| <<_epsilon N^(1+epsilon) H
     [ R0^(17/20) (AB)^(-3/20) B^(1/4) + R0 A^(-1/8) ].           (1)
The two prime masks may include independent bounded coefficients and
arbitrary subintervals. The conclusion does not cover arbitrary coupled
prime restrictions. Whole dyadic boxes within these bounds may be summed.
The two coordinates may also be swapped.

For instance, if A and B are comparable to sqrt N this costs O(N^(1-c))
whenever H<=N^(1/40-delta), delta>0 fixed. More generally write
 A=N^a, B=N^b, H=N^h, rho=max(0,a+b-1).
A fixed positive margin in both
 h+(17/20)rho < (3/20)(a+b)-b/4,    h+rho < a/8                     (2)
gives a power saving over the whole family including logarithmically
many boxes and shells. The range includes prime products genuinely
AB>N. When a=b=1/2+s, s>=0, (2) reads
 h+(33/20)s<1/40,  h+(15/8)s<1/16.
In particular a=b=.51 and h=.005 qualify; the first margin is .0035.
For P near 1 the first condition at h near 0 requires B<A^(3/2)
with a power margin. This says nothing about all large H or all AB>N.

## 2. Exact integer-center Poisson formula

Since p,q<N/(2L^2) on the boxes, weights at i=1 or j=1 vanish,
and nonpositive multipliers vanish too. We can sum both multipliers
over Z. For each integer r=ip+jq, write
 F_r(x)=w0(x)w0(r/N-x),  Fhat_r(t)=integral F_r(x)e(-t x)dx.
All F_r vanish unless 1<=r<=4N. Since p and q are distinct primes,
i is in the single class i=r inverse(p) mod q. Poisson on that class
gives exactly
 S=sum_{p,q} log p log q * N/(pq) sum_r W((N-r)/H)
      sum_{D in Z} e(r D inverse(p)/q) Fhat_r(ND/(pq)).            (3)
Here inverse(p) denotes its inverse modulo q. The positive sign
follows from the translated lattice i=r inverse(p)+qZ with the
negative Fourier transform in Fhat. D is allowed to have either
sign; the coprimality restriction in Theorem 1 excludes precisely
the equal-prime terms from these supported sequences. No smooth
approximation to the discrete center r has been made.

The D=0 contribution is negligible, not by treating it as oscillatory
in p,q. Put f=w0*w0 on the line. The r-sum here is
 sum_r W((N-r)/H) f(r/N).
Insert the definition of W and apply Poisson in r. Its absolute
value is at most
 N integral |psi(v)| sum_k |fhat(N(k-v/H))| dv.
For k=0 the argument has size at least M/2; for k!=0 it has
size >>N|k| as H>L^2. The Gevrey cutoff from SharpVaughanBridge
gives |fhat(t)|<<exp(-c sqrt(|t|)/L) by the two rescalings in w0
and fhat=what0^2. Since M>exp(L^(2/3)), the result is smaller
than every fixed power N^(-C), even with polynomial prefactors.
In the power-saving examples of (2) ordinary fixed-order integration
by parts would already suffice since M is a fixed power of N.

## 3. Nonzero signed frequencies and uniform separation of amplitudes

Separate the signs of D. Write |D| in a doubled interval of scale R>=1.
For any fixed j,C one has uniformly
 |t^j Fhat_r^(j)(t)| <<_{j,C} L^{O(j+C)} (1+|t|)^(-C).
Indeed differentiate under the compact integral, and integrate by
parts up to j+C times at |t|>=1. This also bounds every fixed scaled
derivative in x=p/A, y=q/B, z=|D|/R on [1/2,3]^3 of
  (xy)^(-1) Fhat_r(+-R z/(P x y))
by O_C(L^O(1)(1+R/P)^(-C)), using a fixed number of derivatives.
Multiply by smooth cutoffs equal to 1 on [1,2]^3 and supported inside
(1/2,3)^3; expand on a fixed larger torus. Ordinary integration by
parts gives an absolutely summable separated Fourier series with
sum of coefficient moduli O_C(L^O(1)(1+R/P)^(-C)). In particular
there is no small-frequency saving from R<P; the whole range R<=P
is retained. Each separated mode modifies the three input sequences
by factors of modulus 1 only.

For r fixed and each such mode, apply Bettin--Chandee (1.2) with
lengths A,B,R (up to fixed factors), multiplier +r or -r, and third
variable |D|. Its three l2 norms have product at most
 C L^2 sqrt(ABR). The extra multiplier factor is
 (1+|r|R/(AB))^(1/2) << (1+R/P)^(1/2),
which is bounded up to R=P and affordable by decay above P.
After multiplying by N/(AB), the resulting bound for this R and r
before W is, up to powers of L and (ABR)^epsilon,
 N (1+R/P)^(-C+1/2)
     [ R^(17/20) (AB)^(-3/20) B^(1/4) + R A^(-1/8) ].
Indeed the first term of (1.2) is (RAB)^(7/20)(A+B)^(1/4);
the second is (RAB)^(3/8)(RA+RB)^(1/8). This uses prime weights
as actual coefficients, no independence assumptions on their values.

Sum all doubled R>=1. Below P the positive exponents of R give
geometric summability, and above P take C>=4 and epsilon small.
This also covers 0<P<1. Absorb the fixed log powers by
slightly adjusting epsilon. Finally sum |W((N-r)/H)| over the
integers r, at cost O(H). This proves (1). It uses cancellation
in the actual nonzero determinant modes, keeping the center phase
which would disappear from a conjugated mean square.

## Scope

For a clean split apply (1) on full individual boxes meeting the
criterion, including boxes straddling the cutoff pq=N/log(2L);
apply SharpDistinctAliases on the remaining low-product boxes.
The equal-prime and prime-power contributions are handled upstream.
There is no estimate here for every remaining box. In particular
paying O(H) in the r-sum still limits (2); a pointwise average in
the original integer N was not inserted.

## 4. Complementing (1) by a completion estimate

There is a different bound, most useful for unequal A,B:
 |S| <<_epsilon N^(1+epsilon) H R0 ( A^(-1/2) + (A/B)^(1/2) ).   (4)
In particular this does not require a prime number theorem in progressions.
For each r and signed D != 0 write m=rD. By exact reciprocity,
 e(m inverse(p)/q) = e(-m inverse(q)/p) e(m/(pq)).
The new smooth factor on the right costs at most (1+R/P)^j in each
fixed scaled derivative of order j, absorbed by the decay in section 3.
Separate the smooth amplitude as there, keeping D fixed. It remains to
bound the bilinear form with coefficients of modulus at most one on
the two prime intervals (pull out two logarithms). The O(log(2|m|))
exceptional p dividing m cost O(B log(2|m|)) absolutely. For all
other p, set
 U(q)=sum_{p: p does not divide q} alpha_p e(-m inverse(q)/p).
By Cauchy, the square of the remaining bilinear sum is at most
 C B sum_{q in [B,2B) integers} |U(q)|^2.
The diagonal of the last sum costs O(AB). For two distinct p,p'
the inner sum is over units q modulo Q=pp', and has phase
 e(m(p-p') inverse(q)/Q),  gcd(m(p-p'),Q)=1.
Each whole period sums to the Ramanujan sum mu(Q)=1. A leftover
interval costs O(sqrt(Q) log(2Q)) by completion: each complete
Fourier coefficient is a Kloosterman sum of size <=4 sqrt(Q)
by CRT and the classical prime-modulus Weil bound, and the interval
indicator has normalized Fourier l1 norm O(log(2Q)). Thus the
off-diagonal terms total O(A^2 (B/A^2+A log(2A))). Taking square
roots yields
 O(AB log(2N|D|) (A^(-1/2) + sqrt(A/B))).
On multiplication by N/(AB), summing D with the rapid weight from
section 3 and then r at cost O(H) proves (4).

For a uniform consequence let A>=N^.04, A<=B, AB=N^(1+o(1)),
and H<=N^(.02-delta) for fixed delta>0, uniformly in the family.
If a<=.48 use (4): a/2>=.02, (b-a)/2>=.02-o(1).
If a>=.48 use (1): .15(a+b)-b/4>=.02-o(1), a/8>=.06.
All these boxes and all admissible H together therefore contribute
O_delta(N^(1-delta/2)) for sufficiently large N. This includes
AB/N any fixed power of log N in either direction. No coupled
coefficient cutout is needed. The saving is for the true signed
residual inside the sharp-endpoint reduction, not the full triangle.

