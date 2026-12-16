# Deep rough mirror packets: all fixed prime shapes below X, without a length barrier

Paper result under ordinary RH. Use the exact continuous middle-band
integral of BlueMirrorAssembly, X=N, L=ceil(log(2X)). Write l=log X
and x_p=log p/l. Fix constants 0<ε,δ<1/10. Take a smooth packet
                        b'_q = b_q ω(q)
on the original coefficients. Specifically, on squarefree q with
k prime factors let ω(q) be a fixed smooth symmetric function of
(x_p)_{p|q}, supported where
         all x_p>=ε,        1/2+δ <= sum x_p <= 1-δ.             (1)
Sum over any fixed selection of such k; automatically k<=1/ε.
The precise claim is that for every smooth doubled shell T~X alpha,
                 X^.55<=T<=X,
the simultaneous positive energy of this packet is O_{ε,δ,ω}(X L).
Accordingly one may include its reflected square and its product
with the 4/7 square-root-side packet of VaughanMirrorFourSevenths,
at combined cost O(X L^2) over such shells. The lcm>X or >X L^.05
subtraction is justified in section 4. One can take all smooth
profiles supported for example near .2857+.2857, .2857+.14285+
.14285, or four times .14285. All denominators in (1) are allowed,
even when q>T^.9. This addresses actual rough arithmetic packets,
NOT all integers of those lengths, and NOT a componentwise estimate
for smooth unrestricted HB variables. One may subtract the overlap
by using a fixed packet above all the desired small cutoffs, or
by taking a linear combination with smooth log-scale transitions;
there is no conclusion for arbitrary nonsmooth multipliers.

## 1. Physical to Mellin transfer with no extra logarithm

Put C(n)=sum_q b'_q c_q(n) and
          A(s)=sum_q b'_q prod_{p|q} (p^(1-s)-1).
Then sum C(n)n^(-s)=ζ(s) A(s) on Re s>1, and A(1)=0.
The positive energy is, up to negligible cutoff tails,
  integral_{m~T} |sum_n C(n) a(n) e(-m n/X)|^2 dm/T,               (2)
where a(n)=chi(n) exp(-n/X) as in BlueMirrorAssembly.
Use a smooth interpolation w(n/X) with error O(L^2/X) as in
VaughanMirrorSquare section 1, interpolating a itself, not its square.
Its support is in [1/(2L^2),3], |w|<=1, and finitely many derivatives
of sufficiently high order have fixed log-power bounds. Since
|C(n)|<=X^o(1) on this physical range by the divisor expansion,
this alteration costs O(X^o(1)) in amplitude.

Mellin inversion of w(y)e(-m y), moving to Re s=1/2, gives
 sqrt(X)/(2 pi) integral ζ(s) A(s) X^(it)
                [integral w(y)e(-m y)y^(-1/2+it)dy] dt,   s=1/2+it.
There is no pole, and A has polynomial size on the strip.
We may truncate to T/L^4 <= |t| <= 100 T with negligible error:
outside, on the support of w the logarithmic derivative of the
phase has modulus >> (T+|t|)/L^2 (use m in [T/2,2T]).
Repeated integration by parts in log y gives any fixed power
of decay needed up to log costs. Enlarge the m integral of the
truncated transform to the full real line. Ordinary Plancherel
in m followed by Plancherel in log y, using |w|<=1, bounds (2) by
   O(X/T) integral_{T/L^4<=|t|<=100T} |ζ(s) A(s)|^2 dt + O(X^o(1)).
Thus the desired input is O(T L), not O(T) and not O(T L^2).

## 2. A microscopic prime packet with ζ-weighted moments

For fixed smooth V supported in [ε/2,2] put
      P(t)=sum_p V(x_p) p^(-1/2-it).
For fixed integer k>=1, |v|<=T/(4 L^4), we claim
  integral_{T/L^4<=|t|<=100T} |ζ(1/2+it)|^2 |P(t+v)|^(2k) dt
                    <<_{V,k} T L.                                 (3)
The shift can be changed independently in finitely many factors
by Hölder with the COMMON positive measure |ζ|^2 dt.

First use the Guinand–Weil formula, for example Carneiro and Chirre,
https://arxiv.org/pdf/1702.04099 Lemma 4, with a Schwartz test
h(l(y-t-v)) and Fourier transform of h supported on the positive
axis chosen as V(2 pi x)/(2 pi x). The formula extends to complex
tests by linearity (split into real and imaginary parts on the real
axis and extend by reflection). With the Fourier convention e(-xy),
the prime sum is P(t+v) up to sign and an absolute constant.
Prime powers of exponent >=2 cost O(1): for squares sum 1/p on
[X^(ε/4),X], and higher powers are absolutely summable. The gamma
term costs O(1) by the log bound and the 1/l scaling. The pole terms
are negligible: the compact Fourier support gives at most a fixed
power of X times arbitrarily high inverse powers of |t+v| by
integration by parts, and |t+v|>>T/L^4. By RH the ordinates γ
are real. Hence
      |P(t+v)| << 1 + sum_γ (1+|l(γ-t-v)|)^(-4).

Use a real nonnegative bandlimited majorant H(y) for (1+|y|)^(-4)
of arbitrarily small fixed bandwidth. For instance use a large
constant times the sum of two fourth powers of sin(b y)/(b y),
one shifted by pi/(2b), with b small depending on k. The lower
bound follows from sin^4+cos^4>=1/2. This entire function has
the strip decay required in the formula. Take the bandwidth so
that the prime-power cutoff of H(l(. -t-v)) is <=T^(1/(20k))
for all T>=X^.55. Its pole terms are bounded by direct evaluation,
and its gamma term is again O(1). A second application of the
formula gives
       |P(t+v)| << 1+|B(t)|,   B(t)=sum_{n<=T^(1/(20k))}
            β_n n^(-1/2-it),      |β_n|<<_k Λ(n)/l.
The negative frequencies are conjugate since H is real. Crucially
the long prime packet was majorized BEFORE taking powers.

For completeness the classical Riemann–Siegel main sum gives
 |ζ(1/2+it)| <= 2 |sum_{m<=sqrt(|t|/(2 pi))} m^(-1/2-it)|+O(1)
on this range. The k-th power of B has length T^.05; multiply by
this main sum (or by 1). The resulting coefficients at n, after
removing n^(-1/2), have total absolute representation weight O_k(1):
 sum_{d_1 ... d_k | n} prod_i Λ(d_i)/l
                <= (sum_{d|n} Λ(d)/l)^k=(log n/l)^k.
Here n<<T^.55 and the free m is uniquely determined by the d_i.
Each representation has only a single moving-threshold interval
on each sign of t. In the squared integral the diagonal thus costs
O(T log T); on n!=n' integrate the phase on intersections of such
intervals at cost O(1/|log(n/n')|). Summed with (n n')^(-1/2)
this is O(T^.55 log T), by the harmonic sum near the diagonal
and the trivial bound away. This proves (3), also with no packet.

## 3. Exact b_q, not a substituted local model

For squarefree q the exact positive logarithm in b_q gives
 b_q = μ(q)/q  (1/(2 pi i)) integral_(1)
       (3X/q)^z  prod_{p|q}(1-p^(-1-z))^(-1) dz/(z^2 ζ(1+z)).
Move to Re z=-1/4 using RH and the classical Littlewood bound
1/ζ(3/4+iu)<<_ν(2+|u|)^ν for every ν>0. The residue is μ(q)/φ(q).
For the residue and the remaining integral the factors at each
prime in A(1/2+it), up to a common sign, are
          (p^(-1/2-it)-p^(-1)) (1-p^(-1-z))^(-1),                  (4)
where z=0 for the residue. The correction from replacing the last
factor by 1 in a SINGLE prime sum is absolutely bounded uniformly:
sum_p O(p^(-5/4))<infinity. The p^(-1) term also has bounded sum
on the fixed log-scale support, by Mertens. All higher powers of
the entire prime factor in (4) have bounded absolute prime sum,
by the same argument at power 2 and convergence thereafter.

Here are the separations ensuring those single-prime observations
can be used without losing arithmetic cancellation. Work with
ordered distinct tuples at cost 1/k!. For z=-1/4+iu the real
factor (3X/q)^(-1/4) can be incorporated into the smooth profile
in x_{p_i}. All its fixed derivatives there are uniformly bounded
because sum x_{p_i}<=1-δ; the factor is <=X^(-δ/4). Fourier-expand
the resulting smooth profile in its k variables, retaining independent
smooth one-variable cutoffs supported inside [ε/2,2] and identically
one on the projection of the original support. The modes have
uniform arbitrarily rapid decay, with twists p^(i b_i/l).
Retain q^(-iu) as unit twists as well. For the residue do exactly
the same with no common twist and the original weight. Exclude
repeated primes by the finite partition-lattice inclusion-exclusion.
A singleton block gives one P(t+v) plus an O(1) error by (4);
larger blocks cost O(1) absolutely. For |u|<=T/(10 L^4)
and |b_i|<=T/(10 L^4), the shifts all satisfy (3). Thus by (3)
and Minkowski the combined weighted L2 norm in t is O(sqrt(T L)),
since the absolute vertical integral of
             (2+|u|)^ν / | -1/4+iu |^2
is bounded for small ν. The outside Fourier modes are negligible
even with the crude polynomial bounds for separated prime sums.

For |u|>T/(10 L^4) use the ORIGINAL unseparated finite q sum.
Its absolute value before the z denominator and reciprocal ζ
is O(X^(.5+o(1))) by (1),(4). Thus the vertical tail in A(s)
is O(X^(.5+o(1)) T^(-1+ν)), bounded for ν sufficiently small.
The same ζ second moment as in section 2 suffices. This proves
the claimed estimate for (2). The two explicit-formula steps use
ζ zeros only under ordinary RH and do not assume a pair law.

## 4. Including the lower lcm cut

For the two-packet Hermitian majorant use the preceding result
and Cauchy, then return to the signed square exactly as in
VaughanMirrorSquare. Consider its shallow off-diagonal correction
with lcm<=X L^.05 and at least one packet satisfying (1); the
other factor can be another such packet or the interval
Q<q<=T^(4/7-eta). Write q=g u<q'=g v, D=g u v.
Nonempty overlaps imply X/L^3 << D <= X L^.05. Consequently
 g>>X^δ/L^.05,  u,v >> X^δ/L^3
after reducing δ if necessary: g=q q'/D and u=D/q',v=D/q.
These inequalities use that BOTH denominators exceed Q.
We may therefore use the reciprocal-phase argument of BlueMirrorG
directly, with a high but fixed derivative order.

For precision, fix u,v,a,a' with k=av-a'u nonzero and
|k|<<L^3.05. Open both b weights with their harmonic sums as
in BlueMirrorG; sum on g, first removing BV factors. The additional
smooth packet weights can be Fourier-separated by log-prime
coordinates in their original supports. Since (g,u)=(g,v)=1 on
the nonzero terms, assign each of the at most 1/ε prime coordinates
of a marked denominator to g or its complementary factor. This
is exact on the coprime support, with the usual finite counting
factors, and leaves bounded g-only coefficients independent of
u,v,a,a'. The other restrictions are individual or intervals
as in BlueMirrorG. Expand the remaining (g,u v a a')=1 by
divisors; the divisor count is X^o(1). For divisors >X^κ0 use
the trivial g count O(G X^(-κ0)) for a sufficiently small fixed
κ0>0. For smaller divisors retain the condition on g, dropping
the outside divisibility after absolute values and summing at
most X^κ0 choices.

Here is the required uniform version of (E) in that note,
for arbitrary bounded coefficients c_g, and 1<=a0<=2U:
 sum_{u~U} max_I |sum_{g in I} c_g e(X a0/(g u))|
                          << U G X^(-ρ)
with some ρ(δ)>0. Use the dyadic interval tree, Cauchy and
the off-diagonal u sums as there. Pairs with
|g-g'|<=G X^(-δ/4) have relative count O(X^(-δ/4)+1/G).
For all others the reciprocal phase has scale
    F=X a0 |1/g-1/g'|/U,     X^(δ/2)<<F<<X^2,
by D<=X L^.05 and V>>X^δ/L^3. Choose fixed integer r>8/δ.
For the r-th derivative on u~U the size λ is comparable to
F/U^r, hence λ<<X^(-2) and U^r λ>>X^(δ/2). The classical r-th
derivative bound (or Heath-Brown, https://arxiv.org/pdf/1601.04493
Theorem 1) saves a fixed power, uniformly over intervals as in
MirrorBeyondProduct section 3. The interval tree costs only logs.
Choose κ0<ρ/2. For a>=u use a=i u+a0, retaining e(X i/g) in c_g
for fixed i; in every case v has O(V/U) choices given u,a,k
because (a,u)=1. These are exactly the counts in BlueMirrorG
and the resulting power absorbs all log factors. The diagonal
is covered by BlueMirrorAssembly. This proves the asserted lcm
compatibility. There is no claim that arbitrary HB free slots
obey the prime packet estimate, or that the complementary integers
with very small prime factors have been handled.

## 5. Variant under the independent global cutoff averages

Use SharpMirrorSmoothGlobal section 1 for the WHOLE mirror identity,
replacing b_q on both sides by b*_q before selecting terms. Then
the lower restriction T>=X^.55 throughout this note can be replaced
by T>=X^τ for ANY FIXED τ>0. Constants now depend on τ.
This is not a statement about the original unaveraged b_q on the
new lower shells. No change of (1) or the integer taper is needed.

Indeed in section 1 take the number of derivatives depending on τ.
The nonstationary tails are still arbitrarily small since T is a
fixed power. In section 2 choose the prime cutoff bandwidth of the
second test sufficiently small relative to τ/k. The first test has
arbitrarily rapid decay on horizontal lines after extracting a
fixed power of X, so that its pole errors stay negligible. The
main change in section 3 is multiplication inside the z integral
by
                    int W0(r) (r/3)^z dr.
Its value at zero is one and it has arbitrary fixed inverse powers
of 1+|Im z| on the shifted line by integration by parts. Thus even
the crude X^(.5+o(1)) bound on the vertical tail is harmless.
For the overlap with the short interval packet, all previous
4/7 estimates are uniform on replacing 3X by rX in either
logarithm with r in [5/2,3], so averaging independently is valid.
The shallow lcm subtraction in section 4 is similarly uniform.
This widens the common set of shells without assigning the old
coefficient to a task proved only for the new one.
