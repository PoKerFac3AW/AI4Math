# Sliding-block removal of every prime-power modulus above N exp(-L^(2/3))

This is an ordinary RH paper reduction extending LogResidueBridge.md.
The exact finite signed conversion in each block is already checked by
BlueLogResidue.log_residue. The estimates below are not formalized.
All constants can depend on the fixed smooth weight w, not on N.
Use the same u, D, M=2N, L=log(2N) as in that note, extended by zero on Z.
Take H=floor(N exp(-L^(2/3))) for sufficiently large N.
One may equally take any fixed positive multiple of L^(2/3) in the exponent.

## 1. Long windows are already within budget

Write W_h(f;x)=sum_{x-h<n<=x} f_n, V_h(f)=integral_R |W_h(f;x)|^2 dx.
Uniformly for real 1<=h<=2N we have
  V_h(u) << N h (1+log(4N/h))^2.                                    (1)
Here is the justification at the endpoints. For z_n=Lambda(n)-1 at
positive integers, zero elsewhere, only 0<=x<=4N is needed. For x>=h
the Selberg/Saffari--Vaughan RH bound applies to psi(x)-psi(x-h)-h,
with an additional pointwise O(1) for the fractional parts. See
Goldston--Suriajaya, https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf
and Saffari--Vaughan Lemma 7. For x<h use the RH mean-square prefix
integral <<h^2 for h>=1. For 0<h<1 the L2 square costs O(N h L)
by disjointness, also bounded by the right side of (1).
Partial summation gives
 W_h(u;x)=w((x-h)/N) W_h(z;x)
     + integral_0^h [w'((x-s)/N)/N] W_s(z;x) ds
for 0<=x<=4N, extending w by 1 on negative arguments. Minkowski and
integral_0^h sqrt(s)(1+log(4N/s))ds << h^(3/2)(1+log(4N/h))
give (1). Outside that x range the weighted window is zero.
Consequently integral_H^(2N) V_h(u) dh/h^2 << N L^2; here the cube
of log(4N/H) is precisely of size L^2.

## 2. Centered blocks, with no factor N/H lost

For an integer offset b=0,...,H-1 partition Z into full blocks
 I={b+jH,...,b+jH+H-1}, j in Z. Work only with blocks meeting [1,2N].
Set S_I=sum_I u, P_I=sum_{n in I,n>=1} w(n/N)Lambda(n),
 v_I(n)=1_I(n)(u_n-S_I/H). All blocks have length H even at the ends.
Averaging offsets uniformly, every interval of H consecutive integers
occurs once across all offsets, so exactly
  E_b sum_I S_I^2=V_H(u)/H << N (1+log(4N/H))^2.                       (2)
At h<=H, a window contains indices in at most two blocks, up to null
endpoints. For f_I=1_I S_I/H, the count in a window is <=2h when
h>=1, on support of length at most 2H. Hence
  integral_1^H V_h(f_I) dh/h^2 <= 8 S_I^2.
By Cauchy at most a fixed factor is lost when combining the two blocks
and their means. Thus
  integral_1^H V_h(u) dh/h^2
   << E_b sum_I [S_I^2 + integral_1^H V_h(v_I) dh/h^2].               (3)
Since sum v_I=0, the distance term in LogResidueBridge (2) is
nonpositive, and each integral on the right is bounded above by
  D_I + psi(H) D_I - sum_{d<=H} Lambda(d) E_{I,d},                    (4)
where D_I=sum v_I(n)^2 and E_{I,d} is the sum of squared residue-class
masses of v_I modulo d. Translation into range H changes no such
energy. Thus all moduli d>H have disappeared; this is not a truncation
of a signed sum without a tail estimate.

## 3. Aggregate local projection without a block-count loss

Define R_{I,p^k} by removing the two group means within E_{I,p^k}
as in LogResidueBridge section 3, using the ACTUAL integer residues.
Let U_{I,p}=sum_{n in I,p|n} v_I(n). Since total mass is zero,
 E_{I,p^k}=R_{I,p^k}+ (p U_{I,p})^2/[p^k(p-1)].
The bounded variation of w on every I, including its zero extension
through the left endpoint at n=0, gives
 sum_{n in I, n>=1, p|n} w(n/N)= (P_I-S_I)/p + O(1).
The prime powers contribute at most L; subtracting the block mean
costs S_I/p+O(|S_I|/H), by counting multiples. As |S_I|<=O(HL),
 p U_{I,p}=-P_I+O(pL).
The mixed error in the weighted projection is O(P_I L^2) and the
squared error is O(H L^2), exactly as in LogResidueBridge (5).
There are O(N/H) active blocks, sum P_I=O(N), max P_I=O(HL).
The coefficient tail when replacing the prime-power sum through H by
 C=sum_p log p/(p-1)^2
costs O((L/H) sum P_I^2)=O(N L^2). Hence uniformly in b,
 sum_I sum_{d<=H} Lambda(d)(E_{I,d}-R_{I,d})
     = C sum_I P_I^2 + O(N L^2).
Also sum_I D_I=D-H^(-1) sum_I S_I^2 <= D. Inserting this into
(1)-(4) gives a sufficient signed lower bound for the original sharp
triangle under ordinary RH:
  E_b [sum_I sum_{p^k<=H} log p R_{I,p^k} + C sum_I P_I^2]
            >= psi(H) D - O(N L^2).                                   (5)
Neither psi(H) nor the true P_I may be replaced by a crude main term.
Compared with the full-modulus criterion, (5) reduces the maximal
modulus and the scale of the positive diagonal by exp(-L^(2/3)).
It retains the critical precision O(N L^2). No control of (5) for the
remaining true variances follows just from positivity or long averages.

## 4. Independent parity variant

Separately, for the full-length energy identity (3) of LogResidueBridge.md one can start from u'_n=
1_{n odd}w(n/N)(Lambda(n)-2) for n>=1. Removing the original even
von Mangoldt powers of 2 costs O(log N) in l1, and replacing the
background by 2 times the odd indicator introduces an alternating
sequence of uniformly bounded prefix sums. In the sharp triangle these
cost O(N log N) by Chebyshev, putting the alternating factor inside
the prefix whenever it occurs. For (1) the alternating weighted window
is O(1) at h>=1, supported on O(N) in x, and the removed powers have
window L2 norm O(sqrt h L) by convolution. Thus (1) is preserved.
Before block-centering, odd d>=N give E'_d=D' exactly since two
distinct odd integers in [1,2N) cannot differ by an even multiple of
such d. The possible power of 2 in [N,2N) costs O(NL) as no residue
has more than two indices. This parity variant is independent of the
stronger sliding-block reduction: after block centering the odd support
is no longer automatic, so the local projection for p=2 must be changed
if starting with u'. Use the original u for (5).

