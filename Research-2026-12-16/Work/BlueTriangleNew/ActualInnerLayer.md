# Both pair sums in a stretched-exponential inner layer, opposite long offsets

Paper theorem under ordinary RH. This is a different and stronger
localization than ActualTransverse. Use its S, X, L=log(2X),
f=Lambda-1, integer and rounded-reciprocal averages E. Explicitly
the latter have n=floor(XU/u), U<u<=2U, U>=exp(C L^(2/3)
(log L)^(1/3)), with C sufficiently large. Write
             R=exp(L^(4/5)),    Y=X/R.
Take a fixed smooth real nonincreasing v on [0,infinity), equal
to one through 1/2 and zero from 1 on. Define
   m=n-a-b, m'=n-a'-b', d=a-a', e=b-b'.
Then
 E S(n)^2 =
  2 E sum_{a,b,a',b'>=1; 0<=m,m'<=Y; d>2X/L; e< -X/L}
           f(a)f(b)f(a')f(b') v(m/Y)v(m'/Y)
      + O(X^2 L^4).                                                 (1)
In this residual |d+e|<=Y, since d+e=m'-m. The d cutoff is
hard. Both original inclusive edges retain full weight at m=0
or m'=0. The smooth taper at distance Y IS required.
The result is in signed mean, not at a prescribed integer n;
the residual remains to be bounded. No Dirichlet GRH, pair
correlation hypothesis, or MPR bound enters.

## 1. Preserve the signed low versus high cross

Set t=exp(-1/X), K=1/(1-t e(-alpha)) and
 K_Y(alpha)=sum_{h>=0} t^h v(h/Y) e(-h alpha).
Use P=P_1 of ActualTransverse (AT), with the same upper-only
smooth taper. With the standard Fourier convention e(x)=exp(2pi i x)
write S_Y(n) for the original triangle times the deficit weight
v((n-a-b)/Y) inside the sum. The integrals of P^2 K and P^2 K_Y
against e(n alpha) give t^n S(n), t^n S_Y(n) respectively.

Use disjoint doubled shells T<=X|alpha|<2T, T=1,2,4,... on the
unit circle with the first extended through zero. On these shells
   |K|+|K_Y| << X/T,
   |K-K_Y| <<_j (X/T) min(1,(R/T)^j)                               (2)
for every fixed nonnegative integer j. The first bound is by
variation or trivial summation. For the second extend the sequence
exp(-h/X)(1-v(h/Y)) by zero on negative h. Its (j+1)-st derivative
as a smooth real function has L1 norm O_j(Y^(-j)) by Leibniz.
The same bound holds for summed absolute integer differences of
order j+1 by averaging the derivative over unit shifts. This
proves (2) by discrete summation by parts. There is no boundary
cost from h=0 because the difference is identically zero there.

For any of the three kernels put G_T=1_shell(T) P^2 times that
kernel, and write F_T(n) for the Fourier coefficient. AT (2)-(3)
give, with M_T=1 for K or K_Y and M_T=min(1,(R/T)^2) for K-K_Y,
  ||G_T||_1 << X log^2(2T) M_T,
  ||G_T||_2^2 << X^3 log^4(2T) M_T^2.                               (3)
These estimates apply even on the innermost shell.

Consider the difference S^2-S_Y^2 as the product of the
difference and sum. First use any nonnegative center weights
of supremum plus total variation O(1/X) over the ordinary
integers from floor(X/2) to X. Include exp(2n/X) in these
weights to restore the undamped products. For two shell
indices T,V within a factor 4 use Cauchy and Parseval on
the two coefficient sequences with (3), taking T on the
difference side. The entire cost is
 X^2 sum_T log^4(2T) min(1,(R/T)^2)
                   << X^2 (log(2R))^5 << X^2 L^4.                  (4)
For V>4T or T>4V do NOT take absolute values of coefficients
before the center sum. For either sign between the frequencies,
their sum or difference modulo one has distance at least
max(T,V)/(2X) from zero by the reverse triangle inequality for
the circle metric. Partial summation in n costs O(1/max(T,V)).
Hence the total cross cost by (3) is
   << X^2 sum_{T,V} log^2(2T) log^2(2V)/max(T,V) << X^2
where T,V are dyadic. Thus there is no Cauchy loss against the
full RMS at much larger frequencies.

For rounded samples expand the product before using
ActualRoundedTransfer (1) with the multiplier exp(2 floor(X/v0)/X),
v0=u/U. Its norm and variation are bounded. The total absolute
Fourier cost from (3) is O(X^2 L^6). Thus the quadrature error
is O(X^2), choosing C sufficiently large. The continuum weights
are exactly of the allowed ordinary type before restoration.
This proves
              E S(n)^2 = E S_Y(n)^2 + O(X^2 L^4).                  (5)

## 2. Transfer the full short-offset estimate to the inner layer

Theorem (1) of ActualFourOffset (AFO) holds unchanged with
v(m/Y)v(m'/Y) inserted. To avoid any ambiguity check each part.
Use the physical mesh size Z in place of the letter Y in AFO,
independently of the deficit width Y here. In AFO section 1
replace just its kernel K by K_Y. The frequency inequalities
there use only |K_Y|<<1/(1/X+|alpha|), valid by (2); all
window-energy and translated-subtraction bounds are unchanged.
The subtracted translate now uses, for s=n-r_i,
       A_Y(s) = sum_{1<=b<=s} f(b) v((s-b)/Y)
in place of the ordinary prefix A(s), zero at s<=0. With
v_j=v(j/Y), partial summation gives exactly
       A_Y(s) = A(s) + sum_{j>=1} (v_j-v_{j-1}) A(s-j).
The weights have absolute sum at most 2 including the first.
Hence ActualSharpWindow (7) and Minkowski still give
        E |A_Y(n-r)|^2 << X
uniformly in nonnegative integer r, also for rounded centers.
The same replacement works on the terminal width-one unsmoothed
edge in AFO section 3. This proves the claimed version of AFO,
including its sum-of-squares bound before the moving graph test.

Apply it to the interval |d|<=2X/L, subdivided into a bounded
number of disjoint pieces of length at most X/L, with slope 1.
The leftover has |d|>2X/L, so |d+e|<=Y<X/L forces |e|>X/L
with sign opposite to d. Interchanging primed and unprimed
triangles preserves every weight and swaps the two orientations.
Combining with (5) proves (1). No signed strip is subtracted
after changing its weight without a fresh bound.

