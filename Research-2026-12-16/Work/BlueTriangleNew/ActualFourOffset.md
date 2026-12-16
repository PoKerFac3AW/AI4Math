# Removing the entire short-offset part of the true squared triangle

Paper theorem under ordinary RH. No Dirichlet GRH. This is about
the unrestricted squared triangle itself, not a restriction of
the two original sums to a specified short a or b range.

Let X,L,f,n and the two normalized center measures be as in
ActualSharpWindow (ASW). Thus L=log(2X), f(m)=Lambda(m)-1 for
m>=1, with f=0 otherwise, and the centers are the integers in
[X/2,X], or floor(XU/u), U<u<=2U,
U>=exp(C L^(2/3) (log L)^(1/3)) with C sufficiently large.
Write
  R_n(I,lambda) =
    sum_{a,b,a',b'>=1; a+b<=n; a'+b'<=n; a-lambda a' in I}
                          f(a) f(b) f(a') f(b').
For each fixed 0<eta<1 one has
  E_n sup_{eta<=|lambda|<=1/eta, length(I)<=X/L}
                         |R_n(I,lambda)| <<_eta X^2 L^4,            (1)
where I is ANY interval, including a singleton and every endpoint
convention. The offsets, widths, slopes and signs of the slopes
may be selected AFTER seeing the integer center. Both b variables
retain the complete inclusive range. The estimate is for the
signed quadruple sum; the absolute value is outside, not inside.

For instance, for the RMS target E_n |S(n)|^2 << X^2 L^4 one
may leave only |a-a'|>X/L in the exact full expansion, with an
additive error of target size. The same is true for a bounded
number of disjoint such offset intervals and for any single
other choice of one variable from each triangle. No claim about
the distant remainder, or a prescribed integer center, follows.

## 1. A square function on every physical mesh

Take any integer 1<=Y<=X, D=X/Y. Let w_i(m)=W_i((m-iY)/Y)
with profiles uniformly smooth of fixed compact support and i
on the integer grid. Restrict to the O(D) indices whose support
can meet [1,X], using center r_i=max(0,iY) when iY is negative.
No assumption of separation from zero or from X is made.
Put
   H_i(n)=sum_{a,b>=1,a+b<=n} f(a) f(b) w_i(a).
We claim, simultaneously for either center measure,
         E_n sum_i |H_i(n)|^2 << X^2 (L^2 + L^5/D).                (2)
All constants below can be taken polynomial in finitely many
profile derivative bounds. This permits fixed modulations of
the profiles, with polynomial cost in the mode index.

Let P0(alpha)=sum_m u_X(m) f(m) e(-m alpha) be the upper-only
taper of BlueMirrorAssembly (BMA), and Q_i the same polynomial
with the extra w_i. For |alpha|<=1/2, T>=1, X|alpha|<=T,
       sum_i |Q_i(alpha)|^2 << X L^2 (1+T/D).                      (3)
This is the short-window bound ASW (3), whose Abel proof needs
only the uniform support and difference bounds. The taper
u_X has size O(1) and first differences O(1/X); extend it
smoothly to the left of zero since f vanishes there. For windows
meeting zero the input sum over integer h differences is exactly
the BMA (2) estimate, including the initial prefixes, applied
with a larger smooth cutoff equal to one on the indices needed.
For lengths between X and O(X) use the second line of BMA (2).
This proves (3) without an interior restriction.

Set
     B_i(alpha) = Q_i(alpha)-e(-r_i alpha) Q_i(0).
In (3), for T<=D the right side for B_i improves to
                       O(X L^2 (T/D)^2).                           (4)
Indeed after removing the unimodular factor, multiply each
window by e(-(m-r_i)alpha)-1. This is O(T/D) with first
differences O((T/D)/Y), so the same Abel bound applies.
For T>=D simply retain (3) also for B_i.

With t=exp(-1/X) the exact coefficient of exp(-n/X)H_i(n)
is obtained by integrating
            Q_i(alpha) P0(alpha) e(n alpha)/(1-t e(-alpha)).
The subtracted term gives, after restoring exp(n/X),
       Q_i(0) exp(r_i/X) A(n-r_i),
where A(s)=sum_{m<=s} f(m), zero for s<=0. Since r_i=O(X)
and E_n |A(n-r_i)|^2 << X by ASW (7) or ordinary discrete
Cramer, (3) at zero gives O(X^2 L^2) for the entire sum of
these mean squares. Subtraction before estimating the remainder
is necessary so that this part costs only L^2 at every mesh.

For the rest put G_i=B_i P0/(1-t e(-alpha)). Parseval at
integer centers, or ActualRoundedTransfer (3) at the rounded
ones, costs
        O(X^(-1) sum_i ||G_i||_2^2
          + exp(-c (log U)^3/(L+log U)^2) sum_i ||G_i||_1^2)
with the second term absent for integer means. For each doubled
shell T<=X|alpha|<2T, including X|alpha|<2 as T=1, the first
term on that shell is bounded by
    X^(-1) (X/T)^2 (T L^2) X L^2
                  times  O((T/D)^2) for T<=D,
                         O(T/D)     for T>=D.
Here int_shell |P0|^2 << T L^2 by BMA (2). Hence the low shells
cost O(X^2 L^4/D) geometrically; the others cost O(X^2 L^5/D)
in total.

For the quadrature error, Cauchy with weight (1/X+|alpha|)^(-1)
gives sum_i ||G_i||_1^2 << X^2 L^6. Indeed the weighted
P0 energy is O(X L^3) by BMA. For B_i the low shells use (4)
and the high ones use sum_i int_shell |Q_i|^2 << T L^2
as in ASW (4) by bounded overlap applied to u_X f; the extra
translated constants cost at most O(X L^2) in weighted energy
per shell by (3) at zero. Thus the summed B_i energy is
O(X L^3) too. Taking C sufficiently large proves (2).
In particular (2) is uniform down to Y=1 even on the sparse
center set. There is no factor X/U or factor D in the error.

## 2. A strip layer is bounded by (2) even after a supremum

Consider a multiplier
          V((a-lambda a'-h)/Y)
for any real h, slope as in (1), and a smooth compact profile
with fixed support and bounded derivative norms. Take a smooth
partition of unity by translates of a fixed bump on the Y grid
on each variable. Only pairs satisfying
         |i-lambda j-h/Y| <<_eta 1
occur; this graph has uniformly bounded degree on BOTH sides.
Expand the resulting window product and profile on a larger
fixed square in ((a-iY)/Y,(a'-jY)/Y) by Fourier series, with
a product of cutoff bumps equal to one on the original square.
Each mode pair k,l contributes a sum
            sum_{i,j} c_ij H_{i,k}(n) H_{j,l}(n),
where the two one-variable profiles are fixed modulated bumps
and |c_ij| <<_{eta,B} (1+|k|+|l|)^(-B) for every fixed B.
In particular the profiles in H do NOT depend on h,lambda,V.
By 2|xy|<=|x|^2+|y|^2 and bounded degree this sum in absolute
value is bounded by
      C_{eta,B}(1+|k|+|l|)^(-B)
                      sum_i (|H_{i,k}(n)|^2+|H_{i,l}(n)|^2).
The bound is pointwise in n and independent of the selected
graph. Thus take the supremum first, then average and use (2),
then sum the modes with B sufficiently large. The entire
smooth layer costs O_eta(X^2 (L^2+L^5/D)).

## 3. Hard edges and exact inclusion

Start with Y0=ceil(X/L), take successively halved widths
rounded up until Y=1. Smooth the indicator of I by a fixed
compact probability bump at width Y0. This gives a profile of
the type in section 2 at its left endpoint, with uniform smooth
bounds since length(I)<=Y0. At each halving the difference
of the two smoothings consists of two such profiles, one at
each endpoint, as follows by writing the interval as a difference
of half-lines. Finally the error at width 1 is supported within
bounded distance of either endpoint. Even for irrational lambda
one must NOT interpolate a discontinuity on an arbitrarily fine
lattice of a-lambda a'. Instead use the direct estimate there:
for each a there are at most O_eta(1) integers a' in this support,
and conversely. Bound the sum of products by
          O_eta(sum_{a<=X} |f(a) A(n-a)|^2)
by bounded degree. Its mean is O_eta(X^2 L) by ASW (7) and
sum_{a<=X} |f(a)|^2 << X L. This argument covers every endpoint
convention and singleton exactly. Summation of (2) over the meshes
costs O(X^2 (L^3 + L^5 sum_Y Y/X)) << X^2 L^4. This proves (1).

The improvement is for the full low-amplitude and high-amplitude
parts together. The translated prefix term controls the repeated
low-frequency cost, while (3) controls the aggregate of all
short slots. Summing O(L) adjacent strips in (1) to recover
the whole square would lose the desired logarithm.

