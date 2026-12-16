# Signed Gamma-kernel resonance with a single unweighted simple configuration

This is an obstruction for general point sets, NOT a claim about the
zeros of zeta, not a counterexample to any number-theoretic conjecture,
and not a proof about the arithmetic triangle. It strengthens
MovingLatticeFormFactor.md (MLF) and BetaKernelPhaseObstruction.md:
we keep the fixed-range statistics AND remove the arbitrary complex
weights in the latter by changing actual point locations by < one
mesh step. The phases then come from the unmodified Gamma function.
The argument is on paper.

## Statement

There is a single locally finite simple set of positive ordinates A,
with symmetric extension A* = A union (-A), having MLF properties
1-3: Riemann-von Mangoldt count with O(log V/loglog V) error, the
fixed-test off-diagonal sine-kernel PCC on dyadic shells, and the
cumulative weighted form factor (1) of MLF uniformly up to A0 log V
for every fixed A0 with relative O_{A0}(1/log V) error as specified
there. It also has MLF property 4, and
  sup_{1<=s<=c(log V)^2} |sum_{t in A,t<=V} exp(i s t)|
        << V/(log V)^4                                           (1)
for a fixed c>0. But for infinitely many dyadic integers X, with
  B_X(t,u)= X^{i(t+u)} Gamma(1/2+it) Gamma(1/2+iu)/Gamma(2+i(t+u)),
it satisfies
  |sum_{t,u in A*, |t|,|u|<=X} B_X(t,u)|
      >> (log X/loglog X)^3.                                     (2)
The sum is real by symmetry. The full square, including its earlier
and later scales up to X, is taken; no test cutoff at the resonant
shells appears in (2). In particular these statistical inputs do not
even suffice for O(log^2 X) on the signed normalized square. This
model does not reproduce the fixed prime-power terms of Landau's
explicit formula, let alone the full explicit formula.

## Grid and admissible translations

Use MLF exactly, taking a sparser sequence of selected groups
n=4^(2^l) for sufficiently large integers l, j=ceil(n log n).
Put X=2^(j+1), lambda=log(X/2)=j log 2. Group n consists of the
shells (T,2T], T=2^k, n<=k<=2n. The next group starts above X.
Use the global mesh h=2 pi/lambda there, with individual fine
blocks of length H comparable to k^12. In every fine block (a,b]
use only grid sites m h with a<m h and m h+h<=b. Thus each may
be translated by a common delta in [0,h) within that block. The
resulting number of available sites is H/h+O(1); keep the old
fixed sample size floor(M(b))-floor(M(a)). Use the same convention
outside the selected groups with their original mesh. In particular
simplicity and the block endpoint counts survive every translation.

Fix first the random circular projection subsets of these grids,
without translations. By MLF almost surely properties 1-3 hold
simultaneously for ALL subsequent translations. Indeed the prefix
comparison changes by O(1), same-block differences are unchanged,
and the boundary and partial-block costs there are uniform. In the
selected groups all phases exp(i lambda t) agree within each fine
block; the triangular form argument in the strengthening section of
MLF proves property 4 regardless of the translation choices.

We require one more almost sure property of the unshifted subsets.
For each fine block take the conditional expectation of its linear
phase sum after a uniform translation in [0,h), conditioning on the
unshifted subset. Throughout each large shell, every prefix of these
complete-block expectations sums to O(T/k^4), uniformly for
1<=s<=k^2. In fact these variables are independent over the fine
blocks, have absolute bound O(k^13), and their unconditional means
are O(k/|s|) by the telescoping integral of MLF. Apply the same
bounded-variable inequality and T^(-2) interpolation grid as in its
last section; the derivative of any prefix is O(T^2 k). This proves
the assertion almost surely. Fix subsets with all these properties.

## Two couplings

Partition every selected shell consecutively into packets consisting
of whole fine blocks, each of length comparable to epsilon sqrt T and
at most epsilon sqrt T, for a small fixed epsilon>0. This is possible
since H=o(sqrt T), for instance by rounding equally spaced dividing
points to the nearest fine-block edge. Split each packet into two
parts of comparable lengths at such an edge. The two halves each
contain comparable to epsilon sqrt T k points by the fixed counts.
All packets are mutually independent in both experiments below.

In experiment I each fine block takes a separate uniform angle
theta in [0,2 pi) and delta=theta/lambda. In experiment II choose
a uniform angle for the first half of a packet, constant throughout
that half, and take 3 pi/4-theta modulo 2 pi for the other half.
Every block has exactly the same translation law in both cases.
On nonselected shells choose the independent version using their
own h, before fixing the realizations on selected groups.

With the subsets fixed, in either experiment all shell prefix linear
sums differ from their conditional expectations by O(T/k^4) on the
same frequency range except with probability <=exp(-T^(.4)) per
large shell. Indeed independent packet sums (including the partial
packet for a given prefix) have moduli O(sqrt T k), and the sum of
the squared bounds is O(T^(3/2) k^2). The bounded-variable tail is
thus at most 4 exp(-c1 sqrt T/k^10) before union over the polynomial
in T number of grid points and fine-block prefixes. Interpolate as
before and allow O(k^13) for the last incomplete block. This argument
also works on the nonselected shells by grouping independent blocks.
Fix good choices on all those shells. Good choices everywhere then
give (1) on summing shells above sqrt V; the smaller ordinates cost
O(sqrt V log V), as in MLF.

## The signed gain

At stage n all ordinates outside this group up to X have already
been fixed. Compare the expectations of the full real sum in (2)
in experiments II minus I. Contributions from different packets,
or paired with previously fixed ordinates, cancel exactly by the
identical marginals and independence. Contributions from one fine
block cancel for the same reason, including its diagonal.

For t,u positive in the same packet Stirling gives, uniformly,
  B_X(t,u) = sqrt(2 pi)(t+u)^(-3/2)
      exp(i[lambda(t+u)-3 pi/4+E(t,u)]) (1+O(1/T)),
  E(t,u)=t log(2t/(t+u))+u log(2u/(t+u)) = O(epsilon^2)
by Taylor's theorem. Replacing the amplitude by its value at the
left packet endpoint on both coordinates costs O(T^(-2)) per pair.
Here exp(i lambda t)=exp(i theta) exactly on each shifted block.
In I the leading term has zero expectation for different blocks.
In II it still has zero expectation inside either half (uniform
double angle), but for a cross-half pair its phase after dropping
E is identically zero. Thus the main gain per packet is at least
  c2 T^(-3/2) (epsilon sqrt T k)^2
in real part, with total error at most
  C (epsilon^2 + T^(-1/2)) T^(-3/2) (epsilon sqrt T k)^2.
Choose epsilon small and then T large. The negative-negative terms
give exactly the conjugate, and the opposite-sign terms within the
packet cost exponentially little by Stirling and boundedness of
1/Gamma(2+iv) on |v|<=1: their exponential factor is exp(-pi min(t,u))
for positive magnitudes t,u. There are comparable to sqrt T/epsilon
packets, so the gain per shell is >>_epsilon k^2. Summing gives an
expectation difference >> n^3 for the entire square.

Finally the full sum has absolute bound O((X log X)^2) for every
realization by Stirling and the counts. The cost of rejecting either
experiment's bad linear-sum event is o(1), since X=exp(O(n log n))
whereas each shell's failure probability is <=exp(-2^(.4 n)).
At least one good realization has absolute sum >> n^3. Choose it
and proceed to the next group, which cannot change any previous
truncated square. Since n is comparable to log X/loglog X this proves
(2) with a single configuration. No statement that the model is
the zero set of an arithmetic L-function is used or implied.

