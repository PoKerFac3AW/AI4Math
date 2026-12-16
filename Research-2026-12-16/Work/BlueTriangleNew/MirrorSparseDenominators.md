# Sparse exceptional denominators at the MPR boundary

This is a paper lemma for the genuine sharp prime sum, not GRH.
Use the references and notation of MirrorTenPairs, in particular
MPR https://arxiv.org/pdf/2608.14777, Lemmas 3.3-3.10 and the
Mellin reduction of Proposition 3.11; CGL as cited there.
Write Q=sqrt X. For each epsilon>0 there exists c>0 such that
all but at most X^(1/4+epsilon) denominators q<=2Q obey

    |sum_{n<=Z} Lambda(n)e(alpha n)| <= X^(19/24-c)               (1)

simultaneously for X/log^3 X <= Z <= 2X, reduced fractions a/q,
and alpha with
              X^.472 <= max(q,q X |alpha-a/q|) <= 2Q.

The same exceptional set works for a fixed taper of bounded total
variation supported in this Z range, after harmlessly reducing c.
The exception bound concerns denominators, not the number of
possible numerators or Fourier samples. This result does not itself
save the missing logarithm in the full triangle.

## 1. A common positive measure of Perron shifts

Suppose (1) fails along a sequence with c tending to zero, for
more than X^(1/4+epsilon) denominators simultaneously. Pick one
witness per q. All o(1) exponent statements below are uniform over
these witnesses, by subsequence compactness as in MirrorTenPairs:
any fixed failure of uniformity would produce a violating sequence.
That note gives q=X^(.5+o(1)) and 1+X|alpha-a/q|=X^o(1), and a
dyadic interval (x,2x] with x=X^(1+o(1)) supplying the lower
bound X^(19/24-o(1)).

Following the proof of MPR Proposition 3.11 we need a product F
with
   sum_{chi mod q} int_{-T}^T |F#(it,chi)| dt >= X^(25/24-o(1)),
where T=X^o(1), and # restricts the product to (x,2x].
Retain, instead of taking a supremum, the absolute integral in
MPR Lemma 3.10. Write

    dnu(u)=du/(1+|u|) on [-3X,3X],
    H_q(u)=sum_{chi mod q} int_{-T}^T |F(i(t+u),chi)| dt.

Then int H_q dnu >= X^(25/24-o(1)). The only facts used are
|K_x(u)| << 1/(1+|u|) for the Perron kernel on the imaginary
axis, and the O(qT X^o(1)) truncation error in that lemma.
Alternatively, directly integrating the truncation error per
coefficient gives O(X^o(1)) per character-time point, by
summing min(1,1/|n-x|)+min(1,1/|n-2x|) over support n asymp x,
with a unit bound at endpoints (use the limiting integral there).
In particular no tall shift will subsequently be selected by a
q-dependent supremum in the large sieve.

The proof of MirrorTenPairs, including the upper inequality
in section 2 and the easier subcases, gives uniformly
H_q(u)<=X^(25/24+o(1)). It applies also to |u|<=3X since this
only multiplies the fixed shift limit by a constant, allowed
by the truncation lengths and the fourth moment for shifted
intervals in MPR Lemma 3.8 (or restrict H to |u|<=x as in
MPR Lemma 3.10 and take H=0 outside). We use this latter
restriction. Since nu has mass O(log X), for a set E_q with
nu(E_q)>=X^(-o(1)) one has H_q(u)>=X^(25/24-o(1)):
take threshold (int H_q dnu)/(2 nu([-3X,3X])).

For each such u, MirrorTenPairs section 2 forces five grouped
factors, inducing conductor r|q with q/r=X^o(1), a separated
level set of size X^(1/3+o(1)) and all v_i=1/24+o(1). Thus
each product on that set has magnitude X^(17/24+o(1)).
The characters need not be the same for all u, nor does their
inducing conductor have to be independent of u.

## 2. Primitive large sieve before selecting a shift

Each F is obtained by multiplying the bounded number of
Heath-Brown factors before or after merging. Its coefficient
sequence is a Dirichlet convolution of a fixed number of
1, log, and mu restricted to integer subintervals of [1,4X]
(with dyadic and Heath-Brown cutoffs). The possible x values
need not be discretized. Indeed split each such integer interval
into O(log X) canonical dyadic subintervals of the integers,
joining adjacent pieces only if desired. To control the maximum
over products one must NOT just count all possible subintervals.

At each list of fixed dyadic block sizes (one size per raw factor)
the blocks of each size form a disjoint partition. Keep only boxes
all of whose tuple-products are <=C X, as is the case for boxes
coming from our product supports, by MPR Lemma 3.3. If c_R(n)
are the resulting convolution coefficients on boxes R, then

      sum_R sum_{n<=CX} |c_R(n)|^2 <= X^(1+o(1)).

In fact each tuple appears once at this list of sizes, and for
each n the sum over R of absolute coefficients is at most
tau_k(n) log^k(4X), k bounded. There are only log^O(1) lists of
sizes and boundedly many factor types. The same estimate applies
if multiplying every coefficient by 1_{(n,m)=1} for fixed m.
This decomposition also handles support conventions for variables
equal to 1. We take C fixed large enough for all ten factors.

Use the classical multiplicative large sieve for primitive
characters with modulus <=2Q, in the form
  sum_{r<=2Q} sum_{chi* mod r} |sum_{n<=CX} c(n) chi*(n)|^2
       << (Q^2+X) sum |c(n)|^2.
For completeness it follows by the primitive Gauss identity,
character orthogonality and r^(-1) phi(r)<=1, followed by the
additive large sieve on reduced fractions separated by >=1/(4Q^2).
Even the logarithmic-loss additive version suffices, by expanding
the dual Gram kernel min(CX,1/(2||theta||)) off-diagonal and
summing its rows in order of separation.

Fix a common u. For conductor r and m=q/r, use chi* at r on
coefficients multiplied by 1_{(n,m)=1}, giving exactly the
induced coefficients. Sum over m<=X^o(1) using the uniform range
above. All times t on our separated sets lie in [-T*,T*] with
T*=X^o(1) independent of q. Replace the square at each point t
by an integral of |F|^2+|dF/dt|^2 over [t-1/2,t+1/2], times an
absolute constant (fundamental theorem and Cauchy). For fixed m
and primitive character these intervals are disjoint up to
endpoints, since q=rm is determined. After Cauchy on the
polylogarithmically many pieces of any one product, dominate by
the sum over all canonical boxes above. At common u,t the
coefficients now differ only by n^(-i(u+t)) and possibly log n,
so the primitive large sieve and the box-square bound give
X^(2+o(1)) in total, including the t integral and m sum.

Each q with u in E_q costs at least X^(1/3+17/12-o(1))
=X^(7/4-o(1)). Thus for each u there are at most X^(1/4+o(1))
such q. Integration in nu, using the lower mass for every E_q,
gives the same exponent for the entire family, a contradiction.
The proof uses neither GRH nor cancellation in the phases of
the Gauss sums. At q near sqrt X, it removes all but at most
the square root (up to X^epsilon) of the possible denominators
from the limiting pointwise obstruction, not all the peaks.

