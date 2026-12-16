# The signed integrated strip contains a positive Mertens square

Paper theorem and necessary-condition test, NOT a counterexample to the
original problem. Use Triangle-Completed-Strip.md. Here the signs are
kept through the dyadic sum, and the three reflected translates are
included. No separate absolute values on Mellin frequencies are taken.

## 1. An actual interior cofactor slice of the completed top square

Suppose U_N>=.85N and all endpoint clips Y are <=N/3. Let H_N be a
dyadic integer comparable to N/log^2 N. For large N take B,C in
[.48N,.52N]. This is strictly inside the common interior of the
strip lemma: 4H_N=o(N). Hence the exact coefficient of each pair
is W_{H_N}(N-B-C), independently of the endpoint average.

Expand the completed SINGLE-side coefficient as
 P_N(B) = sum_{N/2<q<=U_N} mu(q) log(N/q)/q
                   sum_{u|B,u|q} u mu(q/u).
Fix the cofactor b=B/u=2 and the congruence B=0 mod 4. Write B=4m,
u=2m and q=su. Now s=1 is too small, s>=5 too large, and every
even s gives mu(q)=0, since u is even. The surviving s=3 gives
 p_N(4m) = -a(m) log(N/(6m))/3,     a(m)=mu(m) 1_{(m,6)=1}.             (1)
Indeed q/N lies between .72 and .78. Thus s=3 is not selected by
dropping other nonzero s. On the second side impose the same b'=2
and C=4n. This uses the FULL completed square, not the coprime square:
both denominators are multiples of 6. An additional q!=r restriction
removes only m=n, at cost O(N) since W_H is bounded. No such divisor
expansion is applied to the original sharp mask before completion.

## 2. Uniform interval bounds would imply a pointwise RH-strength result

Consider the candidate for this slice, uniformly on subintervals
I,J of [.48N,.52N]:
 |sum_{4m in I,4n in J} p_N(4m) p_N(4n) W_{H_N}(N-4m-4n)|
                    << N log^2 N.                                    (2)
We prove that (2) implies
 sum_{m<=x} mu(m) << sqrt(x) log^3(2x),                                 (3)
and consequently under RH all nontrivial zeta zeros have multiplicity
at most FOUR. In fact (2) for only ONE valid dyadic H_N per N suffices.
This tests a uniform localization strategy; the full signed claim
alone does NOT imply (2).

First (2) also holds with p_N replaced by a: apply two one-dimensional
partial summations. The reciprocal of -log(N/(6m))/3 is uniformly
bounded and monotone on this interior patch, with bounded variation.
No smooth cutoff depending on N is required in hypothesis (2).

Let x be a large integer, R=floor(c x/log^2 x) for a sufficiently
small fixed positive c depending on the lower comparability constant.
For ANY interval I inside [x,x+R] take J=I and
 N0=2x+4R, N1=2x+8R, H0=H_{N0}, H1=H_{N1}.
Both patches contain I, both H_j>=16R, and H_j=O(R). For s_j=N_j-4m-4n
on I times I, 2<=s_j<=8R<2H_j. The signed integrated strip satisfies
exactly W_H(s)=1-11(s+1)/(12H) here. Consequently
 H0 W_{H0}(s0) - H1 W_{H1}(s1)
        = H0-H1+11(N1-N0)/12 =: K.
The coefficient is independent of both variables. If H0=H1 then
K=11R/3; otherwise the dyadic gap is >=min(H0,H1)>=16R. Thus
|K|>=3R. The difference of the two reweighted signed sums is EXACTLY
                     K (sum_{4m in I} a(m))^2.                         (4)
This is a real square, not a diagonal or positivity assumption about
the original kernel. The candidate (2) now forces
 |sum_{4m in I} a(m)| << sqrt(x) log x.
Partition [X,2X] in the variable 4m into O(log^2 X) such intervals;
the final shortened one is allowed. Sum the resulting bounds first
on this block, then geometrically over dyadic X. This proves (3) for
a in place of mu. Since
 mu(n)=sum_{d|n,d|6} mu(d) a(n/d),
(3) follows as stated. In particular if (2) were claimed with
O(N log^p N) instead, the corresponding exponent in (3) is 2+p/2.

For Re s>1, 1/zeta(s)=s integral_1^infinity M(x)x^(-s-1)dx, with
M the ordinary summatory Mobius function. By (3) this continues
holomorphically to Re s>1/2. At any fixed height gamma the integral
is O_gamma((sigma-1/2)^(-4)) as sigma decreases to 1/2. A zero of
order >=5 on the line is impossible. For comparison, the RH bound
on S(t) in Carneiro-Chandee-Milinovich,
https://arxiv.org/pdf/1309.1526 , only gives a growing upper bound
on a jump by this argument, and the actual Mertens bound of
Bui-Florea-Heycock https://arxiv.org/pdf/2610.27591 Theorem 1.4
has a subexponential, not a log-cubed, factor. Neither cited
estimate supplies (3).

## 3. A second test with smooth weights only

There is a separate identity when H is held fixed across
N in [.99X,1.01X], with H comparable to X/log^2 X. For a smooth
real phi supported in (.499,.501), put
 R_N=sum_{m,n} a(m)a(n) phi(4m/X)phi(4n/X) W_H(N-4m-4n).
All nonzero summands lie on the indicated interior and in the N
range for sufficiently large X, since the strip support ends at
6H-2. The weights multiplying p_N on either side are smooth functions
of B/N with uniformly bounded derivatives of every fixed order
(they include the inverse log in (1)). The exact identity is
 sum_N (N/X)^2 R_N
       = ((8 H^3-1)/(2 X^2)) (sum_m a(m) phi(4m/X))^2.                (5)
Indeed W_H has zero mass and first moment. For the second moment,
one Haar sign sequence has first moment -h^2 and zero mass, so its
self-convolution has second moment 2h^4. Translation does not alter
that moment. Hence the three-line normalized total second moment is
(21/6) sum_{h dyadic<=H} h^3 = (8H^3-1)/2. This proves (5).

Thus a uniform O(X log^2 X) estimate for these smooth tests would
force |sum a(m) phi(4m/X)| << sqrt(X) log^4 X, even without sharp
interval localization. If it holds for every such phi, the Mellin
transform in X, initially for Re s>1, equals
 4^(-s) integral phi(y)y^(s-1)dy /
       [zeta(s)(1-2^(-s))(1-3^(-s))].
At each proposed zero choose phi with nonvanishing Mellin value
there (a small nonnegative bump suffices). The above bound then
forces multiplicity <=5 by the same Laplace argument. This version
does require a common H, unlike (4).

## 4. What this resolves

The two-center calculation probes the genuinely signed kernel, so
failure of a particular proof strategy cannot be attributed simply
to premature absolute values on its Mellin transform. A uniform
bound stable under the interval cuts and cofactor/residue selection
above would already imply (3). The calculation neither disproves
that stronger estimate nor proves a general lower bound for the
unrestricted arithmetic sum. In particular it does not obstruct
methods that use cancellation between different b, residue classes
or denominator boxes before inserting any such local cuts.

