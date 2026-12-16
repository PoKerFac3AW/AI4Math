# Fixed-width clusters are necessary at the MPR limit

This sharpens MirrorSimultaneousPeak for the actual P, under
exactly the same hypotheses, without GRH. It is a paper argument,
not a proof that the resulting obstruction cannot occur.

For any fixed 0<epsilon<1/20, the same r^(2/3-o(1)) characters
in that note can be taken so that each has a height |t_chi|<=r^o(1)
with at least c(epsilon) log r zeros (counted with multiplicity)
satisfying simultaneously

      Re rho >= 17/24-epsilon,   |Im rho - t_chi| < 2.

Here c(epsilon)>0 is uniform; t_chi can differ among characters.
Thus a single isolated zero, or even o(log r) such zeros per
bounded window, is not sufficient for saturation. In particular
we do not convert the log-sized count to a power saving simply by
citing a density estimate with a subpower loss.

## 1. One short smooth factor must attain the full normalized gain

Make two choices in the proof of MirrorSimultaneousPeak. Use the
Heath-Brown expansion with order 11, so the raw mu factors have
length at most (4X)^(1/11). Use smooth dyadic partitions of unity
on each unrestricted 1 or log factor (fixed smooth bump supported
in [1/2,2] at each scale). There are still boundedly many raw
factors and log^O(1) boxes. The pair-merging and CGL argument are
unchanged: a merged factor has length at most X^(1/4), and a
longer one is a single smooth 1 or log factor. For the case of
at most four groups, the only analytic change in MPR Lemma 3.8
is replacing truncated Perron for a long factor by smooth Mellin
inversion shifted to real part 1/2. The resulting weight decays
faster than any power on the shifted line, the principal residue
is O(N log(2N)/(1+|t|)) at length N, and the same fourth moments
apply. Equivalently split each smooth bump into sharp dyadic
sums by partial summation with bounded total variation and use
the same Perron proof on partial intervals. CGL and all mean
squares allow a fixed multiplicative enlargement of each support
by subdivision. These choices therefore retain the same labels
and conclusions in the sense of simultaneous selection in that
proof, not an assertion about a preassigned subset of characters.

Fix the selected product at the common subpower frequency t,
and one of its shortest groups. Write N0=X^(l+o(1)) for the
group length; l<=1/5. The group is a product of raw factors
and has magnitude >=sqrt(N0) X^(1/24-o(1)). Apply the short
test in section 2 of MirrorSimultaneousPeak to all raw factors
in this group with length <= X^(1/10) up to a fixed support
constant, including the mask 1_{(n,q)=1}. The endpoint X^(1/10)
is r^(1/5+o(1)); any subpower enlargement is allowed there
because M times this length is still <=X^(.5+o(1)). Thus each
such short factor costs only its square root times X^o(1).
If using limiting exponents, take every raw length whose limiting
exponent is <=1/10, using the same harmless enlargement. Discard
at most half the labels as in that argument; all previous and new
short tests can be imposed together.

At most one raw factor in this group has limiting exponent >1/10
and at least one must, by the displayed lower bound. This sole
long factor cannot be a mu factor. Thus for N<=r^(.4+o(1)) we have
for each retained primitive chi

  |sum chi(n) 1_{(n,q)=1} n^(-it) b(n/N)| >= sqrt(N) r^(1/12-o(1)),

where a log n factor if present is absorbed into b by division
by log(2N), harmless in the exponent. All fixed derivatives of b
are uniformly bounded and b is supported in [1/2,2].

## 2. A large value strictly to the right of the critical line

Put sigma=17/24-epsilon/2. Mellin inversion and a shift from
real part 2 to sigma express the last sum as an integral of
  Mellin(b)(sigma+iu) N^(sigma+iu) L(sigma+i(t+u),chi)
       times product_{p|q, p not dividing r}
                       (1-chi(p)p^(-sigma-i(t+u))).
The primitive chi is nonprincipal; there is no pole. The extra
product has magnitude <=tau(q)=r^o(1). The contribution of
|u|>r^o(1) for a suitable subpower cutoff is negligible by rapid
decay and polynomial growth, as in MirrorSimultaneousPeak.
Polynomial growth in this strip follows even by summation by
parts from the trivial bound r on complete-period remainders.
Consequently some |t_chi|<=r^o(1) satisfies
    |L(sigma+i t_chi,chi)| >= r^(1/12-o(1)) N^(.5-sigma)
                           >= r^(epsilon/5-o(1)).
Indeed (.4)(17/24-1/2)=1/12.

## 3. Elementary disk argument converting the value to many zeros

Translate by i t_chi and center at real part 2. Write
F(z)=L(2+i t_chi+z,chi) on |z|<=R, R=2-sigma+epsilon/4<2.
Throughout this disk |F|<=r^C by the same summation-by-parts
bound. On |z|<=1/4 we have |log |F||=O(1) by absolute Euler
convergence, and F has no zero even in |z|<1.

If the assertion failed, along a sequence the number m of
zeros inside this disk would be o(log r), since the open disk
is inside the stated region. Divide out the m Blaschke factors
        B_a(z)=R(z-a)/(R^2-conj(a) z)
for the interior zeros a, repeated by multiplicity. The quotient
G is zero-free inside, bounded by r^C there by the maximum
principle because |B_a|=1 on the boundary. Boundary zeros of F
need not be removed. On |z|<=1/4 all |B_a| are bounded below
uniformly since |a|>=1. Thus u_r=log|G|/log r is harmonic,
uniformly bounded above, and tends uniformly to zero on this
smaller disk. On every compact subdisk, Harnack applied to
C+1-u_r also gives a uniform lower bound. By interior harmonic
estimates any subsequence has a further subsequence converging
locally uniformly to a harmonic function vanishing on |z|<1/4;
by uniqueness it vanishes on the full disk. But |B_a|<=1 inside,
so u_r(sigma-2)>=epsilon/5-o(1), a contradiction. This proves the
positive log-sized lower bound, with no simplicity assumption.

