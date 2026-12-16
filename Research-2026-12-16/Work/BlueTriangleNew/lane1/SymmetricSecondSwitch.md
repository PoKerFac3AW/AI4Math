# Closing the short-t side and the medium-d drift by a second dilation switch
Paper proof under RH. Use the notation of SwitchedPrimeCollision.md and
CompletePrimeCollision.md throughout: in particular delta=1/4, J=lambda^{300},
V=N^{3/4}, j<N^{1/4}, Y>=4H. Both ell=1,2 use the same finite
random density as there. This is a joint extension of those deletions,
not an extra charge for a previous drift.

## 1. Change of the partition and precise conclusion
For J<=j<N^{1/4} apply the second logarithmic identity to **all**
d>j^{1/3}, not merely d>j^{6/5}. This is exactly the complement of
the first centered deletion. In the second centered branch d=e t
keep the proof cutoff e<=j^{1/10}. For t>j^{6/5} the two earlier
notes apply unchanged. Below we handle the other t and the entire
second drift, subject to explicitly listed transition residues.
In particular after the joint comparison for
  J^2<=j<N^{1/4},   d>j^{1/3},   e<=j^{1/20},               (1)
there is no remaining second centered term, regardless of t and v.
There is also no remaining second drift for these j, regardless of d.
This is a conclusion about the combined subtracted sequence, not a
claim for an arbitrary submask of (1).

## 2. When t is short it is v that must be long
Take e<=j^{1/10}, j^{1/3}<e t, t<=j^{6/5}. Since e t v>V>j^3,
we have v>j^{17/10}. In the centered expression (4) of
SwitchedPrimeCollision we now replace Z_g(v) by Z_1(v), NOT Z_g(t).
One may impose v>j^{17/10} in the polynomial since all physically
used entries satisfy it. The error in (D) of SecondConvolution
with this tail is O(lambda^3 j^{-17/20}); the same expected
argument of SwitchedPrimeCollision, including the random exceptional
primes and the other fourth moment, gives norm at most
  const sqrt(Nh) lambda^{10} sum_{j>=J} j^{-1/2-17/20+1/20}.
The factors 1/log(e t) are now on the short polynomial over the
interval j^{1/3}/e<t<=j^{6/5}, so they are still uniformly bounded
with bounded variation. For the main term apply (6) and (7) in
SwitchedPrimeCollision with t and v exchanged. The main Z_1(t)
and the first prime correction cost at most the same as there,
as do primes <=j^{7/10} and powers of exponent at least two.
In the single-prime estimate t=p^l is fixed; 1/log(e p^l) is just
a bounded scalar, and the v polynomial uses (C) without that weight.
Thus before completing j the sole new exception is
  B=j e p v,   j^{7/10}<p<=j^{6/5},   p prime, (p,ell j e)=1,
  -mu(e) phi(e)/e * (Lambda(v)-1) * (1-1/p) log(p)/p
    * E_ell(N/(e p^2 v);ell j e p) / [log(e p) log(e p v)], (2)
under (e,ell)=1, e<=j^{1/10}, e p v>V. The lower cutoff e p>j^{1/3}
is automatic. CompletePrimeCollision now applies word for word with
the long variable called v and 1/log(e p) a scalar: in its completed
j expression sum v>=1 through N subject to e p v>V. There is no
need to require e v>=2. The return to the prime middle interval
forces v>j^{17/10} as above. The same cost for the j<J or j<e^{10}
boundary, the other prime tails and full j Mellin estimate proves
that (2) need be retained only for
  p<J^{6/5} or e>p^{1/13}.                                 (3)
In particular no term (2) remains on (1).

## 3. Exact expansion of the second drift
The drift is T_y[D_g(d) Z_g(v)]/[log d log(dv)] at B=j d v with
d>j^{1/3}, dv>V, y=jN/B. Here T_y is the finite functional of
SwitchedPrimeCollision (3). We may replace Z_g(v) by Z_1(v).
For d>j^{6/5} both versions have already been estimated in that
note by the d^{-1/2}-weighted absolute norm of D_g. Charge only
the difference there, not the main version again. For d<=j^{6/5}
we have v>j^{9/5}, and hence the absolute tail gain j^{-9/10}
in the v factor. For the d polynomial use
  sum_{d>=2} D_{g_a}(d) d^{-sigma}/log d
     << prod_{p|ell a}(1-p^{-1/2})^{-1} << a^{1/200},
where sigma=1/2+1/lambda. For g_S the analogous factors have
bounded second moment, so Cauchy also handles the random v tail.
The relevant a<=4j lambda^2<=j^2 on B>2H. Thus the replacement
costs at most O(sqrt(Nh) lambda^{10} sum_{j>=J} j^{-1/2-0.89}),
using (5) of SwitchedPrimeCollision with the same cuts as before.

Write R(d)=prod_{p|d,p not dividing ell} p and rad(d)=prod_{p|d}p.
For each g_a, exactly
  D_{g_a}(d)=R(d)^{-1} sum_{r|R(d)} phi(r) 1_{r|a}.
This follows by expanding 1/p+(1-1/p)1_{p|a} at each allowed prime.
In T_y the a terms with r|a contribute a factor 1/r and the
coprimality of the remaining factor with ell j r; (r,j)=1 is
necessary. In the finite expectation for such r the probability
of r|S is prod_{p|r}1/(p+1)=rho(ell j r)/(r rho(ell j)).
Consequently the new drift is exactly the sum at B=j d v of
  (Lambda(v)-1)/[log d log(dv)] *
       sum_{r|R(d),(r,j)=1} phi(r)/(r R(d))
                         E_ell(jN/(r B);ell j r).           (4)
As before d>j^{1/3}, dv>V. This equality retains all repeated
prime factors of d.

For each squarefree r coprime to ell the useful elementary majorant is
  sum_{d>=1,r|R(d)} d^{-1/2}/R(d) <<_eta r^{-3/2+eta}        (5)
for every fixed eta>0. At p|r sum p^{-1-l/2} over l>=1, yielding
p^{-3/2}/(1-p^{-1/2}); at other p not dividing ell the product
of 1+O(p^{-3/2}) converges. The sole possible exceptional p=2
contributes only an absolute constant.

## 4. Returning the drift to a completed j sum
For fixed j,d,r use the single v polynomial of (C) of
SecondConvolution, with dilation jd, cut dv>V, monotone weight
1/log(dv) and scalar 1/log d. In the tails it is enough to work
with d>=2, even if d>j^{1/3} is dropped. Use (5) of
SwitchedPrimeCollision. For r<=j^{7/10} the E weight on B>2H
has size plus variation O(lambda^{1/2}(r/j)^{0.74}) by (7)
of that note, which permits composite r as well since its proof
uses only the size of the argument and the excluded modulus.
Otherwise use O(lambda) by bounded variation of each summand.
With eta=1/1000 in (5), the r<=j^{7/10} and r>j^{6/5} tails
cost at most a constant times
  sqrt(Nh) lambda^6 sum_{j>=J} j^{-1/2}
    [j^{-0.74} sum_{r<=j^{0.7}} r^{-0.76+eta}
       + sum_{r>j^{1.2}} r^{-1.5+eta}].
This is O(sqrt(Nh)) since the brackets are O(j^{-0.571}).
All these majorants apply before any further restrictions.

For the middle interval j^{7/10}<r<=j^{6/5}, keep only r<J^{6/5}
as a residual. For r>=J^{6/5} complete the j sum at fixed r,d.
Indeed jN/(r B)=N/(r d v) does not depend on j. Keep d>=2,
r|R(d), dv>V and (j,r)=1. The needed completed polynomial,
before dilation d and scalar phi(r)/(r R(d) log d), is
  zeta(z) chi_z(r) sum_{v<=N,dv>V}
     (Lambda(v)-1) v^{-z}/log(dv)
      * [sum_{a<=N,(a,ell r)=1} mu(a)^2 chi_z(a) w_ell(a r d v/N)/a
                         - I_ell rho_z(ell r)] .
This follows as in CompletePrimeCollision (2), with chi_z(r)
representing (j,r)=1. Its normalized L2 norm for heights through
N^8 is O(lambda^8 tau(r)); the higher tail has the same extra
factor tau(r). Mellin transfer as there therefore bounds the
completed contribution, including (5), by
  const sqrt(Nh) lambda^8 sum_{r>=J^{1.2}} tau(r) r^{-1.5+eta},
which suffices. Returning j<J costs at most
  const sqrt(Nh) lambda^6 sum_{r>=J^{1.2}} r^{-1.5+eta+5/12}
since sum_{j<J} j^{-1/2}<=2 r^{5/12}; this is also sufficient.
Here j<N^{1/4} already follows from B<=N and dv>V. The other
added r tails are paid by the two absolute bounds above. On the
middle interval d>=r>j^{7/10} implies d>j^{1/3}, so no further
d boundary needs to be restored there.

The only remaining drift from (4) has
  j^{7/10}<r<=j^{6/5}, r<J^{6/5}.                           (6)
This is empty for j>=J^2. In the completed and truncated arguments
the optional N^{-2} error from the finite-polynomial cutoff is
absorbed into the O(lambda^4) unweighted v norm before summing.

## 5. Final bookkeeping
Use the first-branch deletion and the two full-density terms from
SwitchedPrimeCollision for both ell. In the first centered complement
d>j^{1/3}, only for j>=J, perform the new second identity. Retain:
* the entire second centered branch with e>j^{1/10};
* for e<=j^{1/10}, only the long-t exceptional prime of
  CompletePrimeCollision satisfying (3), or the short-t term (2)
  satisfying (3), on their respective disjoint t ranges;
* the second drift only in its form (4) restricted to (6).
For j<J keep the first centered complement unchanged, and keep
the complementary Ramanujan polynomial from CombinedGrowingRegion.
Thus (1) holds as a statement about removed terms. The subtracted
sequence has Haar norm O(sqrt(Nh)) by summing the proved bounds.
Both mixed terms against the full sequence are therefore paid at
O(Nh lambda), giving O(N lambda^2) after the actual dyadic sum.
No bound on the listed remaining sequence squared is claimed.
