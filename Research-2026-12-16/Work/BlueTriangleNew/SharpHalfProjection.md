
# Projection and pointwise selection for the remaining half-slot problem

This records exact algebra for the work with SharpHalfResolvent.
It isolates, but does not bound, the simultaneous thin-centre term.
No Lean or completed arithmetic estimate is claimed here.

## 1. Keep the outside restriction until the end

Use l(n)=log_A n. For a Dirichlet-convolution unit M with M(1)=1
write C_M for convolution by M and Z=M*1. Write P_g for pointwise
multiplication by g(l(n)) and
               H_g=C_M P_g C_M^{-1}.
Then H_g H_h=H_(gh) and H_g Z=C_M g(l(.)).
With g_c=1_{(-infinity,c]} these are nested projections
H_gc H_gb=H_gmin(b,c). In particular an arbitrarily long sequence
of decreasing cutoffs costs NO successive divisor weights as long
as each acts on the whole sequence. Keep the original hard range
or outside smooth mask on n outside these products. Inserting an
extra restriction P_{>c} between projections is not justified.
For smooth monotone cuts which equal one below the transition and
zero above, a second cut supported where the first equals one
has the same nesting property.

At an original index n with l(n)>c, the negative component is
 (H_gc Z)(n) =
  sum_{u|n, l(u)<=c} Z(u)
      sum_{d|n/u, l(n/d)<=c} M(d) M^(-1)(n/(du)).                  (1)
Here M^(-1) denotes the convolution inverse. In the close region
l(n/u)<=gamma with M(d)=mu(d) through A^gamma, the inner kernel is
      sum_{d|n/u, l(d)>=l(n)-c} mu(d).
For the sharp value this includes equality. Moreover the same
kernel is obtained by summing the resolvent correction all at once.
Indeed put y=c-l(u), b=n/u, and define the arithmetic function
 R_y=mu*(l-y)_+.
For l(m)>y it equals (l(m)-y) W_(l(m)-y)(m), and it is zero
otherwise. Since 1*R_y=(l-y)_+, convolution by 1 followed by
division by l-y on the open positive side and then convolution
by mu gives
 sum_{m|b, l(m)>y} C_(l(m)-y)(b/m) R_y(m)
             = (mu * 1_{l>y})(b).
For b>1 this is the negative of the kernel in (1). Thus the
minus sign in formula (2) of SharpHalfResolvent is necessary.
At b=1 the relevant positive-output/negative-input case is empty.

## 2. Selecting only hot copies by magnitude

For each original slot i use the same finite linear functional on
sequences (including the character, the original outside mask and
Mellin twist). Denote its value on Z by Z_i and on H_gc Z by F_i(c).
For a fixed grid c_j=.5+1.1^j t0, 0<=j<=m, with F_i(c_m)=Z_i,
write P_ij=F_i(c_(j+1))-F_i(c_j). Choose positive thresholds
eta_j with sum eta_j<=.1, e.g. a constant times (j+1)^(-2).
Call j active in i when |P_ij|>=eta_j |Z_i|, ignoring zero slots
as their product vanishes. This selection is made separately at
each character; all estimates after selecting are positive and
can discard the restrictions on characters when taking moments.

If j is the greatest active index across all five and i realizes
it, then |F_k(c_(j+1))|>=.9 |Z_k| for every k. Put t=1.1^j t0.
If a second slot l has an active r<=j with 1.1^r t0>=.7t,
take two copies of i, one of l and one other k as the hot group.
Replace those four copies in absolute value by
 P_ij, P_ij, P_lr, F_k(c_(j+1))
with cost at most (eta_j^2 eta_r .9)^(-1). On the formal free
lengths after dualizing the first three slots the total exponent
is at most 2-2t-.7t+1.1t=2-1.6t before the sieve costs.
Otherwise take two copies each of i and a different k. The latter
has |F_k(c_b)|>=.9|Z_k| at the least b with 1.1^b t0>=.7t,
since all layers from b onward are inactive in k. If b>0 then
1.1^b t0<=.77t, so the formal dual/direct length is <=2-.46t.
If b=0 this is a bottom-scale case. If no index is active, all
|F_i(c_0)|>=.9|Z_i|. Smooth profiles may be used with the same
calculation if their transition widths are a sufficiently small
fraction of t; the constants in the length margins then decrease.

The point of the selection is to make it inside
 |prod_i Z_i|^2 = product of two copies of each slot.
Only the four selected copies are replaced. The other six copies
can remain original, independently of which four were used,
since this is a pointwise inequality. One must still assign all
auxiliary factors created by the replaced copies.

## 3. Outstanding quantitative issue

If the original slots are at excess delta above 1/2 and t is much
smaller, (1) with a transition of width t can expose a cofactor
of length A^delta carrying a weak sieve at scale t. Its crude
harmonic mass is of order at most delta/t up to Fourier costs,
not uniformly bounded. Taking absolute values of several such
cofactors can lose more than the thin-slot gains. Neither the
projection identity nor the active-index argument removes this
cost; no bound on this remaining case is asserted.

