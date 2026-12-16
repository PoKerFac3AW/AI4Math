# Quintic horizontal extension when one denominator is below the cubic boundary

Paper corollary to MirrorCubicProfile (MCP), with exactly its
ordinary RH hypothesis and original BlueMirrorAssembly setup.
In the following all displayed costs are sums of the absolute
values of shell integrals, separately for mixed and large-large,
with all gcds and either lcm threshold as in SES.

Let L=log(2X), J=log L, T>=X^.86. Choose on each shell independent
sharp denominator intervals inside [2,T^(4/7+d_i(T))], i=1,2,
where 0<=d_i<=1/(1000J). A sufficient condition for the joint
cost O(X L^2) is

 sum_T d_1(T)^(3/2) + sum_T d_2(T)^(3/2) << sqrt L,
 sum_T (d_1(T)d_2(T))^(3/2) << 1.                              (1)

One uses the MCP per-shell proof, not its final uniform square
conclusion. The positive squared norms before the original lcm
restriction are O(X L (1+L d_i^3)) independently. Therefore the
nonconjugate product pays at most a constant times
     X L (1+sqrt(L)d_1^(3/2)) (1+sqrt(L)d_2^(3/2)).
Use SharpMirrorEntireSquare section 2 for restoring the lcm cut
and removing the diagonal. This remains valid for distinct
intervals by the same endpoint argument, or by subtracting
four upper rectangles before the arithmetic estimates. The
original diagonal is counted on the intersection. Thus (1)
suffices, including for disjoint intervals. We may use a fixed
number of such choices after a disjoint partition; no norms
of arbitrary submatrices are asserted.

In particular take d_1<=K0 L^(-1/3), and take
     d_2(T)=max(0,(1/2+K L^(-1/5)) log X/log T - 4/7)
on T>=X^(7/8-K L^(-1/5)), zero elsewhere. Both K0,K>0 are
arbitrary fixed constants. The latter profile is nonzero on
O_K(L^(4/5)) shells, each value O_K(L^(-1/5)); hence its 3/2
powers sum to O_K(L^(1/2)), and (1) follows. We may therefore
remove all original terms in the following region:

       T >= X^(7/8-K L^(-1/5)),
       min(q,q') <= T^(4/7+K0 L^(-1/3)),
       max(q,q') <= X^(1/2+K L^(-1/5)).                        (2)

To avoid double counting, intersect the shorter-side cutoff
with the longer one, then split according to whether the first
denominator is below the shorter cutoff; when not, the other
denominator must be below it. Split further at Q=sqrt(X L).
This is a bounded number of disjoint interval rectangles.

For T>=X^(7/8) the smaller-side condition in (2) is automatic
for the entire mixed term, since Q<=T^(4/7+K0 L^(-1/3)).
This delivers the full mixed term up to the displayed longer
denominator on these shells. It does not control the region
where BOTH denominators are above the cubic boundary.

