# Crossing the entire-square frontier with the true signed determinant

This extends VaughanMirrorSignedFull (VSF), and is independent
of the quantitative DI step of SharpMirrorEntireSquare (SES).
Use the original middle shell X alpha~T of BlueMirrorAssembly,
and B(T)=T^(4/7+K0/sqrt(log(2X))) of SES (or any fixed K0
in its stated increment). For fixed eps>0 and two upper exponents
a<=b satisfying

    b>4/7,    11a+4b<=8-eps,    a+(5/2)b<=2-eps,                 (1)

one may remove the following complete signed cross at a cost
O_eps(X^(1-c)) for some c>0 on EACH nonempty shell:

      2<=q<=min(B(T),T^a),      B(T)<q'<=T^b.                  (2)

Take any sharp interval on the first side and any independent
bounded arithmetic mask on the second, any bounded multiplier
of gcd(q,q') (in particular g=1), any lcm interval, and any
order test. Implicit constants can depend on K0. The original
split q<=sqrt(XL)<q' with NO lcm test, and the split
sqrt(XL)<q<q' with the ORIGINAL lcm>X (or >X L^.05) may be
taken together. In either case retain q'>sqrt(XL) when
entering the original triangle. The argument estimates the
entire frequency determinant range; it is not a statement
only on the rough or long part of a gcd projection.

For a concrete strip take T>=X^.98. Then sqrt(XL)<T^.511
for large X. With a=.511, b=.594 both tests (1) have fixed
slack (7.997 and 1.996). Thus ALL of the small side against
B(T)<q'<=T^.594 is saved, as is the adjacent large side up
to T^.511, with both original pair cuts. Other strips are
(a,b)=(.49,.603), (.40,.635), (.35,.655). At the latter two
the actual lower Farey gate restricts the nonempty heights.
In general at T=X^t the whole small side is covered through
each b below
   min(2-11/(8t), .8-.2/t)
by a fixed margin, when this minimum exceeds 4/7. This happens
for t>77/80 by a fixed margin. This does not include the
near-equal cross q close to the four-sevenths frontier.

## Checking the enlarged domain and absent lcm cutoff

Split into doubled bins q~A=T^u, q'~B'=T^v, intersecting the
sharp endpoints. Constant factors in the lengths change the
following inequalities by O(1/log T). Distinct denominators
imply distinct primitive fractions. The two actual theta
cutoffs imply
   A B' >> X/L^3,    g=(q,q') << L^3 A B'/X.
Consequently u+v>=1-o(1), u<=v+o(1), T is a fixed power of X
or larger, and (1) implies v<=2/3-c0, u>=1/3+c0 for some
c0>0: use 1-v-o(1)+(5/2)v<=2-eps+o(1).
Also 3u+4v<4 with fixed slack. If v<=.6 then
 3u+4v <= 3(8-4v)/11+4v <= (24+19.2)/11<4;
if v>=.6 then 3u+4v <=6-3.5v<=3.9.
The test 7u+4v<6 follows by averaging with 11u+4v<8.
All margins are uniform, and u<=.53 for large X by (1)
and v>=4/7-o(1). Write m=u+v-1 and gamma=log_T g. Thus
 -o(1)<=m,   0<=gamma<=m+o(1),   m<=u/4-c1
for a fixed c1>0 by 3u+4v<4. In particular I=A/g,
J=B'/g are both at least T^(.24) for large X. The bounds
.4<=u<=v<=.61 imposed in VSF are not required.

Here are the precise checks on that proof. In VSF (2) the
bound on k stays K=O(L^3 A B'/(g X)) by the theta support
alone. In particular K=o(min(I,J)) as A,B'<=T^(2/3+o(1)).
The lift and complete carrier in VSF (3) are unchanged,
including c|X+h, as is the count
 Z<<X^(2s) T^m/g of the h,k pairs for small fixed s>0.
The optional gcd multiplier can be carried as a scalar at
fixed g. No lower lcm test has been used; every optional
one still gives an interval on j or the final free variable.

For the HB selection put z0=m-gamma+lambda with lambda>0
small fixed. Then z0>=lambda/2 and 2z0<(u-gamma)/2 with
fixed margin. Thus the same factor selection in VSF section
2 applies, including its free-slot alternative. When Cauchy
is taken, |h| K V<<X^(2s) T^(m+u/2)=o(X), so a zero completed
frequency still forces k v'=k' v and h=h' (here v,v' denote
the two factor variables, as in VSF). In the relative squared
bound (5) of VSF the three exponents before the small s
allowance are at most
   -lambda,   2m-u/2,    2m+3u/4-v.
They are strictly negative by the tests above. In the free case
the relative exponents are at most u-1 and
u+(5/2)v-2+lambda, again strictly negative. The reciprocity
correction stays O(L^3) in argument by the upper bound on k,
so the logarithmic variation estimates are unchanged.
Choose s small last. All complete-period, divisor, interpolation
and endpoint costs are those in VSF, with uniform slack; the
restored sum costs X/g times a fixed power saving. The harmonic
sum over g and all doubled bins preserves a power saving. This
also proves the claim after summing O(log X) shells.

This method does not require deleting a large-D vector first.
In particular it applies to any chosen subset of exact gcds
left by ProductGate, as well as the uncut pairing. For a sharp
arithmetic cutoff on the VSF SHORTER q side, the interval
hypothesis must not be dropped: the proof uses its Mobius
structure. No estimate for an arbitrary matrix of pair masks
is intended.
