# A single true cofactor matrix with both endpoint bands removed

Paper result under ordinary RH. Let K^delta<=M,H=K/M<=K^(1-delta),
L=log K, J=L^(1/3), and choose 20a<delta. For s on the unit grid
in [aL,2aL] put U=exp(s), U0=sqrt U and take the linearly averaged
Mobius cutoff lambda at these two endpoints. Write z=lambda*1.
There is no V in the matrix to be estimated.

Fix b smooth inside (0,1), d0>0 a lower bound on its support, and
a fixed smooth theta equal to one on [0,1], zero on [2,infinity).
Set X0=U0 exp(J), X1=d0 M U exp(-J)/4. Define
 F_s(n)=-sum_{yr=n,y>1} z(y) Lambda(r),
 R0_s(n)=-sum_{yr=n,y>1} z(y) theta(y/X0) Lambda(r),
 R1_s(n)=-sum_{yr=n,y>1} z(y) (1-theta(y/X1)) Lambda(r),
 C_s=F_s-R0_s-R1_s.

Thus C_s uses only X0<y<2X1. Let C_{sj} be C_s with a fixed smooth
dyadic partition in y, y comparable to 2^j, of uniformly bounded
overlap and derivatives in the scaled variable. There are O(L)
nonempty j. For the original signed shell and its normalized norm:

 (average_s |B(f,f)-B(C_s,C_s)|^2)^(1/2) << K L;                        (1)
 E(sum_j u_j C_{sj}) << K L sum_j |u_j|^2,                              (2)
 |sum_{j,k} u_j v_k B(C_{sj},C_{sk})| << K L ||u||_2 ||v||_2.          (3)

Here (2),(3) hold for EVERY s and arbitrary complex vectors, not only
one dyadic block at a time. For (1), f=Lambda-1, and the same result
holds with separate profiles by using a common d0. All these bounds
are at fixed K. The all-ones vector has squared norm of order L;
(3) gives only K L^2 in this direction, not the target K L.

## 1. Two sparse projections

The transform of F_s differs negligibly from that of f since
 f-F_s=lambda*log-1 and U<=sqrt H. In the low packet, z(y)=0 for
1<y<=U0 and sum_{1<y<=2X0}|z(y)|^2/y <<(1+J)^2/L^2 by
VaughanExtremeTail section 1 (replace J by J+log 2).
Each fixed y is in U0<y<=2X0 for O(1+J) grid points since log U0=s/2.
For any average_s |h_s|^2<=1, weighted Cauchy as in VaughanConstantRMS
gives squared reciprocal mass O((1+J)^3/L^3) after averaging h_s R0_s.
The zero sampling and physical transfer of VaughanExtremeTail apply
since 2X0<M, so
 E(R0_s)<<K(1+J)^2,  E(average_s h_s R0_s)<< K(1+J)^3/L.               (4)

For R1_s, discard y beyond M U H^(1/4) by a smooth cutoff as in
VaughanLongCofactor; the discarded transform is rapidly small.
On using the explicit formula on r and Poisson in y, proceed as in
VaughanSupercriticalMixed, with 1-theta(y/X1) in place of w(r/V).
At the stationary point y=t l/(2 pi k) for reduced frequency k/l
this lower-edge weight is
 1-theta(t l/(2 pi k X1)).
It is a smooth function of t/M and (k/l) U exp(-J), constant near
zero in the second variable for positive t/M in the fixed shell.
The negative side follows by conjugation on each real input.
The same rational box and support conditions apply:
 l<=U,    1<=k<<exp(J) l/U,    l>>U exp(-J).
The coefficient mass is O((1+J)^2/L^2) by section 2 of that paper.
Each fraction again occurs at O(1+J) grid points. The common height
Fourier modes and rational sampling give (4) also for R1_s. Neither
estimate requires U0 fixed across s; only fixed margins and a
uniform log(U/U0) comparable with L were used.

Apply s-duality to the mixed B(f,Ri_s), with E(f)<<K L^2.
The RMS cost is O(K sqrt L (1+J)^(3/2))=O(K L). All products of
two removed packets are individually O(K(1+J)^2) by (4).
Expanding F_s=C_s+R0_s+R1_s proves (1).

## 2. Uniform operator bound on the actual interior matrix

Split the dyadic partition into blocks with full support y<=M and
the others. In the first group the squared reciprocal mass after
weighting by u_j is O(sum |u_j|^2/L) by bounded overlap and
VaughanLocalTail. Integer sampling in VaughanExtremeTail followed by
physical transfer gives (2) on this group.

In the second group write Y=2^j, so Y>>M and Y<<M U exp(-J).
All rescaled smooth profiles including the endpoint factors have
uniform seminorms. Use the stationary reduction of VaughanLongCofactor;
the nonnegligible rational frequencies have
 k/l comparable to M/Y,  1<=l<=U,  1<=k<<U.
After extracting the common phase Omega(t) of VaughanSignedSampling
section 2, the leading coefficients are sqrt(l/k) F_l times
uniformly smooth functions of t/M and (k/l)Y/M. In each block their
squared mass is O(1/L) by sum l|F_l|^2<<1/L, since the sum of 1/k
over a doubled positive k range is O(1). A fixed k/l occurs in O(1)
of these dyadic ranges, not O(L). Expand the common height variable
smoothly, with mode envelopes uniformly summable, retaining this
bounded overlap. For each mode the weighted coefficient mass is
O(sum |u_j|^2/L) times the squared envelope. The union rational box
has product O(U^2)<<M^(1-epsilon). Apply VaughanSignedSampling (2)
to obtain an ordinate norm squared O(M sum |u_j|^2), after summing
the norms over modes. The stationary remainders cost at most
 O(sum_j |u_j| U/sqrt(M 2^j))=O((U/M)||u||_2)
pointwise, negligible in the same estimate. Physical transfer
proves (2), and Cauchy proves (3).

## 3. Same parameter as the hard peak removal

In the range of VaughanSameEndpoint take a smaller a if needed.
Choose U0=sqrt U throughout instead of a constant, as justified by
the uniform margins in that proof. There is a common pair (s,tau)
for which (1) here holds pointwise with a larger constant, and all
conclusions there remain true: simply include the high-probability
s event of (1) when choosing the good cell. It is unaffected by
moving tau inside the cell. In particular the actual central C_s does
not change at all during this move.

One may strengthen the comparison as follows. Group R0_s as a single
low packet and put all terms with y in the high part 1-theta(y/X1)
in one additional packet. Since y<=2X1 implies r>=2V where
V=H exp(J)/U on the physical support, only the high packet changes
when passing from F_s to T_c or T_h in VaughanSameEndpoint.
For T_c this packet has transform S(R1_s)-S(I_c) up to rapid errors,
so its energy at the selected parameter is O(K L) by (2) there
and the good-cell bound on ||I_c||^2 in its section 5. Adding these
two packets to (2),(3) therefore preserves the operator estimates.

For T_h the high packet differs from the centered one by P+R of
VaughanSameEndpoint. Require in addition the small cell-supremum
bound for B(P,G) from its section 4 with every fixed interior
G=S(C_{sj}) and G=S(R0_s), S(R1_s). Their norms are O(sqrt(K L))
by (2),(4), and the finite union of O(L) exceptions still has
power-saving measure. Choose the zero in the SAME resulting cell.
Then B(P,P)=0 and every entry of the two signed matrices differs
by O(K^(1-c)), using also its section 1 for R. Thus the difference
in operator norm is O(K^(1-c')) for a smaller positive c', despite
the large high-packet norm on the hard side. There is no claim of
a positive-energy bound for that hard packet.

These analytic conclusions are not Lean verifications. What remains
for the full signed interior shell is to improve the normalized
constant-direction projection by a factor L, or to recover that
saving in the sum over shells.
