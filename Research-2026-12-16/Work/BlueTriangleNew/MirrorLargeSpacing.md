# Large-large interactions above the denominator spacing threshold

Companion to MirrorAllLater and MirrorLaterExtension. The proof is for
the continuous nonconjugate integral of BlueMirrorAssembly. No alpha,
numerator or denominator global removals from the mixed case are used.
Orient large q<q' with q>Q=sqrt(X L), g=(q,q'), u=q/g. Fix any
0<beta<delta<1 and put A=L^delta, B=L^beta. All terms satisfying
    g >= (q²/X) exp(A),    a >= u exp(-B)                     (1)
together contribute O(X L²), where a is the numerator at q. Precise
meaning: the all-D restricted off-diagonal before any lcm cut. In fact
these terms have lcm > X L^.05 on the support if q'/q << exp(A/2)
only vacuously: in that case there is no overlap.
A second restriction to arbitrary larger lcm is NOT asserted.
The bound on (1) does not claim that all large-large terms are controlled.

For restoration, g<=q implies q<=X exp(-A); also g>=L exp(A).
At this fixed gcd any q'<=q with a distinct fraction has separation
>=g/q²>=exp(A)/X. Thus as in MirrorAllLater only the identical fraction
must be subtracted, paid by the single-q bound of BlueMirrorAssembly.
The support width O(L³/X) excludes every off-diagonal with
q'/q<=exp(A/2), by the same argument. In particular if lcm<=X L^.05
then separation >=1/(X L^.05) but this ALONE need not exclude the
overlap. If that lcm restriction is required, bound the shallow piece
separately by BlueMirrorTransition on (1), not by discarding it
absolutely. Indeed (1) gives G>=L^C for every fixed C, and the new
cuts are size intervals in g,u,a individually, independent of v=q'/g.
Thus the G-large progression and reciprocal-sum bounds in that note
are unchanged (and V<exp(L^.4) still has its absolute bound).
The small-G cases are absent.

Set d,r,t,D,R,T,Y as in MirrorAllLater. The condition on g in (1)
is an interval in d at fixed r,t, independent of a. The large sieve
constant is now O(X/D+T²). Relative to X/D it is
    O(1+R exp(-A))
on any nonempty box, because DT is comparable with q and d r=g.
The large r cost therefore becomes
  X L^C sqrt(1+R exp(-A)) sqrt(1+T/Y) / R
  << X L^C exp(B/2) (R^(-1/2)+exp(-A/2)).
This gives an arbitrary log saving for R>exp(3B).
For smaller R, D>>exp(.9A) and T/Y<<exp(4B), so the small-r proof
applies subject to the changes below. Individual r summation costs
at most O(exp(3B)), harmless since each saving can be sized to beat
any fixed power of exp(B).

Choose sigma=1-delta/4, kappa=1-sigma, so Rankin gives for n<=X^4
 # {v|n:v<=V} << V^sigma exp(O_delta(L^(1-sigma))).
For (A) of MirrorAllLater use H=exp(kappa A/100), Z<=2X exp(-A)
in place of the old upper limit. In its proof take large prime threshold
H^(kappa/4). At most 1+4/kappa large factors suffice if they reach H;
otherwise the first removed product reaching H is <=H^(1+kappa/4),
costing O(H^(1-kappa/2)) choices by Rankin. The congruence count is
unchanged since X+k is positive and <=2X. This gives
    #{z~Z: ||X/z||<=1/H} << Z H^(-kappa/3),   H<=Z<=2X exp(-A).
Take long repetitions J>=exp(kappa A/10); this pays all their terms
exactly as before, because z=d l<=q<=X exp(-A), and all saved exponentials
dominate exp(CB) for each fixed C.

On the short repetitions l<=exp(kappa A/8). In (B) the sieve constant
is unchanged up to an absolute factor. Choose the h,b,v truncations
as powers of exp(B), and frequency tolerance exp(FB)/Y. For T>=exp(A),
l<=T^(kappa/8), so a nonzero divisor target costs a fraction
 << l T^(-kappa) exp(O_delta(L^(1-sigma))+O_F(B))
of T/l after counting the possible shifts. The zero target now allows
 O(D + exp(O_F(B)) D³/X)
pairs d,d' before normalization by D². This is negligible because
D>>exp(.9A), D<=X exp(-A). Dyadic tree losses are absorbed as before.

Finally T<exp(A) gives Y<=exp(2A), and D>>sqrt(X) exp(-A)
from q>Q; the Suzuki estimate for d=w n still applies with
log(D/w) comparable to L, log(Xa/(t w)) comparable to L.
The second term relative to D/w is O(q/(Xa))=O(exp(-A)).
This finishes (1), including all dyadic and integral costs.

