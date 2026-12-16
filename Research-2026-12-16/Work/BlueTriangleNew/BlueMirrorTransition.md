# Full mirror off-diagonal through D = X L^.05

Paper corollary, same notation, hypotheses and continuous cutoffs as
BlueMirrorAssembly. Both the mixed q<=Q<q' and large Q<q<q'
parts may be restricted to D > X L^.05 there, with no change
to the O(X L^2) remainder. For the large-large part retain the
separate diagonal estimate as before. In fact either off-diagonal
piece restricted to any interval in (0,X L^.05] costs O(X L^2).

Here are the parameter checks for this change. The determinant strip
is still |k|X/D<<L^3, now |k|<<L^3.05. For G>=L^B and V>=exp(L^.4)
the arbitrary fixed polylogarithmic extension in BlueMirrorG applies
with the continuous changes of BlueMirrorAssembly. A D interval is
a size interval in either of the individual variables used for
summation by parts. The same is true for SignedLcmBV and
SignedLcmAverage; increase B,C for the auxiliary fixed powers needed.
In all absolute boxes the estimate after the two-kernel integral is
 O((log L)^O(1) GUV/|k|) per A bin before summing k, since
 (X/D)/(1+X|k|/D) <= 1/|k|.
Here A<=a<2A. Thus the geometric sum in the last free denominator
bin is at most O(X L^.05), not O(X). In V<exp(L^.4), the resulting
total is O(X L^1.85 (log L)^O(1)) from at most O(L^.8) pairs
of U,V and O(L) choices of A. In G<L^B, V/U<=L^C there are still
only O((log L)^3) boxes (X/L^3 << GUV<=X L^.05), and this covers
the large-large small G case since U >= Q/(4G) there.

In the remaining mixed range G<L^B and V/U>L^C apply the same
progression estimates as BlueMixedSmallG outside its (1). In (1)
the freezing and exact prefactor are unchanged since U>=X^.31,
V<=X^.69 still hold. The changes to BlueMirrorSmoothSwap are:
* V/U<=exp(L^.90) or A<=exp(L^.90) costs O(X L^1.95 (log L)^O(1)).
* The carrier scale X b |p-p'|/(gU) is now bounded below by
  a constant times V/L^.05, still at least U^.98. All variation
  estimates use |k|X/D and therefore do not change. Size intervals
  and the CRT sieve are unchanged.
* The retained range costs O(X L^(2+.05+.375+.74*(sqrt(2)-2))
  (log L)^O(1)), hence o(X L^2).
All margins are asymptotic for each fixed choice of B,C.
More generally replacing .05 by any fixed number less than
.74*(2-sqrt(2))-.375 is possible. This is not a bound at a fixed
positive power of X above the transition.
