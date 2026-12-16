# Removing the subpower density loss in BlueHarperRoughSlots

Under the same dependencies as BlueHarperRoughSlots (BRS), take
h=K/sqrt(l), l=log log(2X), with any fixed K>0. The conclusion
remains O_K(X L) on a single doubled interval. Change only the
initial rough cutoff in section 3, then open an intermediate
alphabet solely on the genuine long-slot branch. Details follow.

In BRS section 3 take the fixed initial cutoff U0=.005 in place
of u=1/log l. For sufficiently large X we have z=100 h<u<U0.
The two near-critical slot harmonic bound in that section becomes
O(h/L), with an absolute constant: all harmonic masses there use
U0 in place of u. The new cost is O((1+z L) l h/L)=O_K(1).
In BRS section 1 the identical arithmetic holds for actual primes.
All other strict margins of section 1 remain valid.

For an initial chosen subset, do not change anything further.
On an initial long-slot box let a be its long free variable,
and r0 the product of all other HB slots (not the x factor).
It satisfies log_T r0<=b+O(1/log T). Use the identity
  1_{Pmin(a)>T^U0} = 1_{Pmin(a)>T^u}
               sum_{e|a, p|e implies T^u<p<=T^U0} mu(e).
Write a=e A. The right side has 1_{Pmin(A)>T^u}; no gcd test
between e and A is permitted. Bin e and A on doubled intervals,
using smooth partitions for A. The old smooth weights on e A
and possible log(e A) remain. The number of representations and
of all bin incidences at fixed t=r0 e A is bounded by a fixed
power of tau(t), not by a separate sum over bins.

If the lower product length of r0 and e reaches T^b, take the
smallest increasing prime prefix of e that suffices when attached
to the r0 slots. If the r0 length alone suffices take the empty
prefix. The resulting subset lies between b and b+U0+O(1/log T)
in exponent, hence below c. Use precisely the prefix separation
of SMS section 4, here with squarefree e, so strict ordering of
the two pieces suffices (non-squarefree e contributes zero).
The original e bin separates by Perron. Ratios of products of
the fixed initial and resulting doubled slots have bounded size
on each nonempty box. In particular the smooth dependence on
e A is separable. Assign g only AFTER these choices as in BRS
section 5. This is a selected subset for the SQ estimate.

Otherwise r0 e is still at most T^(b+O(1/log T)) and the long
variable A is of exponent >=theta-z-b-o(1)>.41. Only now apply
BRS section 4 to A with its original moving u, imposing (A,x)=1
exactly (automatic before de-sieving). The other factors are
rough at least at u, so the band defect support proof is unchanged.
The added divisor slot can be paid by taking any sufficiently
large fixed power of tau in sections 3 and 4. The multiplier e
of this note is already in the short tuple, distinct from the
Brun divisor in section 5, and its product with r0 was capped
before that divisor was extracted. Thus the complementary
length after all extractions still has exponent <=b+z+o(1).
This proves the stated endpoint without assuming a fundamental
lemma with fixed level and vanishing relative error.

