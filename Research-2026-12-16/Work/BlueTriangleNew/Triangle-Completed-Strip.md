# Complete high-denominator box and exact integrated Haar kernel
Paper derivation using previously verified Lean bounds, not a new Lean theorem.

Let Q0=floor(N/2), U=N−D. Use guardDen with P,Q ≤ Q0,
T < N²/4, and the hypotheses of rem_cost. Restrict both denominators
to Q0 < q,r ≤ U, retaining q != r initially. No coprimality restriction.
1. Restore the distant terms using BlueMobius.distant_sum with the entire
   restricted predicate (still excluding localEdge).
2. For every averaging endpoint Y, restore localEdge using
   BlueMobius.remove_local, uniform in arbitrary g.
3. Restore q=r only now, as complete pairs of denominator packets.
   Cauchy–Schwarz and reflection bound each absolute same-q reflected
   product by its clipped packet energy. TriangleSpectrum.packet_energy
   gives 4Nh q|b_q|². Here b_q=mu(q)log(N/q)/q, and sum of 1/q in
   the top half is at most 2, so these restored terms cost O(Nh).
The other two costs are O(Nh log N) each. The 1/h normalization
and dyadic sum give O(N log² N).

The completed expression is exactly a reflected product of the single
sequence P_N(B)=sum_(Q0<q≤U) b_q c_q(B) on each side, retaining the
sharp endpoint clip and both Haar signs. The coprime-box EE estimate
and the full-box P_N product are alternative subproblems, not equal.

## Exact integration on common interior rows
Let H be the largest dyadic scale and s=N−B−C. Let f_h be the convolution
of the sign sequence +1 on [0,h), −1 on [h,2h), zero elsewhere, with
itself. When clipping is inactive for all d,d' and M=N,N−h,N−2h,
the exact coefficient is
 W_H(s) = sum_(h=1,2,4,...,H) [11 f_h(s)+8 f_h(s−h)+2 f_h(s−2h)]/(12h).
For example Y+1≤B≤N−Y−1−4H suffices for the i-clipping condition for
this Y. Do not apply this formula to missing Haar summands in boundary
rows or to masks varying with h.

The generating polynomial for f_h is (1−z^h)^4/(1−z)^2.
Put G(z)=22−36z+18z²−4z³. The polynomial identity
 (1−z)^4(11+8z+2z²)=G(z)−G(z²)/2
gives the exact kernel
 sum_s W_H(s) z^s = [G(z)−G(z^(2H))/(2H)]/[12(1−z)^2].
Its support is 0≤s≤6H−2. Total mass and first moment vanish.
For 2≤s<2H, W_H(s)=1−11(s+1)/(12H). In general for s≥2, subtract
from 1 the quantity
 [22(s+1)−36(s−2H+1)_+ +18(s−4H+1)_+ −4(s−6H+1)_+]/(24H).
For angular distance d>0 from 2*pi*Z, the Fourier transform is
 O(min(H³d²,1/d)): each term is O(min(h³d²,1/(h d²))) and one splits
the geometric sum at h=1/d. The transform vanishes at d=0.
This produces a single signed convolution strip on the stated
interior; it is not a bound on its arithmetic correlation.
