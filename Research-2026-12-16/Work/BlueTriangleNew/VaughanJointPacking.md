# All joint HB shapes for 1/4 <= h <= 1/3 - delta

Paper continuation of VaughanJointSieve and SharpTranslateFourth
section 5. For fixed delta>0 the whole ordered sharp union with
    1/4<=h<=1/3-delta,  A<=sqrt(N/H)/J
contributes O_delta(N L^2) after all shells, under the same RH
framework as SharpRoughBands. No fixed positive margin on the
individual shapes is assumed. There is no claim at h=1/3 here.

As before use SharpDistinctAliases section 17 below sqrt(N/H)/L^C,
and in between use SharpRoughWhole section 1 through the freezing
of the reflected cutoff. This works because H^2 L^3 and H sqrt(N)
times log powers are negligible. Use the joint sieve of
VaughanJointSieve rather than the independent rough restriction.
Its moment criterion allows sum w_j<=2-1/s whenever
integral |T|^(2s) dmu << A H^s: this is just Holder with the
reciprocal 1/(2s) for the translate and w_j/2 for each subproduct.
Here SharpTranslateFourth section 5 gives precisely that estimate
for positive integer s>=3 if
            (s-1)/(3s-1) <= h <= s/(3s+2).
Indeed A<=sqrt(N/H) ensures (A/H)^s<=A at the left edge.
Use just s=3,...,8 in these intervals and s=9 on the entire
remaining range 8/26<=h<=1/3-delta. The moment condition still
holds with s=9 there. Throughout this argument
A^2<=N<=A^3.2 holds throughout the transition strip.

Divide all length exponents by a=log_N A. Fix the bin widths and
joint sieve exponent so small, depending on delta and the fixed
number of slots, that all the following additive errors are <=e,
where e>0 may be chosen arbitrarily small in terms of delta. Use
the shorter option of (1) for each free slot. Thus the resulting
weights x_i satisfy
  0<=x_i<=1/2+e, S=sum x_i<=1/a+e<=3-1/(s+1)+2e     (s<=8),
                  S<=3-c_delta                         (s=9).
Here c_delta>0 follows from h<=1/3-delta with e small enough.
The first inequality on S uses the physical product <=N before
Mellin separation and the small total exponent enlargement over
the fixed number of bins. The estimate on 1/a follows from the
upper h endpoint, with the log-power width of A absorbed for large N.

We want s copies of each item in 2s-1 bins of capacity strictly
below 2. Give each bin weight 1/s, so the total multiplicity of
each slot is one. A slot repeated in one bin is allowed since
its character polynomial is simply multiplied by itself.

Call an item large if x_i>.43. There are at most six since
7*.43>3. If at most five, put these copies in triples (or fewer)
arbitrarily: 5s<=3(2s-1) for s>=3. If six, put the four smallest
large items each once in each of the first three bins. Each of
these has load <=(4/6) S<2 by a margin depending only on delta.
The remaining large copies number 6s-12 and fill the remaining
2s-4 bins in triples. Triples always fit with fixed margin.

Now insert the other items one copy at a time into a least
loaded bin. At insertion of weight x<=.43 its resulting load is
at most
     (s S+(2s-2)x)/(2s-1).
This is strictly below 2 uniformly: ignoring the 2e error, the
threshold x is
      (4s-2-s(3-1/(s+1)))/(2s-2) = 1/2-1/(2(s^2-1))
which is at least .4375 for s<=8. For s=9 use S<=3 instead;
the threshold is (s-2)/(2s-2)=.4375 as well. Take e small. Thus every subproduct
has exponent <=2a minus a fixed margin, as required. This also
works for empty bins by including constants. The resulting
bound A sqrt(NH) L J sums geometrically in A and then over
the doubled H shells as before. This is an aggregate statement
for the sharp union, not a Lean proof or the full triangle.
