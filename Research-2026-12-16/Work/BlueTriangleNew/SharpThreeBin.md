# Fractional packing below the sixth-moment transition

Use the arithmetic expansion and slot choices of VaughanJointSieve.
For any fixed rho>0 and tiny epsilon>0 (epsilon<.001) take
 .19<=h<=1/4-rho,        a=(1-h)/2+o(1).
Then its aggregate bound through A<=sqrt(N/H)/J holds on EVERY
block except possibly those with five distinct free slots all in
 [A^(1/2-2 epsilon), A^(1/2+2 epsilon)].
On the exceptional blocks all remaining slots have product at most
 A^(h/a-1/2+11 epsilon).
The statement concerns these HB terms, not a classification of
the integers n themselves. This is a paper estimate.

Indeed choose the exponent mesh gamma sufficiently small relative
to epsilon and rho divided by the fixed slot count. In units of a,
take the smaller direct and dual exponents allowed in (1) there.
Call these nonnegative sizes y_i in decreasing order, S their sum.
For some fixed eta>0 depending on rho,
 S<=8/3-eta,     y_i<=1/2+nu,
where nu can be made arbitrarily small relative to eta,epsilon.
The first inequality uses S<=1/a+O(gamma)=2+h/a+o(1)+O(gamma).
The second uses the direct choice for the short Mobius inputs.
If y_5>1/2-epsilon, the original first five inputs are free and
their actual sizes satisfy the stated restrictions; their product
also gives the remaining-slot bound since n<=N. Pad with zeros
if necessary. Suppose instead y_5<=1/2-epsilon.

Place two copies of each slot into three bins of capacity strictly
less than 2. Repeated copies in the SAME bin are legal.
First consider the slots of size greater than 1/3; there are at
most seven. When there are at most six such slots, distribute the
first four doubled (padded with zeros in this step) with counts
3,3,2, then place any remaining large copies to bring the counts
to at most four in each bin. Any bin of size four includes a slot
bounded by 1/2-epsilon; its total is <=2-epsilon+3nu. The bins of
at most three copies also have fixed margin.
If there are seven, put both copies of the largest two in one bin.
Their total is below 2-2 eta since the last five exceed 5/3
before duplication. Put one copy of each of the last five into
each remaining bin; their sum is <=5S/7<=40/21.

Now place all as yet unassigned copies, each of weight y<=1/3,
one at a time in a currently lightest bin. Its load after that
placement is <= (2S-y)/3+y <= 2-2 eta/3. Hence the three bins
have fixed margins. Each has weight 1/2 in the fractional cover,
so all multiplicities are exactly one with total cost 3/2.
VaughanJointSieve applies directly, with the same fourth moment
transition convention. In particular unequal four-slot profiles
do not form an additional exception in this range.

