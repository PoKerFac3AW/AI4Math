# All short windows survive the near-prime perturbation

Supplement to BlueNearPrimeEuler; ordinary RH. Write e(n) for
Lambda_Z(n)-Lambda(n), supported on the selected primes. Then for
EVERY real interval I in [1,M] of length h, 1<=h<=M, we have
  |sum_{n in I} e(n)| << sqrt(h) (1+log(M/h)).                    (1)
In particular the model preserves the RH Cramer mean square and
the usual RH Selberg short-interval upper bound, not just the
endpoint PNT. This is a statement about the perturbation alone;
the original Lambda-1 is not claimed to satisfy (1) pointwise.

First fix one selected box of scale X and any subinterval of
length at most h<=X. For h<=sqrt X the pointwise coefficient
bound X^(-1/2+o(1)) suffices. For larger h apply the same prime
partial summation as in the last paragraph of BlueNearPrimeEuler
with the sharp subinterval retained. The RH-error contributions
are at most
   O((L/l) sum_q sqrt(q) L^2(1+q))=X^o(1),
which is smaller than sqrt(h). The integral terms are bounded by
   C (L/l) sum_q sqrt(q/X) min(h,X/q)
   = C sqrt(h) (L/l) sum_q min(sqrt(q/z),sqrt(z/q)),
where z=X/h. If z>=sqrt R the geometric sum is bounded and
L/l=log R<=2 log z. If z<sqrt R the sum is O(R^(-1/4)),
so the extra factor L/l is harmless. This proves the local version.
For a nonempty intersection the box scale satisfies X<=3M.
At most two boxes of scale X>=h can meet I by their separation.
The smaller ones cost O(sum_{X<h} sqrt X)=O(sqrt h) geometrically.
This proves (1).

Thus the error in every prefix is O(sqrt M), and integrating the
square of (1) on starting points in [0,M] for length h<=M gives
O(M h (1+log(M/h))^2) by using upper limit 2M. The same argument
works with discrete starting points. The bound persists on adding
the genuine centered sequence by the known RH estimates. Hence
even these physical-space hypotheses and the matching zero data
do not replace the missing analytic identification of the actual
logarithmic derivative to the left of the critical line.

