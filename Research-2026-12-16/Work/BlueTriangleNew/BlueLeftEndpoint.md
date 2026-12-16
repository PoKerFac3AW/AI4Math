# Exact endpoint: no unbounded monotone slack for general Dirichlet inputs

Paper supplement to BlueLeftSharp with the notation there.
Let psi(T)>=1 be ANY nondecreasing function tending to infinity.
There are real perturbations a(n)=o(log n) with the window
bound (7) of BlueLeftSharp, the holomorphy and polynomial growth
required by BlueEulerStability, and
 int_{T<=|t|<=2T} |F(sigma+it)|^2 dt
           << T^(1+2 delta) log^2(2T) psi(T),                     (1)
but with |S_{f+a}(X)-S_f(X)|/(X log^2 X) unbounded.
No prime support, Euler product or sharp Chebyshev second moment
is imposed in this general sharpness statement.

Use section 3 of BlueLeftSharp, replacing the packet range by
   X/Y <= q=4^i <= X/sqrt(Y),
   Y=min(log X, psi(sqrt X)^(1/(2 delta))).
Here Y tends to infinity and q=o(X). Keep B_q=sqrt(q/X) log X.
The coefficient sum of the amplitudes is O(Y^(-1/4) log X)
and there are asymptotically log Y/(2 log 4) packets. Formula
(3) there is uniform: the generating-sum remainder relative to
the main term is O(1/q), and the cotangent expansion incurs
O((q/X)^2). Distinct carriers are negligible by the same
differencing. Thus a second difference gives a lower bound
   >> X log^2 X log Y
on the absolute difference infinitely often. The window argument
of section 3 still applies since every q exceeds X^.9 for large X.

For the mean-square bound on a doubled height T, packets with
q>2T/c0 have summable negligible norms by (4) there (multiply
the pointwise bounds by sqrt(2T)). For the others in a block
with X>T, the sum of B_q is O(sqrt(T/X) log X), by geometric
summation. Minkowski and (5) therefore cost at most
    C T X^(2 delta) log^2 X
after squaring. But then T>=c0 X/(2Y)>=sqrt X, so
    (X/T)^(2 delta) << Y^(2 delta) <= psi(sqrt X) <= psi(T).
Only one such X>T can occur at large T by the spacing. For
X<=T the amplitude sum is O(log X) and the same geometric
summation of the block norms as before suffices. This proves (1).
The controlled interval sums prevent this example from being
just an isolated endpoint jump.

