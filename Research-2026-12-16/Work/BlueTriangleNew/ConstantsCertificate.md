# A small exact calculation that helps; a large integer enumeration does not

This certifies one fixed-constant calculation in the unconditional Rankin/Selberg proof of EqualDilationContraction. It is not checked in Lean, does not bound the distinct-scale term, and does not enumerate the target integers. A second analytic taper, DilationDistribution.md, has a wider range, but these are independent choices of coefficients.

Take \(\sigma=1+c/\log R\) with \(c=3\) and \(V\le R^\beta\) with \(\beta=47/1000\) (retain all other hypotheses of ExactWeightDilation). The same elementary proof of the Rankin inequality applies with \(4\) replaced by \(c\). In the limit the upper estimate is
\[
 C\le \frac{e^{c\beta}}{1-e^{-c}}-
  \int_0^1\frac{(1-e^{-cx})^2}{(1-e^{-c})^2}
 e^{-c(1-x)}[e^{c\beta}-e^{-c(1-x)}]\,\frac{dx}{x}.
\]
For the subtraction it is enough to restrict to \(x\ge1/80\): for arbitrary fixed positive \(x\), \(\lambda_p\) for \(p=R^x\) is the formula in the original note with \(G(R/p)\) restricted to \((j,p)=1\), and this restriction changes the ratio by \(o(1)\) uniformly for \(x\ge1/80\). For example, the omitted \(G\)-mass is at most \(G(R/p)/(p^\sigma-1)\) by multiplicativity. Mertens on each fixed logarithmic interval then gives the prime mass. The variable \(v=e^{-c(1-x)}\) runs monotonically over each interval and \(v(e^{c\beta}-v)\) is concave, so its minimum is at an endpoint; the other factor is increasing. On the interval \([k/80,(k+1)/80]\) the mass \(dx/x\) is at least \(1/(k+1)\). Of the two endpoint enclosures take the smaller lower bound.

ConstantsCertificate.py carries out those finitely many inequalities with integer arithmetic and outward rounding. It bounds positive exponentials by a Taylor polynomial of degree 40 plus a geometric remainder: for \(x\le4\), the remaining sum is ≤ \((4/37)\) times term 40, which is <1/8 of it. Negative exponentials are enclosed by inversion. The verified upper is below 0.989; the asymptotic \(o(1)\) is absorbed for sufficiently large R, giving a strict 0.99 contraction. No floating-point assertion is used in the certificate.

A finite computation of \(A(N)\) itself can test signs or a particular conjectural estimate, but cannot prove the uniform asymptotic without a theorem reducing the problem to a certified finite range. No such reduction was derived here. For example even getting \(V=10\) under the original \(V\le R^{.01}\) would require \(R\ge10^{100}\); the .047 improvement is not a reason to enumerate. The stronger smooth-taper proof has a wholly different bandwidth.

