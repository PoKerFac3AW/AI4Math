# Joint cofactor weight in the actual hard determinant tail

Paper-level exact identity and restricted estimate. This is not a bound on the entire tail or on the centered Goldbach triangle.

Let \(f(n)=\Lambda(n)-1=(a*1)(n)\), with \(a(n)=-\mu(n)\log n-1_{n=1}\). In the hard reflection determinant on \(J=(A,A+H]\), the exact terminal interval belonging to labels \(n,m\) is \(J_\ell=(A,A+(H\bmod\ell)]\), where \(\ell=\operatorname{lcm}(n,m)\). When \(\ell>H\), it is the entire \(J\). On the set of labels with fixed \(\ell\), the gauge term \(W_{J_\ell}(P_n,P_m)\), \(P_n(x)=1_{n\mid x}\), vanishes after summing \(a(n)a(m)\) by antisymmetry. Consequently one can treat the terminal interaction using the actual reflected support \(1_{m\mid N-y}\), not a formal surrogate.

Fix one physical monomial with positions \(x,z=N-y\), or the reflected \(y,N-x\). At fixed \(\ell>1\) squarefree, its coefficient is
\[
 C_\ell(x,z)=\sum_{\substack{n\mid x,\ m\mid z\\\operatorname{lcm}(n,m)=\ell}}a(n)a(m).
\]
It is zero unless \(\ell\mid\operatorname{rad}(xz)\). Let \(\ell_x\) be the product of primes of \(\ell\) dividing \(x\) but not \(z\), and \(\ell_z\) the converse. Then exactly
\[
 C_\ell(x,z)=\mu(\ell)\left(
 \log\ell_x\,\log\ell_z
 -\sum_{\substack{p\mid\ell\\p\mid x,\ p\mid z}}(\log p)^2
 +(\log\ell)(1_{\ell\mid x}+1_{\ell\mid z})\right).
\]
For \(\ell=1\), \(C_1=1\), but its terminal interval is empty.

**Joint-weight proof.** The finite generating polynomial for the \(\mu(n)\mu(m)\) part on fixed \(\ell\) is
\[
 \prod_{p\mid\ell_x}(-p^s)\prod_{p\mid\ell_z}(-p^t)
 \prod_{\substack{p\mid\ell\\p\mid x,\ p\mid z}}
      (-p^s-p^t+p^{s+t}).
\]
Every shared-prime factor at \((0,0)\) has both first derivatives zero. Its mixed derivative is \((\log p)^2\), while its value is \(-1\). Therefore a mixed derivative can only pair one exclusive prime from each side or hit the two derivatives on the *same* shared prime. The two \(1_{n=1}\) edges give the last displayed term. This is a restriction on joint arithmetic weights that is exact for the genuine finite tail: the interval \(J_\ell\) depends only on the combined label, not on its factorization.

An equivalent partial compression fixes squarefree \(m\), lets \(g=\gcd(\operatorname{rad}x,m)\), \(x'=\operatorname{rad}(x)/g\), and sums the entire strictly short sector:
\[
 \sum_{\substack{n\mid x\\\operatorname{lcm}(n,m)>H}}a(n)
 =\Lambda(g)\!\!\sum_{\substack{v\mid x'\\mv>H}}\!\!\mu(v)
 -1_{g=1}\!\!\sum_{\substack{v\mid x'\\mv>H}}\!\!\mu(v)\log v
 -1_{m>H}.
\]
This follows by writing \(n=uv\) with \(u\mid g,v\mid x'\) and noting \(\operatorname{lcm}(n,m)=mv\). In particular, two distinct shared prime axes kill the log branch entirely, without a generic residue-distribution assumption.

**Controlled fragment.** In the shared-prime square branch, all primes \(p\ge N/\sqrt{\log N}\) contribute \(O(N\log^2 N)\) in absolute value even across all terminal intervals. For each such \(p\), its physical variables \(x,z\le N\) must both be multiples of \(p\). Dropping all tail masks and writing \(x=pu,z=pv\), the number of possible combined labels including \(p\) is at most \(\tau(uv)\le\tau(u)\tau(v)\). Thus the actual signed contribution is bounded by
\[
 \sum_{p\ge N/\sqrt{\log N}}(\log p)^2
    (N/p)^2\log^2(2N/p)
 \ll N(\log N)^{3/2}(\log\log N)^2
 \ll N\log^2 N.
\]
Here use the elementary sum-of-divisors bound and Chebyshev for \(\sum_{p\ge Y}(\log p)^2/p^2\ll(\log N)/Y\) over \(p\le N\). Also, in the strictly short sector, for a shared \(p>H\) the inner \(d=\ell/p\) sum is untruncated and \(\sum_{d\mid \operatorname{rad}(xz)/p}\mu(d)\) vanishes unless \(\operatorname{rad}(xz)=p\). If \(H\) is a fixed fraction of \(N\), this leaves \(x=z=p\) for large \(N\), at cost \(O(N\log N)\).

The small shared-prime square branch, the exclusive cross-log branch, and the two edge branches still require cancellation against the moving finite tail. The local generating identity does not settle those sums.

