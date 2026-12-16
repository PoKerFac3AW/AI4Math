# A maximal nonprincipal-character triangle average under Dirichlet GRH

Paper proof, not Lean. The unknown untwisted centered triangle is **not** bounded by this note. No hypothesis on pair correlation. We use Ikeda–Suriajaya, [arXiv:2405.04315v4](https://arxiv.org/pdf/2405.04315), Theorem 1.3 for comparison only, Lemmas 2.3 and 2.4 (pp. 6–7) for input. The former theorem gives an absolute O(N log³ N) pointwise error for multiples of q. We save one logarithm after averaging q on a long dyadic interval, even allowing different cutoffs for each character.

Let \(N\ge4\) be integral, \(L=\log(2N)\), \(1\le Q\le N/2\), and \(q\sim Q\) mean \(Q<q\le 2Q\). Put
\[
A_\chi(n)=\sum_{a,b\ge1,\ a+b\le n}\Lambda(a)\chi(a)\Lambda(b)\overline{\chi(b)},
\quad G_q(n)=\sum_{a,b\ge1,\ a+b\le n,\ q\mid a+b}\Lambda(a)\Lambda(b),\quad G=G_1.
\]
Under Dirichlet GRH,
\[
\frac1Q\sum_{q\sim Q}\frac1{\phi(q)}
\sum_{\chi\bmod q,\ \chi\ne\chi_0}\max_{1\le n\le N}|A_\chi(n)|
\ll NL\left(L+\frac{\sqrt{NL}}Q\right). \tag{1}
\]
The same bound holds for \(Q^{-1}\sum_{q\sim Q}\max_{1\le n\le N}|G_q(n)-G(n)/\phi(q)|\).
In particular both are \(O(NL^2)\) for \(Q\ge\sqrt{N/L}\).

## Hard cut, soft auxiliary endpoint

For any real \(M\in[N,2N]\) define \(S_{\chi,M}(t)=\sum_{m\le M}\Lambda(m)\chi(m)e(mt)\), with \(e(t)=\exp(2\pi i t)\). Extract the coefficients of \(S_{\chi,M}S_{\bar\chi,M}\) by the kernel \(\sum_{1\le r\le n}e(-rt)\); all coefficients needed are independent of M. Since \(S_{\bar\chi,M}(t)=\overline{S_{\chi,M}(-t)}\), the arithmetic-geometric mean inequality and the even majorant \(\min(N,1/(2|t|))\) on \([-1/2,1/2]\) give
\[
\max_{n\le N}|A_\chi(n)|\ll\sum_{h=1,2,4,\ldots\le N} E_\chi(h),\quad
E_\chi(h)=\frac1N\int_N^{2N}h\int_{|t|\le1/(2h)}|S_{\chi,M}(t)|^2\,dt\,dM.
\]
Gallagher's inequality (or Parseval with a box of length h) bounds \(E_\chi(h)\) by a constant times
\[
\frac1{Nh}\int_N^{2N}\int_{\mathbb R}
\left|\sum_{x<m\le x+h,\ m\le M}\Lambda(m)\chi(m)\right|^2 dx\,dM. \tag{2}
\]
For nonprincipal \(\chi\) of modulus at most N this is \(\ll NL^2\). Indeed for \(-h<x<0\), the x-integral is \(J_1(h,\chi)\ll h^2L^2\); for \(0\le x\le M-h\) it is at most \(J_2(2N,h,\chi)\ll NhL^2\). The last piece \(M-h<x\le M\), integrated in M first after setting \(u=M-x\), costs at most \(\int_0^h J_2(2N,u,\chi)du\ll Nh^2L^2\) in the double integral. These are exactly Lemma 2.4 (2.17)–(2.18). Averaging M avoids taking a pointwise bound for a sharp endpoint.

## Primitive and induced characters

For primitive characters of conductor \(d\sim D\), \(D\ge1,\ d\le N\),
\[
\sum_{d\sim D,\ d\le N}\frac d{\phi(d)}
\sum_{\chi^*\bmod d}^{*} E_{\chi^*}(h)
\ll NL\min(D^2 L,D^2+h). \tag{3}
\]
The first alternative follows by counting. The second is unconditional: apply the multiplicative large sieve to each interval in (2), with cost \(\ll D^2+h\) times the coefficient square sum. Indeed, writing \(P(t)=\sum c_m e(mt)\), the primitive Gauss identity and orthogonality bound the weighted character square sum by \(\sum_{d\sim D}\sum_{a\bmod d}^*|P(a/d)|^2\). These points have spacing at least \(1/(4D^2)\). Average over disjoint arcs of this length around them and add \(\int|(|P|^2)'|\); after demodulating the interval to [0,h], Parseval and Cauchy bound the latter by \(4\pi h\sum |c_m|^2\). Each m is counted for x-length at most h and \(\sum_{m\le2N}\Lambda(m)^2\ll NL\) by Chebyshev. This proves (3), already giving the target average for primitive twists only without GRH when \(Q\ge\sqrt{N/L}\).

Inducing \(\chi^*\) from d to \(q=dk\le N\) changes \(S\) only at powers of primes dividing q. Uniformly in t and M this changes S by \(O(L^2)\), so \(E_\chi(h)\ll E_{\chi^*}(h)+L^4\). All induced error squares together cost \(O(L^5)\) after the normalized average and h-sum. For each d, \(\sum_{k:dk\sim Q}1/\phi(dk)\ll1/\phi(d)\): use \(\phi(dk)\ge\phi(d)\phi(k)\) and \(\sum_{k\le Y}k/\phi(k)\ll Y\) by expanding \(k/\phi(k)=\sum_{r\mid k}\mu^2(r)/\phi(r)\), since \(\prod_p(1+1/[p(p-1)])\) converges. Each primitive character induces exactly one character at each such modulus. Thus by (3) the contribution per h from conductor group D, excluding the error squares, is
\[
\ll NL\frac DQ\min(L,1+h/D^2).
\]
Sum over dyadic \(1\le D\le 2Q\), using \(\sum D\ll Q\) and \(\sum\min(DL,h/D)\ll\sqrt{hL}\) by splitting at \(\sqrt{h/L}\). The sum over dyadic h now gives (1).

Finally restrict both arguments to units modulo q. Character orthogonality represents the restricted \(G_q\) by \(\phi(q)^{-1}\sum_\chi\chi(-1)A_\chi\). Removing the restriction in \(G_q\) and in \(A_{\chi_0}\) costs \(O(NL^2)\) separately, by the prime-power bound above and Chebyshev. This proves the assertion for \(G_q\).

**Scope.** On pairs of units, \(1_{q\mid a+b}-1/\phi(q)\) has zero row and column sums over complete residue classes. Its symmetric character transfer removes the constant coefficient exactly; summing such differences does not measure the missing principal mode. This is a simultaneous bound on the complementary family, not a pointwise reduction in the principal case. No novelty claim.
