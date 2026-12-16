# Prime-supported null trades against low-order congruence quotients

Write (B_N(h)=sum_{a+ble N}h(a)h(b)) for (a,bge1), and (f(n)=Lambda(n)-1). Assume RH only for the bound on the unperturbed prefix of (f). For every fixed (A>0), integer (2le Dle (log N)^A) and fixed (Qge1), all sufficiently large (N) admit a perturbation (r) supported on genuine primes (nequiv1mod Q), such that
* (sum_{nequiv amod d} r(n)(n/N)^j=0) for all (dmid Q), all residues (a), and (0le jle D);
* (Lambdapm rge0), with relative changes (O((log N)^{-1/4})) on the affected primes;
* (sum_{nle x}(f(n)pm r(n))=O(sqrt{x}log^2(2x))) uniformly in (N,x), with the constants independent of (D);
* for each choice of sign the change in (sum_{nle x}f(n)^2) is uniformly (O(sqrt Nlog^{11/4}N)=o(Nlog N)) and is zero until (xasymp N);
* (B_N(r)asymp Nlog^{7/2}N).

For (Q=1), RH supplies the prime count needed below. For fixed (Q>1), use the unconditional classical Siegel–Walfisz error estimate in the progression (1mod Q); the same proof permits (Qle (log N)^B) for fixed (B) using its uniform version.

## Construction and proof

Put (L=log N), (epsilon=L^{-1/4}), (m=lfloorsqrt N Lfloor), and (delta=c/D^2) for a sufficiently small absolute (c>0). Choose (m) distinct low primes (a_t) in the interval with (a_t/Nin[1/2-delta,1/2-delta/2]). Put the (D+1) high reference nodes (y_0<cdots<y_D) at the rescaled degree-(D) Chebyshev–Lobatto nodes in ([1/2+2delta,3/4]). For each (j), choose (m) distinct primes (b_{j,t}) in (|b_{j,t}/N-y_j|le c_1D^{-4}), using the same progression as the low primes. The intervals are disjoint for small fixed (c_1), and the length of each is (gg N/L^{4A}). RH (for (Q=1)) or Siegel–Walfisz (for AP) gives more than (m) primes in each by subtracting the two endpoint estimates. Prime powers may be removed before conversion from (psi) to prime counts.

For each (t), set (u=a_t/N), (x_j=b_{j,t}/N), and write
[
 ell_{j,t}(u)=prod_{k
e j}rac{u-x_k}{x_j-x_k}.
]
Set (r(a_t)=epsilon L), (r(b_{j,t})=-epsilon Lell_{j,t}(u)), and (r=0) elsewhere. The interpolation identity (P(u)=sum_jell_{j,t}(u)P(x_j)) for every polynomial of degree at most (D) proves the moment assertions even separately within each trade (t). Every prime used is (1mod Q), which gives all the stated congruence restrictions.

**Uniform weight bound.** For the reference nodes (y_j), the evaluation (u) is to the left of all nodes, so the Lagrange coefficients have signs ((-1)^j) in increasing order. The rescaled (T_D) has values ((-1)^{D+j}) there. Hence the sum of absolute reference coefficients is (|T_D(v)|) where (v=-1-O(D^{-2})) is the rescaled (u). This is (O(1)) since (|T_D(v)|=cosh(Doperatorname{arcosh}|v|)). The smallest reference gap, and the gap from (u), are both (gg D^{-2}). Moving each node by (O(D^{-4})) changes each numerator or denominator factor by relative (O(D^{-2})). The ratio of any actual/reference coefficient magnitude is at most (exp(O(D^{-1}))=O(1)) by multiplying at most (2D) such factors. Thus (sum_j|ell_{j,t}(u)|=O(1)). In particular,
[
 |r|_1=O(mepsilon L),quad |r|_infty=O(epsilon L),quad
 |r|_2^2=O(mepsilon^2 L^2).
]
All support is at (nasymp N), where (Lambda(n)=log nasymp L). This proves positivity and the RH-prefix assertion, the latter using (|sum_{nle x}r(n)|le|r|_1); it also proves the second-moment assertion since the error is at most (2sup_{mathrm{supp}(r)}|f||r|_1+|r|_2^2).

All low-low pairs are inside the triangle and every pair containing a high prime is outside: the lower high endpoint exceeds (1/2+delta), while low primes are at least (1/2-delta). Therefore the only remaining terms give exactly
[
 B_N(r)=(mepsilon L)^2,qquad
 B_N(f+r)+B_N(f-r)-2B_N(f)=2(mepsilon L)^2.
]
In particular, the three sequences cannot satisfy a uniform (O(Nlog^3 N)) bound by virtue of just the shared coarse data above. The theorem is not a counterexample for the actual von Mangoldt sequence, and is not a claim that these perturbations obey an explicit formula.

## Major-arc germ

For (dmid Q), multiplication by (e(an/d)), with (e(x)=e^{2pi ix}), is constant on the support. Taylor cancellation through order (D) and the real-variable integral remainder give the exact estimate
[
 left|sum_n r(n)e((a/d+u/N)n)ight|
 le |r|_1(2pi|u|)^{D+1}/(D+1)!.
]
Thus even exponentially close low-order major-arc data can miss the full trade. The blind direction has coherent transferred mass across the reflection boundary, not a difference in class totals or smooth moments.
