# Exact finite cofactor structure at the hard triangle boundary

Status: paper-level combinatorial identities for the composite transfer principal channel. No smoothing or numerical premise is used. The remaining interval masses and strip interactions are not estimated; this is not a proof of the frozen triangle or a Lean result.

Let \(N\) be an integer and write a long-prime channel as \(mp\), \(m\ge2\). The formulas also hold for a signed real base-variable measure in place of prime weights, including prime measure minus Lebesgue measure. Coefficients at the base variable are replicated across the admitted cofactors. We assume any measures are finite and ranges are truncated away from zero, as in the composite channel.

## 1. Exact quotient-bucket restriction

Partition the base variable into \(J_k=(N/(k+1),N/k]\), \(k\ge2\); write \(p\in J_k\), \(q\in J_l\). Admissible \(m,n\) range over \(2\le m\le k\), \(2\le n\le l\). At such a fixed cofactor pair the endpoint indicator \(1_{mp+nq\le N}\) is:

* identically one on the entire rectangle if \(m/k+n/l\le1\);
* identically zero if \(m/(k+1)+n/(l+1)\ge1\), using the open lower bucket bounds;
* otherwise it varies only in the exact strip of index pairs satisfying both strict reverse inequalities.

On that strip
\[
 0<lm+kn-kl<k+l,\qquad \min(k,l)+1\le m+n\le\max(k,l).
\]
The first follows by subtracting \(m/(k+1)+n/(l+1)\) from \(m/k+n/l\) and using \(m\le k,n\le l\). The second follows by comparing each of the two ratio sums to \((m+n)/\min(k,l)\) and \((m+n)/(\max(k,l)+1)\), respectively. In particular for \(k=l\) the strip is empty; all within-bucket interactions factor exactly as endpoint-independent mass products. If \(l=k+1\), only the line \(m+n=k+1\) is possible (the case \(k=l+1\) is symmetric).

There are \(O(k+l)\) integer pairs in the strip. Assume \(l\ge k\). For each of the at most \(k-1\) choices of \(m\), one must have
\[
 l(1-m/k)<n<(l+1)(1-m/(k+1)).
\]
The interval length is \(1+m(l-k)/(k(k+1))\le1+(l-k)/(k+1)\). Its integer count is at most one plus that length; summation gives at most \(2k+(l-k)=k+l\). This is a deterministic restriction on the index operator, not a bound on the variation of a signed measure inside its active rectangles.

## 2. Bucket mass form is retained, not assumed zero

With \(\nu\) the signed base measure write \(b_k=\nu(J_k)\). The constant-one rectangles from section 1 contribute exactly \(\sum_{k,l} b_k b_l K(k,l)\), with
\[
 K(k,l)=\frac{kl}2-\frac{3(k+l)}2+\frac{\gcd(k,l)}2+
               \left\lceil\frac lk\right\rceil+
               \left\lceil\frac kl\right\rceil+1 .
\]
To prove it, first count \(1\le m\le k-1,\ 1\le n\le l-1\). Reflection \((m,n)\mapsto(k-m,l-n)\) interchanges the two strict sides of the line \(lm+kn=kl\), and the line contains exactly \(\gcd(k,l)-1\) such points. Then remove the \(m=1\) row and \(n=1\) column (lengths \(l-\lceil l/k\rceil\) and \(k-\lceil k/l\rceil\)) and restore their included intersection. The other admissible borders \(m=k\) or \(n=l\) cannot lie under the line.

The kernel is exact finite rank plus a gcd energy and two bounded ceiling-carry terms. More explicitly, putting \(B_j=\sum_k k^j b_k\) and \(c(k,l)=\lceil l/k\rceil-l/k\), for a real common signed measure the mass branch is
\[
 \frac12 B_1^2-3B_1B_0+B_0^2+2B_1B_{-1}
 +\frac12\sum_{d\ge1}\varphi(d)\left(\sum_{d\mid k}b_k\right)^2
 +\sum_{k,l}b_k b_l[c(k,l)+c(l,k)].
\]
This follows from \(\gcd(k,l)=\sum_{d\mid k,d\mid l}\varphi(d)\) and isolates a positive divisor-residue energy alongside the other signed terms. Neither that energy nor the masses themselves are thrown away by the argument. If desired one can subtract each bucket's mean by decomposing \(\nu|_{J_k}=b_k\rho_k+\nu_k^0\), where \(\rho_k\) is a probability measure on \(J_k\); all terms containing a \(\nu_k^0\) are then confined to the variable strip, but the mass terms on the strip are retained too. When restricting to \(m\ne n\), subtract the exact \(m=n\) subset from \(K\) or from the strip as appropriate; the same strip restriction holds.

## 3. Reflections and hard endpoint migration

For fixed positive integers \(p,q\), let \(r_p=N-p\lfloor N/p\rfloor\) and likewise \(r_q\). On full cofactor fibers \(2\le m\le M_p=\lfloor N/p\rfloor\), \(2\le n\le M_q\), the reflection
\[
 (m,n)\mapsto(M_p+2-m,M_q+2-n)
\]
maps \(mp+nq=s\) to \(C-s\), where \(C=2N+2(p+q)-r_p-r_q>2N\). Thus the exact count of active points is one-half the total rectangle minus one-half the points in the open middle strip \(N<s<C-N\). The same identity holds after integrating arbitrary signed base measures that are constant across each cofactor fiber. The line \(m=n\) is transported to \(m-n=M_p-M_q\), so complementing the union of these two lines yields a reflection-invariant off-diagonal set; retain whichever exceptional lines the application includes.

For separate endpoints \(A,B\), the affine reflection is \(R_{A,B}(m,n)=(\lfloor A/p\rfloor+2-m,\lfloor B/q\rfloor+2-n)\). Its composition with a second such reflection is translation by the two quotient differences. Simultaneously shifting both endpoints by \(h\) shifts the physical sum by \(2h+r_p+r_q-r'_p-r'_q\), so this does **not** preserve the triangle at cutoff \(N+h\). Instead shifting only the first endpoint by \(p\) translates \(m\mapsto m+1\) and the physical sum by exactly \(p\). All old active points pair exactly with those at cutoff \(N+p\) having \(m\ge3\); only the new \(m=2\) row remains. The second endpoint similarly leaves only the \(n=2\) column.

Put \(A_{p,q}(N)=\#\{m,n\ge2:mp+nq\le N\}\). With backward endpoint difference operators \(\Delta^-_d f(N)=f(N)-f(N-d)\), this yields
\[
 \Delta^-_p\Delta^-_q A_{p,q}(N)=1_{N\ge2p+2q}.
\]
If \(p,q\) are coprime and \(N\ge2p+2q\), summing the surviving first-row counts over \(q\) consecutive \(p\)-steps gives
\[
 A_{p,q}(N+pq)-A_{p,q}(N)=N+\frac{pq-3p-3q+1}{2}.
\]
Indeed the successive row counts are \(\lfloor(N-p+jp)/q\rfloor-1\) for \(0\le j<q\), and their residues modulo \(q\) permute exactly. Subtracting \(N^2/(2pq)+(1-3p-3q)N/(2pq)\) leaves a \(pq\)-periodic remainder on this active range. In the true long-prime sector \(pq>N\), so periodicity is not a short-period estimate, and the \(p,q\)-shifts are not common to the full summed channel.

## What is not yet controlled

The hard cofactor principal has separated into an explicit signed bucket-mass form and the \(O(k+l)\) active rectangles per cross-bucket pair. The same-bucket variable interaction vanishes exactly, and the neighboring-bucket one is confined to a single index line. The positive gcd energy, bounded but signed ceiling carries, and far cross-bucket strip integrals still require genuinely independent information about the actual prime masses and interval correlations. The identities neither discard these terms nor close the full frozen centered triangle.

