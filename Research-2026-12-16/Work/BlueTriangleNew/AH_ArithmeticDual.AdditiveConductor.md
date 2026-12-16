# Arithmetic dual X, addendum — the additive conductor of the mixed sample

Use AH_ArithmeticDual.CRT equations (1)–(6). At each signed mixed sample (y,w) write

    C=(M,|yw|),   D=M/C,    t=yw/C,     (t,D)=1.

For yw=0 take D=1 and the trivial additive phase. Since (N,M)=1, the reduced denominator of Nyw/M is D. For **every** admissible tuple JRSK=M, JR|y, JS|w and W=JNmn one has W/K=N yw/M. Thus K/(K,W)=D. In the complete Möbius collapse the only possible surviving d is precisely this D, independent of the factorization. Its companion e=K/D must still be squarefree and coprime to D.

There is a shorter route for the high cutoff. The function u↦e(−ut/D) on U(M) factors through U(D), and reduction of units to a divisor is surjective by CRT. Averaging any character over the kernel gives zero unless it factors through U(D), equivalently its primitive conductor q divides D. Apply primitive orthogonality and the lifted additive sum of CRT §2 directly at D. For Q≥1 one gets

    K_high(y,w) =
      1 − [e(Nt/D)/φ(D)] Σ_{q|D, q≤Q} Σ_{d|q, (d,D/d)=1}
                μ(q/d) φ(d) μ(D/d) e(−Nt·inverse(D/d mod d)/d).       (A)

This formula is finite, includes the principal term and all prime-power cases, and d=1 has phase one. To check, expand the character sum for conductor q by residues u≡N mod d. Expand the unit constraint with c|D, (c,d)=1. The complete progression has nonzero additive sum only when D/(dc) divides t. Since (D,t)=1, necessarily c=D/d. Its unique residue is u≡N (mod d), u≡0 (mod c). This gives (A).

Consequences for the mixed kernel before multiplying by F(y,w):

* D≤Q implies K_high=0 exactly.
* In fact only q with D/q squarefree and (q,D/q)=1 can contribute. For the principal and low part to have any support, the product of p^a over exact prime powers p^a||D with a≥2 must be ≤Q. If that product exceeds Q, K_high=1 exactly, not merely approximately.
* For every D>Q one has |K_high−1| ≤ d₂(D)² Q/φ(D), by (A). This is small at a point when D is power-separated from Q; it is not a uniform gain on the full signed sum.
* With N averaged over U(D) at fixed t,D the exact mean squared distance to one is
    φ(D)^−2 Σ_{q|D,q≤Q,(q,D/q)=1} μ(D/q)² q · count_primitive(q).
  This follows by finite Parseval and the primitive Gauss magnitude √q, including q=1. No such independent averaging of the actual N is asserted.

After inserting the exact kernel in (1), the outer arithmetic labels and F(y,w) still depend on N. No step here allows replacing them by uniform residue weights. These are exact support and norm statements, not a disproof of AH.

