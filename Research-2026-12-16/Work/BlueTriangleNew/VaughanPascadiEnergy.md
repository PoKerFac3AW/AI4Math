# Physical energy beyond 17/33 for unbalanced cutoffs

This note is a paper argument, using a 2026 preprint. Use the setup
and notation of VaughanWholeFirst, replacing its upper bounds on A,B by

  Y=U1 V <= M^(207/389-eta), U1^2 V<= K^(1-epsilon0)

with eta,epsilon0 fixed positive. Then the same conclusion E(I)<<K log K
holds. Likewise in VaughanPhysicalBeyond replacing V here by R1, retaining
its lower-cutoff and support conditions, one gets E(T_I)<<K J0.
There are no additional zeta hypotheses. This is an alternative to the
factored 3/5 region, not an enlargement of that maximum exponent.

For Y<=sqrt K the rational separation proof applies. Otherwise M>K^.93.
The conditions U1<=sqrt K, V<=K^(1-epsilon) for some fixed epsilon>0
are automatic. Repeat the physical diagonal, D=0 and weight-freezing
estimates of VaughanWholeFirst or VaughanPhysicalBeyond unchanged.
In the nonzero product term of VaughanPhysicalBeyond section 3, write
i~A,j~B, N=ceil(2 max(A,B)) << Y/g and u=|l D|<=X << K^(2s) AB/M.
Here A,B denote reduced index lengths, not cutoff lengths, and s is
arbitrarily small. If X<1 there is nothing to prove. The three separated
coefficient norms are at most K^epsilon sqrt(A), K^epsilon sqrt(B),
K^epsilon sqrt(X), apart from summable smooth factors. Conjugation
handles the negative sign. The multiplier is 1: it is critical here
that we are majorizing the positive physical energy, not directly
applying the theorem to the signed reflection about K.

Invoke A. Pascadi, Sums of Kloosterman fractions and applications,
https://arxiv.org/pdf/2611.34917, Corollary 4.10, p.45, theta=7/64.
Extend both sequences by zero to N, applying the estimate directly to
the inverse i modulo j. Restoring the prefactor K/(gAB) leaves at most
K^(1+O(epsilon))/g times the sum of

  (AB)^(-1/2) N^(1-a) X^(1-b),

over the pairs
  (a,b)=(1/12,1/3), (25/286,79/286), (3/28,79/700), (1,-1/2).

All 1/2-b are positive. Thus each term is bounded by
  O(K^(3s) (Y/g)^(2-a-2b) M^(b-1)).
The four thresholds (1-b)/(2-a-2b) are respectively
  8/15, 207/389, 207/389, 3/4.
Hence all terms save a fixed power for sufficiently small s and epsilon.
Summing as in VaughanPhysicalBeyond preserves this saving.

Example: M=K^.97, U0=M^.02, U1=M^.04, V=M^.49. Then Y=K^.5141,
the earlier unfactored M^(17/33) is insufficient and the DI
condition Y V<M fails as well. This new bound includes that case.
It does not estimate the unrestricted long Type II tail, and the
preprint estimate has not been formalized here.
