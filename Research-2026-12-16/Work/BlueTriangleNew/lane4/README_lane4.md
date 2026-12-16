# Lane 4: cumulative paper proofs, signed prime-pair stage

All .md results in this archive are paper arguments, not Lean or an
official verification. None claims the full centered triangle bound.
The .py files only check arithmetic, exponents, or finite identities;
the verification*.txt files are their outputs. Run with Python 3.

- Shifted28.md / check_moments.py / verification.txt: shifted 28th moment,
  N^eps <= H <= N^(1/32).
- FullBand6.md / check_full_band.py / verification6.txt: alternative sixth
  moment, N^eps <= H <= N^(1/6)/(log N)^18. The transition back to the
  original band uses the earlier DirectTail RH reduction.
- LongPairLocal.md / check_local.py / verification_local.txt: full signed
  arithmetic local model for N^eps <= H <= N^(1/6), 1<=P<=N^(11/12)/H;
  equation (10) identifies a true discrepancy, not a proved approximation.
- SignedGcd.md / check_signed_gcd.py / verification_signed_gcd.txt:
  unconditional actual pair and model bounds separately O(N^(1-delta/2))
  for gcd(m,n)>=Z, Z>=H N^(-delta), P>=1, N^eps<=H<=N^(1/6).
  Fix 0<eps<1/6, integer j>8/eps and delta=eps/(100*2^j).
  The saving is very small. The small-gcd range gcd(m,n)<H N^(-delta),
  including coprime pairs, REMAINS OPEN in this archive.
