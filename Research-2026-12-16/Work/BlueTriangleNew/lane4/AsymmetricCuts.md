# Asymmetric true-prime cuts inside the two-rough remainder

Paper corollary of CubedWheel.md, with the same smooth F,V and ordinary RH.
This note estimates the signed T-IS bias, not T alone.

Use 0<eps<1/32, N^eps<=H<=N^(1/32), y=(log N)^3,
and restrict m,n>=2 by (m,n)=1 and P^-(mn)>y. Define E(A,B) to be
the sum of w(h)(T_mn-I_mn S_mn) on this restricted set as before,
except that p>A, q>B occur separately and the integral is cut by
x>mA and N+h-x>nB. Here B names the second cut; the h cutoff is
still floor(N^(1/4)). For every fixed J>0, uniformly over
  N^.30 <= A,B <= N^.35,
one has
  E(A,B)=Delta(1,1)+O_J(N/(log N)^J).                                  (1)
The reference Delta(1,1) uses P=N^.30, and includes its model.

## Why the comparison survives two different cuts

Repeat the proof of CubedWheel.md at the two cuts, taking Q1=A,Q2=B.
In its Section 2 the two actual coefficient series and harmonic
series are compared on their own sides. Neither common prime ranges
nor equal coefficients are used: at matching frequency k the product
is the first folded coefficient times the second, with c_k(t).
The constants C_i and C0_i must be computed with the corresponding
cut, so the zero modes are compared to each other on that same side,
not to constants at the other cut. All estimates are unchanged:
 A B R / Xs <= N^(.70+.11-.84)=N^(-.03),
 Mmin >= N^(.84-.11-.35-o(1)) > N^.20,
 max(A^(-1/2),B^(-1/2)) <= N^(-.15).
Hence the smooth CRT approximation, actual higher-power tails and
ordinary RH constant comparisons satisfy the same budgets.
The s>S0 majorant and crossing majorant in Section 4 never depended
on equality of cuts.

In Section 3 of that note, when the second cofactor is 1, F(v/N)
forces v>B independently of the value of B. The first side uses its
own A in the truncation, so T=R A<=N^.46. The log coefficient must
still be retained. In Akbary-Hambrook the exponents are now at most
  1/32+.5+.46=.99125,   1/32+2/3+.23<1,  1/32+5/6<1.
The induced-character replacement costs O(N^.69 log^4 N). Reverse
the cuts when the first cofactor is 1. This gives arbitrary log
savings for both mixed singleton terms.

To see (1) directly, start from the (d,e)=(1,1) test of
CubedWheel.md (2) with positive cofactors and coprimality imposed.
Subtract both mixed singleton discrepancies and add back the double
singleton. Its two primes and both integration variables exceed
N^.35 on the F support, so this double singleton is literally
independent of A,B. The other divisor tests and crossing argument
in CubedWheel.md remove the complement of the wheel with arbitrary
log savings. This proves (1); it is stronger than comparing directly
via [X,X], which would incur the double-singleton model cost.

## Consequences and limitations

For N^.30<=A0<A1<=N^.35 and N^.30<=B<=N^.35,
  E(A0,B)-E(A1,B) <<_J N/(log N)^J.
The left side is exactly the signed discrepancy with A0<p<=A1 and
q>B, with the corresponding half-open integral strip. This includes
a true off-diagonal strip if B>=A1. It is not limited to pq<=N:
for example the full q>N^.35 tail includes q much larger than N^.70,
but cancellation within that tail is required and the assertion
does not isolate that last piece. Reversing A and B gives the
other strip, and taking both differences gives the rectangle.
All these statements concern already-coprime, already-wheel-rough
cofactors. They do not impose any further test on which particular
cofactors are prime or composite.

At the original scale, [X,X]=E(N^.35,N^.35)+O(N log N) in this
window. This comparison changes the representation of the unresolved
part; it does not estimate the new tail, whose upper prime labels
and rough cofactors may still encode the entire original obstruction.

