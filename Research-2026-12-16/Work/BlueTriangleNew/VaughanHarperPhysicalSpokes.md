# A lower bound inside the actual tapered shell for the positive gcd vector

Paper theorem under ordinary RH. Unlike VaughanHarperRadialWitness
this uses the ACTUAL physical radial taper and center; the tested
coefficients are near X, not below X/L². It concerns the cost of
the positive common-divisor vector for isolating gcd one, NOT the
signed coprime integral and NOT the positive energy of the unsieved
sum with all gcds retained.

Let L=log X. Take any T with X^.99<=T<=X^.995 and H=X/T. Use
the exact b_q, kernels and cutoff of BlueMirrorAssembly. Put
   I=[T^.57,T^.60],   P_d(α)=sum_{q in I, d|q} Zq(α).
For any fixed nonzero smooth nonnegative Φ supported in (1,2)
we have
   sum_{T^.04<=d<=T^.05} int Φ(m/T)|P_d(m/X)|² dm/T
                          >> X L².                                (1)
All q in I are large, all coprime pairs already have lcm>X,
and these physical shells lie in the genuine middle region.
The claim holds for each of order L disjoint doubled shells.
In particular, a Cauchy estimate which first replaces the
signed gcd-one expression by its full common-divisor energy
cannot get O(X L²) across shells: the latter cost is at least
of order X L³. This does not apply to the signed large-d
cancellation of BlueHarperShortCharge, which never makes
this positive substitution for such d.

## 1. Prime spokes and extremely small neighboring values

Up to uniformly negligible theta tails,
   P_d(α)=sum_n a(n) A_d(n) e(-n α),
   A_d(n)=sum_{q in I,d|q} b_q c_q(n),
   a(n)=chi(n) exp(-n/X).
Use squarefree d in the stated range and primes p with
                     X/3<=d p<=X/2.
Then p>T^.60, so (4) in VaughanHarperRadialWitness applies
verbatim; in particular
   μ(d) A_d(d p) = φ(d) sum_{q in I,d|q} μ(q)b_q
                 >> L φ(d)/d.                                    (2)
Indeed the coprime squarefree m=q/d have harmonic mass
>>L φ(d)/d on this interval, and μ(q)b_q=(1+O(X^(-κ)))/φ(q)
there. The shift estimate for the coefficient and the
squarefree count were given in that note. The taper a(d p)
is bounded below by a positive constant.

For every nonzero integer h with n=d p+h in [1,2X] one has
                   |A_d(n)| << X^o(1) |h|/d.                     (3)
To check this, separate c_q(n)=c_d(n)c_(q/d)(n) using
squarefreeness. Then |c_d(n)|<=(d,h)<=|h|. Moreover
  sum_{r<=2X} |c_r(n)|/φ(r)
     <= sum_{s|n} s sum_{r<=2X,s|r} 1/φ(r)
     << L sum_{s|n} s/φ(s) << X^o(1).
Here use the divisor formula, φ(s j)>=φ(s)φ(j), and the
ordinary bound for sum 1/φ(j). This proves (3) by
|b_(d r)|<<1/(φ(d) φ(r)) on the coprime support. No
hypothesis about correlations of distinct primes was used.

## 2. A physical test that survives the taper

Set R_d(m)=μ(d) sum_p e(-d p m/X) with the same p range.
The number N_d of terms is comparable to X/(d L) by the
prime number theorem, uniformly on this fixed power interval.
Use the inner product int Φ(m/T) F(m) conj(G(m)) dm/T.
For each spoke d p the diagonal in
           <P_d(./X),R_d>
is positive and >>L φ(d)/d by (2). By (3) the sum of the
absolute off-diagonal errors for that spoke is bounded by
  X^o(1)/d sum_{h!=0} |h| (1+|h|/H)^(-4)
                     << X^o(1) H²/d = o(1),
since H<=X^.01 and d>=X^.0396. The theta tail contributes
O(X^(-7)) per spoke by the uniform bound in BlueMirrorAssembly.
As φ(d)/d>=X^(-o(1)), the off-diagonal is negligible even
relative to the lower bound. Hence
        |<P_d(./X),R_d>| >> N_d L φ(d)/d.
Meanwhile <R_d,R_d><<N_d since all spacings are multiples
of d and sum_{h>=1}(1+d h/H)^(-4)<<1. Cauchy proves
   <P_d(./X),P_d(./X)> >> (X L/d) (φ(d)/d)².
The harmonic mass of squarefree d in this interval is
comparable to L, and a fixed positive fraction of it has
φ(d)/d bounded below: use sum_{d<=T^.05}1/φ(d)<<L and
Markov. This gives (1).

## 3. What the lower bound forbids

The sum in (1) is part of the positive cost after expanding
1_{(q,q')=1}=sum_{d|q,d|q'} μ(d) and bounding the common
components with absolute values. Both μ(d) in that expansion
and the nonconjugate carrier e(Xα) have then been lost. The
lower bound is not a claim of a large signed integral, nor
may it be subtracted from the unrestricted square: that square
uses P_1 alone, and (3) gives no small-neighbor bound for d=1.
It also does not preclude a positive estimate after the long
divisor part has first been removed by an independent SIGNED
argument. It locates one real source of the extra logarithm
on a vector of sharp physical denominators, without altering
the arithmetic weights at all.
