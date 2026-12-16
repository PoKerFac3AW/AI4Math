# The short-window matrix is now proved (BlueRealLocal.lean)

The older BlueMaximalBridge.md describes two alternatives. Its final, short-window
alternative is now fully discharged by BlueMainBlock.physical. The stronger
all-window matrix called Physical there is not needed and is not asserted.
All the following steps are Lean-checked; use ordinary RH for the zeta function,
not GRH. No PCC, GUE or assumptions on character sums enter this stage.

Notation: X=2^j, h=2^m<X, T=2^t. Use the true positive shells
S_t={i:T<Im rho_i<=2T}, with multiplicity. Write G(y)=|sum_(i in S_t)
exp(i gamma_i y)|^2 and W=integral_[log X-2,log X+2] G.
The elementary signed short-window target B(h,j) is defined in
BlueCellAccounting. The only auxiliary choice is a true zeta zero enumeration Z.

1. In the original smoothed explicit formula take delta=1/(16X).
   BlueGmTruncation.transfer, from BlueGmZeta, BlueGmRemainder and the
   integrated exact cell accounting, proves B(h,j)<=56X+4Q whenever the
   L^2 energy on [X,2X] of the finite zero packets is eventually <=Q
   along a finite exhaustion. The per-zero packet is precisely

       (x^rho - (x-h)^rho) M_delta(rho) / rho .

   The passage to the limit uses the original convergent explicit formula;
   no uniform convergence of the unweighted sharp zero series is presumed.

2. BluePacketShell.bound shows that on every finite set S with |gamma|>=T
   its packet energy is at most an absolute constant times

       min(h^2 W, (X/T)^2 (W+(#S/T)^2)) .

   BlueLogLift transforms the energies by y=log x, BlueShortTranslate and
   BlueLiftBounds take the derivative or amplitude branch without extending
   any logarithm through 0. BlueSmoothedShell controls the Mellin multiplier
   by compact shifts in log coordinates. BlueTruePrimitive uses a Schwartz
   kernel whose transform kills the whole high-frequency set, hence the
   T^(-2) local primitive gain without dropping phases. Separately,
   BluePacketShell.forward applies to any S, even |gamma|<=1.

3. BlueShellTail.cards absorbs (#S_t/T)^2 <= C*T. For n=j-t and
   w(m,n)=(3/4)^|m-n|, min(h^2,(2^n)^2)<=h*2^n*w(m,n)^2.
   BlueMainPrice.single and BlueMainBlock.main thus give for t<=j
   the total energy bound P=h(sum_n w(m,n)A_jn)^2, where
       A_jn^2 = D X (W_(j,j-n)/2^(j-n) + 1 + 1_(n=0)(j+1)^2).
   The weighted Cauchy argument uses weights w(m,n)A_jn themselves;
   no factor counting the number of shells is lost.

4. BlueShellTail.true_tail handles all finite subsequent t>j at once:
   their energy is <=U X(j+1)^2. This is absorbed by n=0, using
   h*(3/4)^(2m)>=1. The finite low set |gamma|<=1 costs at most
   4e^2 (#low)^2 h^2, absorbed at n=m since h<=X. See BlueMainCost.
   BlueShellEnumeration.decomposition is exact on |gamma|<=2^M,
   including conjugation and all multiplicities. BlueMainCombine uses
   |a+b+c+conj(b+c)|^2 <= 4|a|^2 + 12|b|^2 + 12|c|^2.
   Finally BlueRealLocal enlarges D by a single positive factor independent
   of j,m and the exhaustion length; the 56X endpoint fee is also absorbed.
   This proves Local for every j and every m<j, hence LocalAfter for any k.

Consequence: BlueSmallOnly.maximal_short now applies without a separate
analytic hypothesis beyond ordinary RH and the zero enumeration. The
remaining pointwise sufficient condition is BlueLorentz.Central, not the
physical-window transfer. An average over j is not a bound for every j.

