# Removing a power neighborhood below the shift scale in the true cofactor gcd

Paper theorem, not Lean. This is an unconditional estimate for the
ACTUAL prime-pair bias in LongPairLocal.md (10), not just its model.
It does not cover the small-gcd residual. All cutoffs on primes are
independent of h. No PNT, GRH, or distribution hypothesis is used.

## 1. Result

Use the notation, F of uniformly bounded variation, V, B, w, T, I, S of
LongPairLocal.md. Let N^eps <= H <= N^(1/6), fixed 0<eps<1/6, N large.
Fix an integer j>8/eps, D=2^j, c=eps/(10D), delta=c/10.
For any real Z>=H N^(-delta), and any two intervals of integer cofactors
m,n>=2 (including the full intervals), one has

  sum_{|h|<=B} w(h) sum_{m,n in their intervals, gcd(m,n)>=Z}
                    T_mn(N+h;P)                     << N^(1-delta/2),   (A)

and the same for I_mn S_mn, hence also for T_mn-I_mn S_mn.
The constants depend on eps,j,F bounds,V. The exponent is intentionally
conservative; it is positive and independent of N. Uniformly P>=1.
In (A) one may even replace log p and log q by arbitrary fixed complex
weights bounded by log p and log q on separate arbitrary prime sets.
This includes prime boxes straddling or lying above sqrt(N).

For P>=P0 in FullBand6.md, restricting (A) to p!=q also works. The
equal-prime terms or those with p|n or q|m have absolute total
O(N H log^2(N)/P) by Section 6 of LongPairLocal.md, still a power saving.
Thus we are not using diagonal terms to manufacture cancellation.
This result removes a region where the naive absolute comparison costs
up to N H/Z times logarithms, which at the lower boundary exceeds N
by a fixed power. It gives no bound on the coprime residual by itself.

## 2. Möbius and the large-product tail

Write r=N+h. The exact filter is
  1_{gcd(m,n)>=Z}=sum_{g>=Z} sum_{d>=1: gd|m,gd|n} mu(d).
Put s=gd, m=sa, n=sb; a,b may equal 1, subject to the original intervals.
The actual term requires s|r, say r=st. The same holds for the model:
by (3) of LongPairLocal.md,
  S_{sa,sb}(r)=0 if s does not divide r,
  S_{sa,sb}(st)=s S_ab(t),
including noncoprime a,b and all prime powers.

For fixed s|r, the sum of absolute actual terms is << (N/s) log^2 N.
Indeed write u=ap, v=bq with u+v=t. Each u has total label weight at
most sum_{p|u} log p <= log u. The absolute model sum is <=(N/s)N^o(1),
since |I| << N/(s^2 ab) and
  sum_{1<=a,b<=2N} |S_ab(t)|/(ab) <= N^o(1),      1<=t<=2N.            (B)
To see this, the divisor formula gives
  sum_{a<=2N} |c_k(a)|/a << log(2N) tau(k).
Apply the series for S and (7) of LongPairLocal.md (plus k=1).
Consequently the entire range s>H N^delta costs at most
  sum_{|h|<=B} |w(h)| sum_{s|r, s>H N^delta} tau(s) (N/s) N^o(1)
  <= N^(1-delta+o(1)).
Here sum |w(h)|<<H, r>0 and divisor bounds are uniform.

We now have d<=N^(2delta), g>=Z. Work in dyadic g intervals G<=g<2G
starting at Z, intersected with gd<=H N^delta. For nonempty intervals
G>=N^(eps-delta), Gd>=H N^(-delta), Gd<=H N^delta.

## 3. Uniform transform bound, including resonances

For ANY subinterval J of this g block and real alpha,beta, put
  E_J(alpha,beta)=sum_{g in J} e(beta g)
                   sum_{t integer, |gdt-N|<=B} w(gdt-N)e(-alpha t).
Then
  |E_J(alpha,beta)| << (H/d+G) N^(-c).                                 (C)
One may extend the t sum to all integers at a total O_A(N^-A)
cost for each A: B/H grows as at least a constant times N^(1/12)
and w has Schwartz decay. By Poisson summation the full inner sum is
  4H/(gd) sum_{k integer} V(4H(k+alpha)/(gd)) e(-N(k+alpha)/(gd)).
In particular even when alpha=0 there is NO k+alpha=0 contribution.
For a k contributing somewhere on the block, k+alpha is positive
and comparable to Gd/H. There are O(1+Gd/H) such k. The amplitude as
a function of real g has sup plus variation O(H/(Gd)). For
  f(x)=beta x - N(k+alpha)/(dx), x in [G,2G],
one has |f^(j)(x)| comparable to lambda=(N/H)G^(-j), fixed sign.
The implicit constants may depend on j. Linear twists have disappeared.

For completeness use the theorem in the abstract of J. Arias de Reyna,
https://arxiv.org/abs/2407.02094, replacing f by -f if needed.
For subinterval length Y>=G N^(-c) (up to harmless endpoint rounding),
the normalized bound is a constant times the maximum of
  Y^(-2/D), lambda^(1/(D-2)), (lambda Y^j)^(-2/D).
Here Y>=N^(eps/2), lambda<=N^(-1), lambda Y^j >> N^(5/6-jc)
and jc<1/12. Each is O(N^(-c)); for shorter intervals count trivially
at cost O(G N^(-c)). Thus the unweighted exponential sum over any
subinterval is O(G N^(-c)) uniformly in beta, including near integer
stationary slopes. Partial summation with the amplitude followed by
the stated count of k proves (C). This is why a slow-frequency PNT
or an independent-phases assumption is unnecessary.

## 4. True prime pairs, varying endpoints

On a block take U=ceil(2N/(Gd)), and write
  A_g(u)=F(gdu/N) sum_{p|u, p>P} l_p 1_{gd(u/p) in first interval},
for 1<=u<=U and |l_p|<=log p. Define B_g(v) similarly for the second
side. The interval includes the original lower restriction m>=2.
No other u or v can occur by support. For each u the sup plus
variation over consecutive integers g is O(log N), by the interval
condition, BV of F and sum_{p|u} log p<=log u.

Let M be the number of integers in this block (ignore empty blocks).
On these consecutive integers use the exact length M Fourier expansion
  A_g(u)=sum_{-M/2<l<=M/2} A_l^*(u)e(lg/M).
Then |A_l^*(u)|<<log N/(1+|l|) by cyclic differencing; the wraparound
jump costs at most twice the sup. The same holds for B. Let
  A_l(alpha)=sum_{u<=U} A_l^*(u)e(alpha u)
and similarly B_i. Fourier orthogonality makes the block contribution
before the mu(d) weight exactly
  sum_{l,i} integral_0^1 A_l(alpha) B_i(alpha)
                         E_J(alpha,(l+i)/M) d alpha.
All objects here use the truncated h sum. By Parseval and Cauchy,
  sum_{l,i} ||A_l||_2 ||B_i||_2 << U log^4 N.
Using (C), the result for this block is therefore
  << (N/d)(1+H/(Gd)) N^(-c) log^4 N
  << (N/d) N^(-c+delta+o(1)).
Sum dyadic blocks and then d harmonically. Together with Section 2
this proves (A) without any assumption on prime correlations.

## 5. The model with the identical gcd restriction

In I_{sa,sb} first replace r=N+h by N while keeping S evaluated at r.
The error per pair is O(|h|/(s^2 ab)): translate the second factor
F(y/N)1_{y>sbP} of uniformly bounded variation in L1. By (B), the
error summed over s|r and d|s then over h is O(H^2 N^o(1)).
Only a,b<=2N need be considered. Write
  J_ab(s)=integral_{x>saP, N-x>sbP} F(x/N)F((N-x)/N) dx.
It has sup plus variation O(N) in s by the nested domains, even
for complex F. Incorporate the two cofactor interval indicators into
J_ab; this preserves the bound. The model now uses
  J_ab(gd)/(gd ab) S_ab(t), t=(N+h)/(gd).
Truncate the Ramanujan series for S_ab at k<=N^2. By the proof of
(B) and (7) of LongPairLocal.md the omitted sum weighted by 1/(ab)
is <=N^(-2+o(1)) uniformly t in [1,2N]; this costs at most
N H N^(-2+o(1)) after summing s|r,d|s and h.

For each k expand c_k(t) into phi(k) additive frequencies. For each
frequency use (C) with beta=0 and partial summation in g against
J_ab(gd)/(gd), of sup plus variation O(N/(Gd)). This gives a block
bound
  << N/(Gd) (H/d+G) N^(-c)
          sum_{k<=N^2} (sum_{a<=2N}|c_k(a)|/a)^2 / phi(k)
  <= (N/d) N^(-c+delta+o(1)),
since the k sum costs N^o(1) by the divisor bound. Summing as before
proves the model counterpart of (A). Subtraction is now justified.

The remaining term in LongPairLocal.md (10) may consequently be
restricted to gcd(m,n)<H N^(-delta). In particular m=n=2 stays in
the problem. This reduction is unconditional; no statement here
controls all smaller gcd or proves the original triangle estimate.

