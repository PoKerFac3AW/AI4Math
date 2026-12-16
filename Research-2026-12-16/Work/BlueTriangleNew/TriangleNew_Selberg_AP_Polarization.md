# A common obstruction to AP prefix and all-length Selberg controls

Paper-level result. This is not a counterexample for exact von Mangoldt weights and is not a proof of the Goldbach triangle estimate.

Let w be log p on true primes and zero elsewhere, and assume uniform GRH-size AP prefix error |theta(x;q,c)-x/phi(q)| <= A sqrt(x) log^2(xq) for reduced c and the moduli used. As an upper sieve input use the Brun–Titchmarsh consequence theta(t+h)-theta(t) << h when t is comparable to a large X and X^0.1 <= h <= X. (Indeed prime count << h/log h.) All window integrals can be taken over real t, 1 <= h <= Y.

There exists one real weight w*=w+d, positive on exactly the true primes, |w*(p)-log p|=O(log^-3 p), with all the AP prefix bounds preserved, exact post-stage preservation of each residue modulo the stage wheel and all its divisors, and
integral_[Y,2Y] |sum_{t<p<=t+h} d(p)|^2 dt << Y h log^2 Y
uniformly for every 1 <= h <= Y. Consequently w* inherits any centered one-point Selberg bound of this form satisfied by w. Yet for infinitely many N,
|sum_{a+b<=N}(w*(a)-1)(w*(b)-1)| >> N log^3 N.
The same construction works with unchanged true higher prime powers included in the baseline.

## Wheels and reflected shells
Use X_j=2^(2^(j+j0)), Q_j=2^ceil(4 log_2(log X_j)) lcm(1,...,j), m_j=sqrt(X_j) log X_j. Then Q_j|Q_{j+1}, every fixed q eventually divides Q_j, and (log X_j)^4/2 <= phi(Q_j) <= Q_j=X_j^{o(1)}. Set H_min=C phi(Q_j) sqrt(X_j) log^2 X_j. For consecutive scales H=20^i H_min <= X_j/100 use four disjoint windows (arbitrary consistent half-open endpoints):
- L+ at X_j-[3H,4H];
- L- at X_j-[H/2,H];
- R+ at X_j+[1.5H,2H];
- R- at X_j+[5H,6H].

There are J_j comparable to log X_j shells. In each window and each reduced class c modulo Q_j, actual prime log mass lies between constants times H/phi(Q_j), by the assumed prefix bound at the endpoints and large fixed C. Take the signed shell b_H to be a constant times log p within each window and class, choosing signs as marked and the absolute log mass of each window-class exactly m_j/phi(Q_j). Then absolute multiplier is O(m_j/H); every left and right half separately balances class by class. The stage sum b_j of these profiles is disjointly supported even across shells (closest distance in the next shell is 10H, past outer 6H). Therefore |b_j(p)| << log X_j m_j / H_min << log^-4 X_j, which is more than needed, and ||b_j||_1=4 J_j m_j=O(sqrt(X_j) log^2 X_j).

## Signed triangle and the single weight
At N=2X_j, within a shell left-left pairs all fit, but their total weight is zero; right-right pairs do not fit. Among left-right pairs only L+ x R+ fits, contributing m_j^2 in each ordering. Cross-shell pairs vanish: the outer endpoint is farther from X_j than every inner point, so its side alone decides the cutoff, and the inner shell has zero sum. Thus T_N(b_j,b_j)=2 J_j m_j^2 >> X_j log^3 X_j.
For F_N(v)=sum_{a+b<=N}(v(a)-1)(v(b)-1) and v_j=w+sum_{k<j}s_kb_k, use
F_N(v_j+3b_j)-2 F_N(v_j+2b_j)+F_N(v_j+b_j)=2 T_N(b_j,b_j).
Choose a sign-free multiplier s_j in {1,2,3} giving absolute F_N >= T_N(b_j,b_j)/2. With j0 large every stage remains pointwise positive at primes and all later stages begin past N. Lacunarity and the absolute stage masses give uniform O(sqrt(x) log^2 x) AP prefix perturbation for every q and c; class-by-class balancing on q|Q_j means any fixed q has only a finite constant offset between sufficiently late stages.

## All-length Selberg cost
A shell prefix B_H(t)=sum_{p<=t} b_H(p) is supported in the hull of length O(H) and bounded by 4m_j. If h>=H, B_H(t+h)-B_H(t) is supported in that hull and its translate, giving L2 norm O(m_j sqrt(H)). If X_j^0.1 <= h <= H, the upper sieve bounds the weighted short interval by O(h m_j/H); its support is O(H), giving L2 norm O(m_j h/sqrt(H)). The geometric sums over H<=h and H>=h give O(m_j sqrt(h)). If h<X_j^0.1, use at most h+1 integers, giving instead O(m_j h log X_j/sqrt(H)) for all H. Summing and using h log^2 X_j <= H_min gives the same bound O(m_j sqrt(h)). These norms were global in t. For t in [Y,2Y], h<=Y, only stages whose hulls meet [Y,3Y] can contribute; at most one for large Y due to lacunarity, with X_j comparable to Y. Squaring proves the estimate.

## Exact arithmetic test that fails
For the variant retaining true prime powers, define D(n)=sum_{d|n} w*(d)-log n. The exact Lambda identity makes D=0 identically for true weights. For any perturbed prime p and any k>=0, D(2^k p)=s_j b_j(p) (2 and every prime power except p are unchanged). The defect repeats on an entire dilation orbit, despite invisibility to all the one-point checks above. Thus any successful argument using only the displayed relaxed constraints will need a new input; dilation/divisor coherence is a concrete candidate for such an input, but this observation does not prove cancellation for the true triangle.


## Sharpening: the scale-dependent Selberg bound
The same result holds with the stronger error O(Y h log^2(2Y/h)) in place of O(Y h log^2 Y). In the construction use a shell mass m(H)=sqrt(X_j) log(2X_j/H) throughout in place of m_j. The absolute coefficient, AP, and support bounds persist since m(H) <= O(m_j). There are still comparable to log X_j shells with H <= X_j^(3/4); each of these has m(H)^2 >> X_j log^2 X_j, so the exact diagonal triangle sum retains its lower bound. For h>=X_j^0.1 and h<=H, one has log(2X_j/H)<=log(2X_j/h), so the preceding geometric sum of norms gives O(sqrt(X_j h) log(2X_j/h)) for these shells. For H<=h, write log(2X_j/H)=log(2X_j/h)+log(h/H); summing sqrt(H/h) times the extra logarithm over ratio-20 scales costs O(1). Here h can be at most a constant times X_j; on the actual restricted interval [Y,2Y] the shell hull meets [Y,3Y], so X_j >= Y/1.06, h<=Y<=1.06X_j, and the logarithms log(2X_j/h) and log(2Y/h) are comparable. For h<X_j^0.1, the factor log(2X_j/h) is comparable to log X_j, so the previous small-h estimate suffices. Thus any baseline bound of the sharper scale-dependent form also passes to the modified weight by Minkowski.


## Sharpening: identical Dirichlet logarithmic-derivative singularities in Re(s)>0
There is a version with H_max=sqrt(X_j) exp(sqrt(log X_j)) instead. Then log(H_max/H_min) is comparable to sqrt(log X_j) because log Q_j=O(log log X_j + j log(j+1)), so there are comparable to sqrt(log X_j) shells. This still produces |F_{2X_j}| >> X_j log^(5/2) X_j, while preserving the sharper Selberg bound and the pointwise and AP properties.

For any fixed Dirichlet character chi, every sufficiently late Q_j is divisible by its modulus, hence sum_n chi(n)b_H(n)=0 on each shell. On closed bounded subsets of Re(s)>0, use n^(-s)-X_j^(-s) to bound the shell contribution by O((1+|s|) m(H) H X_j^(-Re(s)-1)), with uniform constants on each compact set. Sum geometrically in H: the stage is O((1+|s|) log(X_j) exp(sqrt(log X_j)) X_j^(-Re(s))) and hence the series grouped by stage converges locally uniformly in Re(s)>0. The finitely many initial stages pose no problem. For Re(s)>1 this agrees with the absolutely convergent Dirichlet perturbation. With higher prime powers unchanged, therefore, every fixed twisted Dirichlet series of w* has the same meromorphic singularities and principal parts there as the corresponding exact von Mangoldt series, whenever that baseline extends meromorphically. Knowing all those singularities and principal parts still does not force the triangle bound. The exact Euler coefficients and full functional identities are not inherited.

