# A signed, summed product region of the actual cofactor matrix

Use VaughanTrueFrame, L=log K, U=exp(s), H=K/M, 20a<delta and
U<=K^(2a), H,M>=K^delta. The active y and y' boxes have doubled
lengths Y,Z and label prime-power lengths R=K/Y, S=K/Z respectively.
All implicit constants below allow fixed profile enlargements. Put
 P=U^2 R S/K=K U^2/(Y Z).
For each fixed s and center K, in the matrix of VaughanTrueFrame,
  |B(C_{sj},C_{sk})| << K^(1-c) + K P/L^2,                            (1)
for some c>0. Hence the sum of absolute values of the actual SIGNED
entries with
                        Y Z >= K U^2/L^2                               (2)
is O(K L). The signs inside each entry are retained on coincident
aliases. Neither RH nor GRH is needed for (1). For H much above
sqrt K the product region need not contain any entries; this does
not resolve that range. This is a paper result.

## 1. Poisson and visible centers

Open y=dj with coefficient lambda(d), d<=U, and similarly y'=e i.
For r~R the smooth Fourier profile b_r(x) on the first side is b(x)
times the y masks from VaughanTrueFrame evaluated at Kx/r.
All its fixed scaled derivatives in x and r/R are bounded. Thus the
transform is a sum over d,r,k of
 lambda(d) Lambda(r) K/(d r) bhat_r(K k/(d r)-m).
On the positive shell restrict k to K k/(d r) in [M/2,3M].
The zero frequency and all other centers have rapid total decay by
Schwartz bounds after summing the polynomially many parameters and
the convergent tail in k. Negative frequencies are the same after
reversing signs. In particular k>=1, k comparable to dr/H, and
r/k>=H/(3d)>U for large K. The second numerator l satisfies the
corresponding facts. In these boxes R,S >> H/U >> U, so r|e or
r'|d is impossible; small prime bases need not exceed U.

Use doubled blocks d~A,e~B with A,B<=U up to fixed factors.
Define the integer determinant n=k e r'-l d r and P0=AB R S/K.
The absolute kernel after taking out the four arithmetic weights
is at most
 C_T K H/(AB R S) (1+|n|/P0)^(-T)                                     (3)
for any fixed T, by convolution of two rapidly decreasing profiles.
Indeed the center difference is K n/(d e r r'). Formula (3) is
only used absolutely for n nonzero or for higher powers on n=0.

## 2. Nonzero determinant with the two variable divisors retained

Fix n nonzero and d,e,k,l. Put g=gcd(k e,l d); necessarily g|n.
The solutions to
 (k e/g) r' - (l d/g) r = n/g
lie on a single affine line with r step k e/g and r' step l d/g.
The parameter runs in an interval of length at most a constant times
 Q=H g/(AB), with Q>>K^delta/U^2, a fixed power. Enlarging the
interval to this scale if necessary, the total Lambda(r)Lambda(r')
weight is bounded by
 C Q F(k l d e |n|),    F(m)=prod_{p|m}(1+C0/p).                       (4)
To see this, sieve the two forms on the parameter. Except for primes
dividing 2 k l d e n, the two forbidden residues are distinct by
the nonzero determinant. Take level Q^.05 as in the two-form upper
sieve of lane1/PrimeSlopeCluster section 1, or SharpDistinctAliases
section 1. This gives O(Q F(k l d e |n|)/log^2 Q) sifted parameters,
absorbing the O(Q^(.1+o(1))) counting error. Both Lambda weights
are O(L)=O_delta(log Q). Prime powers with a base <=Q^.05 on
either side cost at most O(Q^.05 L^3) before the sieve: there are
O(Q^.05 L) such powers up to a polynomial in K, and each fixes
at most one parameter since the slopes are nonzero. This includes
all small-base exceptions, even if the base divides d or e.

Write X=C A R/H and X'=C B S/H for upper bounds on k,l. For any
positive integer q and any e, since F is submultiplicative and has
bounded mean by the Euler product,
 sum_{k<=X,q|ke} F(k) << X (q,e) F(q)/q.
Also sum_{d<=2A} F(d) (q,d) << A tau(q) F(q) by expanding the gcd
into divisors of q and counting their multiples. By g|n and
g=sum_{q|g} phi(q), these estimates bound the sum over d,e,k,l of
g 1_{g|n} F(k l d e |n|) by
 C A B X X' G(|n|),
 G(m)= F(m) sum_{q|m} tau(q)^2 F(q)^4/q.
The mean of G is bounded: use sum_{m<=Z,q|m}F(m)<<Z F(q)/q
and convergence of sum tau(q)^2 F(q)^5/q^2. Thus (4) summed in
the four parameters costs O(AB R S G(|n|)/H).

For d~A the actual averaged weight obeys
 |lambda(d)| << (1+log(U/A))/L
using blocks with upper endpoint A<=U; likewise for e. Insert (3)
and sum the nonzero determinants by
 sum_{m>=1} G(m)(1+m/P0)^(-T) << P0
for T>2, including P0<1. The resulting block costs at most
 C K P0 (1+log(U/A))(1+log(U/B))/L^2.
Summing A,B geometrically gives O(K P/L^2). Retaining both upper-edge
weights here is necessary; simply using |lambda|<=1 loses L^2.

## 3. Coincident aliases with signs

When n=0, r/gcd(r,k) divides e r'. This pure prime power is larger
than U by section 1. It cannot divide e, and hence r,r' have the
same prime base. This argument excludes different bases whatever
the exponents, not just primes.

If at least one is a higher power, swap to r' the larger power.
For each d,e,r,r' the number of common positive centers is
O(gcd(dr,e r')/H): common fractions are integers divided by this
gcd, and existence absorbs the possible endpoint 1. Thus (3) gives
O(K/lcm(dr,e r')) per pair up to arithmetic weights. Write r'=r w.
At fixed r,r' the sum over d,e<=U of reciprocal lcm's is
 (1/r') sum_{d,e<=U} gcd(d,e w)/(d e) << K^epsilon/r'
by the divisor expansion of gcd and tau(e w)<<K^epsilon after
absorbing logarithms. There are O(L) smaller powers of the same
base. The reciprocal tail of higher powers above c H/U costs
O(sqrt(U/H)), proving a fixed power saving even with all logs.

For r=r'=p prime, set q=gcd(d,e). Then k=d v/q,l=e v/q with
positive integer v comparable to qR/H, necessarily S comparable
to R. Keep the SIGNED integral. After translating m=K v/(q p)+u,
its dependence on p, apart from the prefactor K H/(d e R^2) and
the log^2 p, is
 e(-K v/(q p)) times a smooth function of p/R with bounded fixed
derivatives. Indeed the remaining integral involves phi(Hv/(qp)+u/M),
the two Fourier profiles at -u, and e(-u); (R/p)^2 is smooth.
The center restriction only cuts an interval in p.
The reciprocal prime estimate of lane1/LowProductAnnulus section 2
therefore saves a power uniformly: R is at least a fixed power of
K and K v/(q R) is comparable to M. Sum O(qR/H) values of v and
then sum q/(de) over d,e<=U, losing at most O(L^3). This proves
the K^(1-c) term of (1) for the entire coincident contribution.

## 4. Summed region

For any fixed product YZ there are O(L) pairs of doubled scales.
Over (2) the corresponding P are dyadic with largest value O(L^2).
Their geometric sum is O(L^2). Summing (1) gives O(K L) as claimed.
In particular the overhead of the transition strip is paid for the
actual all-ones projection, not merely for one normalized input.
The unresolved region has YZ<K U^2/L^2. No Lean verification of the
analytic estimates is claimed.
