# Exact separated coprime transfer for the mixed dilation form

Paper theorem, unconditional. This note uses the genuine Lambda*1=log
and the uniform packet identity (1) of ExactWeightDilation.md. In the
notation and scope of EqualDilationContraction.md, keep its REAL weights
a_d on the left: D1=8 R V, supp a in [1,D1], a_1=1. Let b be fixed
smooth compactly supported inside (0,1); the cyclic frequency band is
K^delta<=|m|<=V. Let h be any common weight of polynomial L1 norm on
that band and B(X,Y)=integral h(m) e(-m) S_m(X) S_m(Y) dm as before.
All constants for negligible errors may depend on the fixed exponents,
the polynomial growth exponent and the fixed smooth windows.

Here is an explicit simultaneous choice, for all sufficiently large K:
 delta=.001, V<=K^.0012, R=K^.13, D1=8 R V,
 U=K^.30, R2=K^.55, D2=8 V R2 D1.
Then D1<K^.14, D2<K^.70, R2 D1 V^2<=K^(1-delta).
More generally it suffices that V<=R^.01, U>=D1 K^eta,
R2>=U K^eta with fixed eta>0 and R2 D1 V^2<=K^(1-delta).

There are explicit real right weights c_e such that
  B(K,K)=sum_{2<=d<=D1} sum_{U<e<=D2, gcd(d,e)=1}
                     a_d c_e B(K/d,K/e) + O_A(K^(-A)),                      (1)
  sum_{d>=2} |a_d|^2/d < .99,             sum_{e>=2} |c_e|^2/e <<_eta 1.
Thus not only equality but all ratios e/d<=K^eta are absent in (1).
The right input is on a shorter arithmetic scale, at the same frequency
m in normalized variables. No estimate for (1)'s remaining double sum
by absolute values is asserted.

To state precisely what happens to the original Selberg off-diagonal,
  sum_{d,e>=2,d!=e} a_d a_e B(K/d,K/e)
   = [the double sum on the right of (1)]
     - sum_{d>=2} a_d^2 B(K/d,K/d) + O_A(K^(-A)).                          (2)
This is not a claim that a comparably sized submatrix with the old
weights alone vanishes. The change of the right weights is essential.
It uses no induction and no extension of the frequency range at K/d.
For a different application one may keep R=K^.9 and omit coprimality,
with e.g. V<=K^.009, U=K^.92 and R2=K^.95; in that case use D2=8 V R2.

## Multiples and exact cancellation

Define the slope-truncated coefficients
 l_r=mu(r) [log(R2/r)_+ - log(U/r)_+]/log(R2/U),
 c_e=chi(e/D2) sum_{r|e} l_r,
where log(z)_+=max(log z,0). In particular c_1=1, c_e=0 on
2<=e<=U by Mobius inversion. Put X_e=S_m(K/e).
For each integer 1<=g<=D1,
 sum_{e>=1,g|e} c_e X_e
    =sum_{r<=R2} l_r sum_{[g,r]|e} chi(e/D2) X_e
    =O_A(K^(-A)),                                                          (3)
by ExactWeightDilation (1) with R there replaced by R2 D1, since
[g,r]<=R2 D1. The larger cutoff in this formula matters: one must NOT
keep D2=8 V R2 in (3) for growing g. Arbitrary powers absorb all
polynomially many terms. Summing (3) over g|d with coefficients mu(g)
gives zero to the same precision on the coprime class for every fixed
d<=D1. Removing e=1 gives -S_m(K) on each row. Multiplying by
a_d X_d, summing d>=2 and using the left dilation identity again gives
S_m(K)^2 with a POSITIVE sign. Integration gives (1); (2) follows by
subtracting the diagonal in ExactWeightDilation (3).
For each fixed d<=D1 these same calculations show cancellation of the
entire noncoprime row with the **new** weights:
  sum_{e>U,(d,e)>1} c_e X_e = O_A(K^(-A)).
All these statements precede integration in m, without averaging K.

## Uniform cost of the right coefficients

Let sigma=1+1/log K, J(r)=r^sigma prod_{p|r}(1-p^(-sigma)).
First we recall an elementary uniform estimate, for 1<=Y<=K:
 |sum_{j<=Y,(j,r)=1} mu(j) log(Y/j) j^(-sigma)| << r/phi(r).               (4)
For sigma=1 without the coprime restriction, the two identities
 sum_{j<=Y} mu(j) floor(Y/j)=1,
 sum_{j<=Y} mu(j) H_floor(Y/j)/j=1
follow by collecting divisors, H_n=sum_{a<=n}1/a. The first bounds
|sum mu(j)/j| by 2, and H_floor(y)=log y+gamma+O(1/y) for y>=1
then gives the bound for the logarithmic weight. To raise sigma, set
z=log Y, a=sigma-1, P(z)=sum_{j<=exp z} mu(j)/j,
F(z)=integral_0^z P(v)dv. The weighted prefix
P_a(z)=sum_{j<=exp z} mu(j) j^(-1-a)
equals exp(-az) P(z)+a integral_0^z exp(-av)P(v)dv by partial summation.
Consequently integral_0^z P_a(v)dv is O(1): the first integral is O(1)
by the bounded primitive F, and the second is O(az)=O(1)
by the same bound. For coprimality convolve mu with the indicator of
integers supported solely on primes of r, giving total harmonic cost at
most prod_{p|r}(1-1/p)^(-1). This proves (4).

For y_r=sum_{r|n,n<=R2} l_n/n^sigma, multiplicativity and (4) give
 |y_r| << 1_{r squarefree} r^(-sigma) (r/phi(r))/log(R2/U).
Expand the full nonnegative sum as in EqualDilationContraction (6):
 sum_{e>=1} e^(-sigma) (sum_{r|e} l_r)^2
    =zeta(sigma) sum_r J(r)y_r^2
    << (log K)/log^2(R2/U) sum_{r<=R2} (r/phi(r))^2/r
    <<_eta 1.
For the last step expand (r/phi(r))^2<=prod_{p|r}(1+6/p);
the average costs at most (1+log R2)prod_p(1+6/p^2).
Since D2<=K eventually and |chi|<=1, undoing the Rankin weight on
the needed support costs at most exp(1). This proves (1)'s norm bounds.

The remaining correlation involves the true additive geometry
d n+e n' near K. Although e/d is large, the two physical products
d n and e n' can both be of order K. Thus an earlier estimate requiring
one physical summand to be small cannot be applied just from this ratio.
