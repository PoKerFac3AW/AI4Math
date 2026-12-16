# True signed prime pairs on the low-product side of the transition

Paper theorem, ordinary RH. This treats a part of the ACTUAL coprime
prime sum on a full smooth displacement annulus J comparable to H.
It does not approximate individual pair counts by local densities.

## 1. Region, cutoffs and result

Use AllPowerCoprime, K a fixed large integer, H=K/M,
 K^delta<=M<=K^(1-delta), P=H/(C K^nu), 0<nu<delta/4, C>=64.
Assume in addition M>=K^(.5+beta), with beta>0 fixed. Let 0<a<delta/10
and 0<epsilon<1 be fixed. Take arbitrary smooth doubled prime masks
w(p/A), w'(p'/B) supported in [1/2,2] in their scaled variables,
with uniformly bounded fixed seminorms, such that
 A B <= K^(1-epsilon).
As usual b is smooth compact inside (0,1), omega zero through 1 and
one from 2. The following estimate holds for some c>0 independent of
the active dyadic boxes, with ordered primes including p=p':

 sum_{d,e>=2,(d,e)=1} sum_{p,p' primes}
    log p log p' omega(p/P)omega(p'/P) w(p/A)w'(p'/B)
    b(dp/K)b(ep'/K) W((dp+ep'-K)/H)  << K^(1-c).                       (1)

Here W may be any fixed odd smooth compactly supported profile,
including support 1/2<=|u|<=2. It may equally be a fixed odd Schwartz
profile, or the transform of a smooth frequency-shell profile supported
on 1<=|t|<=2 without parity. Thus no restriction to J=o(H) is made.
The estimate sums over logarithmically many boxes on each axis, with
any bounded box coefficients. It corresponds to de well ABOVE K on
the support, not to the remaining transition or smaller cofactor products.
In particular A,B necessarily exceed P/2 in active boxes, so each is
at least K^(delta/2) for large K. Both primes are o(K), hence d=1
and e=1 are automatically absent. We use e0(v)=exp(2 pi i v).

## 2. Reciprocal exponential-sum input

For fixed 0<rho<1 and C0>1, on arbitrary subintervals of y comparable
to Y, with Y^rho<=F<=Y^C0, one has
 sum_y a(y) e0(+- F Y/y) << Y^(1-kappa),                               (2)
for a(y)=mu(y) or a(y)=1_{y prime} log^2 y, with kappa>0 depending
only on rho,C0. The constants tolerate fixed enlargements of scale
by shrinking rho and increasing C0. Here is a proof, including the
low end of F needed for the physical annulus.

First consider ordinary unweighted subintervals n comparable to Z,
Z>>Y^.09, Z<<Y, with phase +-F1 Z/n, Y^(rho/3)<=F1<=Y^(C0+1).
If F1<=Z^1.5 the second derivative test gives
 O(sqrt(F1)+Z/sqrt(F1)), saving a fixed power of Y.
Otherwise let k=ceil(2 log F1/log Z), R=floor(Z (Z/F1)^(1/k)).
Then k is bounded, Z^.49<=R<=Z^.95 for large Y, and kR=o(Z).
The normalized van der Corput inequality iterated k times with Jensen
bounds |S/Z|^(2^k) by a constant times 1/R plus the mean absolute
normalized k-fold differenced sum at positive shifts <=R. The fraction
with a shift below R Z^(-1/(4k)) is O_k(Z^(-1/(4k))). For the rest the
absolute second derivative is comparable to F1 prod h_i/Z^(k+2),
between constant multiples of Z^(-5/4) and Z^-1, by integrating the
derivative of order k+2 over the shifts. The second derivative test
again saves a fixed power. All intersection intervals are allowed.

For mu use u=mu restricted to y<=Y^.1 and
 mu=2u-u*u*1+(mu-u)*(mu-u)*1
with Dirichlet convolution. For Lambda set v=Lambda restricted to
the same range and use
 Lambda=u*log+v-u*v*1+(mu-u)*(Lambda-v)*1.
The terms supported only on y<=Y^.1 vanish. The terms with a free 1
or log and the other variables small have inner length >>Y^.8;
apply the preceding estimate and partial summation. In the remaining
bilinear terms the two large factors have lengths Z,T>>Y^.1, ZT
comparable to Y, grouping the final 1 with the second factor.
Their coefficients are Y^o(1). Apply Cauchy in n comparable to Z
and expand pairs t,t' comparable to T. Pairs |t-t'|<T Y^(-rho/4)
cost a fraction O(Y^(-rho/4)+1/T) before square root. Otherwise
 F1=F Y |1/t-1/t'|/Z >> F Y^(-rho/4)
fits the preceding bounds. The two product constraints give an
interval in n. This proves a fixed power saving, absorbing logarithms
and divisor losses. Remove higher powers from Lambda trivially at
cost O(sqrt(Y)log^2 Y) and use partial summation for the extra log.
This proves (2).

## 3. Actual frequency partition

Write W(u)=integral W-hat(t)e0(tu)dt. The frequency weight is
 h(m)=W-hat(m/M)/M
multiplying e0(-m). Let 0<theta<min(beta/4,delta/10).
The range |m|<=2K^theta costs O(K^2 log^2 K (K^theta/M)^2)
by W-hat(0)=0 and the trivial one-sided O(K log K) count. For the
frequency-shell alternative this range is empty. The tail |m|>=M K^a
costs arbitrary savings by Schwartz decay. Use a smooth dyadic
partition on the rest, with shells |m| comparable to U,
 K^theta << U << M K^a.
The scaled profiles U h(Uv) after cutoff have uniformly bounded
derivatives of every fixed order. Separate signs of m. Expand the
coprimality condition by mu(g); d=gj, e=gj', with no exclusions of
j=1 or j'=1 needed by §1. Fix
 0<lambda<min(epsilon/4,delta/10,theta/4).
We treat g<=K^lambda and g>K^lambda separately.

## 4. Small g: the true prime aliases force equality

For fixed p, Poisson summation in j gives, writing Y_p=K/(gp),
 sum_j b(j/Y_p)e0(mj/Y_p)=Y_p sum_k b-hat(k Y_p-m).
In the present range Y_p>>K^(epsilon-lambda), and analogously for p'.
Discard terms with |k Y_p-m|>K^z for small fixed
 0<z<min(theta/4,epsilon/8,delta/10).
The error summed over all inputs is negligible to arbitrary order
by the Schwartz bound, since all parameters are polynomially bounded
and Y_p>>1. Every surviving k is nonzero, of the sign of m, and
 |k|/p << U g/K << K^(-delta+a+lambda)=o(1).
Two peaks must satisfy
 |k p'-k' p| <= 2K^z g p p'/K << K^(z+lambda-epsilon)=o(1).
Since k,k' are nonzero and smaller in modulus than p,p', primality
forces p=p', k=k'. In particular there is no contribution from
distinct primes in this small-g portion beyond rapid errors.

For the coincident peaks the two boxes must overlap, so A comparable
to B, A<<K^((1-epsilon)/2). Up to rapid errors sum only over integers
 |k| comparable to U g A/K
with fixed generous margins covering all possible peaks. Their number
is O(U g A/K), including when this is too small for any. On the common
prime support Y_p comparable to K/(g A) and Y_p>>1. Restore the full
integral in m, since the previously discarded tails are negligible.
For a dyadic weight h_U(m)=U^-1 phi_U(m/U), substituting v=m-kY_p gives
 integral h_U(m)e0(-m) Y_p^2 b-hat(kY_p-m)^2 dm
 = Y_p^2/U e0(-kY_p)
     integral phi_U((kY_p+v)/U)e0(-v)b-hat(-v)^2 dv.
After factoring (K/(g A))^2/U the remaining amplitude apart from the
displayed exponential and log^2 p is uniformly smooth in p/A, including
the two prime cutoffs and box weights. Indeed |k|Y_p/U is bounded.
In (2) the reciprocal parameter is F=|k|K/(g A) comparable to U,
between fixed positive powers of A by the lower bounds on A,U.
Partial summation saves a fixed power of K. Hence the small-g cost
per g is at most
 (U g A/K) (K/(g A))^2 U^-1 A K^-c = (K/g) K^-c
for a fixed c>0, as required.

## 5. Large g: the signed common-divisor operator

For each side insert its own prime polynomial
 A_i(s)=sum_p (log p) omega(p/P) w_i(p/A_i^scale) p^(-s)
where the two scales are A,B. The argument of AllPowerCoprime §§2-3
applies with U in place of M, and these polynomials replacing its
common polynomial. For precision the g sum can stop at K/P; beyond
that both original sums vanish. The Mellin representation uses
sigma=1/2+eta with eta arbitrarily small. On |t| comparable to U,
 zeta(sigma-it) A_i(sigma-it) << K^xi
for every fixed xi>0 under RH, by the same explicit formula on a
smooth prime block (pole rapidly small by U>>K^theta, scaled derivatives
uniform). The zeta pole in the shift is negligible for the same
reason. Outside the stationary height interval use nonstationary
phase, also as there. The continuous bilinear inputs on this interval
have L2 norms O(K^xi sqrt U).

For a possibly partial dyadic block g comparable to G>K^lambda/2
the joint kernel after the two stationary expansions and smooth
symbol separation is exactly of the form in AllPowerCoprime (5)-(6):
 U^(-3/2) psi(r/U) exp(i[r log(r/(2 pi))-r])
       times sum_{g in block} mu(g) g^(-1-2eta+ir),
with r the sum of the two positive heights for m>0, and conjugate
phase for m<0. As in FarCofactor §4 its angular Fourier transform
is O(U^-1 G^-kappa') uniformly: away from log(UG) integrate by parts;
near it the saddle for fixed g has phase e0(-exp(xi')/g) and smooth
amplitude of size O(U^-1) before the g-weight, with error O(U^-2).
Here exp(xi')/G is comparable to U. As G<=K and G>>K^lambda, U lies
between G^(theta/2) and G^(2/lambda) for large K. Thus (2) and partial
summation give kappa'>0, including the saddle error after decreasing
kappa'. The bounded smooth symbol separation and continuous Fourier
operator norm therefore cost O(K^(1+2eta+2xi) G^-kappa') per block.
Choosing eta,xi small in terms of lambda and kappa', and summing
the logarithmically many blocks and shells, proves (1).

The product condition on the PRIME scales, not merely on the
frequencies, is what forced exact equality in §4. At A B comparable
to or larger than K the integer determinant need not vanish. That
region remains unestimated here.
