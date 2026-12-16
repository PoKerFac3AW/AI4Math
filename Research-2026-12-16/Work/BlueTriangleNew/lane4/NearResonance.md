# Nonzero near-resonances of the actual class-reflection remainder

Paper theorem, not Lean. Assume ordinary RH. Use SmallModulusReflection.md
through (9), including its notation for z=theta-1 on [1,N], z_q, P_q,
D_q and W_q. Here Q=floor(sqrt N), L=log(2N), delta=1/L. Put
 alpha_k=k/(2N), -N<k<=N, hat f(k)=sum_{n=1}^N f(n)e(n alpha_k).
The same grid is used for ALL q, even when q does not divide 2N.
Define A_q by the existence of a NONZERO integer a with
 |q alpha_k-a|<=delta.
For sufficiently large N this excludes the central lobe near zero.
Then for every N (sufficiently large),
 (1/Q) sum_{Q<=q<2Q} sum_{k in A_q} |hat z_q(k)|^2/(1+|k|) << N L^2.     (1)
Thus this entire offset range may be deleted from the true signed
quadratic term on this grid, even with arbitrary bounded mask weights
there. Each center has half-width 2N/(qL) in grid units. The central
lobe and the remaining nonresonances have NOT been bounded here.

## 1. A discrete RH input away from zero

We use
 sum_{c sqrt(N)<=|k|<=N} |hat z(k)|^2/(1+|k|) <<_c N L^3               (2)
for fixed c>0. For a dyadic K>=c sqrt N, K<=|k|<=2K, take
h=max(1,floor(N/(8K))). The modulus of the transform of the interval
1,...,h is >>h there by a geometric sum. Finite Parseval modulo 2N
after multiplying by it gives
 sum_{K<=|k|<=2K} |hat z(k)|^2 << (N/h^2) sum_j |sum_{j<n<=j+h}z(n)|^2
where the sequence is zero extended and the nonzero intervals do
not overlap their periodic copies. The sum on the right before its
factor is O_c(N h L^2): the two end regions cost O(h^3 L^2) since
h<<_c sqrt N. In the interior for Lambda-1 use Goldston and Yang,
https://arxiv.org/pdf/1601.06902 , Lemma 6 (6.4), the Saffari-Vaughan
bound on the Selberg integral. For integer h the integrand is constant
on each interval [j,j+1), giving the stated discrete bound directly.
Replacing Lambda by theta costs at most h^2 times the squared norm
of the higher-power coefficients, O(h^2 sqrt(N) L^2), by Cauchy and
counting powers, which is acceptable. Thus each block costs O(N K L^2)
before weighting. This proves (2).

## 2. Count the available moduli before taking the spectral bound

Fix x=|alpha_k|>0. If any q contributes then 2Q x>=1-delta, so
Q x>>1. There are O(Q x+1)=O(Q x) possible positive absolute centers
and at most 1+2delta/x integers q per center. The proportion of q
is therefore O(x+delta), including both endpoint losses. On A_q
one has |k|>>sqrt(N). Thus for z itself, (1) follows by using (2)
on the delta part and full Parseval on the x part:
 delta N L^3 + (1/N) sum_k |hat z(k)|^2 << N L^2.
For D_q the same sum at each q costs O(q ||D_q||_2^2)=O(q^3 L/N)
by (9) of SmallModulusReflection.md, since 1/(1+|k|)<<q/N.

## 3. Actual incomplete q periods for P_q

We prove the stronger bound over every channel nearest to a NONZERO
residue a mod q. Assign ties consistently, and write
 alpha_k = a/q + rho/q mod 1,   |rho|<=1/2.
For a!=0 set d_a=min(a,q-a), w_a=q/d_a. On that channel,
 1/(1+|k|)<<w_a/N. There are O(1+N/q) points per channel.
Use V_b=Z(b/q) for 1<=b<q and D_N(x)=sum_{n=1}^N e(nx).
Then exactly
 hat P_q(k)=(1/N)sum_{1<=b<q} V_b D_N(alpha_k-b/q).
The term b=a costs O(W_q) in total weighted square: on each channel
sum_k |D_N(alpha_k-a/q)|^2<=2N^2 by full discrete Parseval, and
sum_a w_a |V_a|^2=N W_q.

For b!=a let m=dist(a-b,q Z). Then |D_N(alpha_k-b/q)|<<q/m.
We have the elementary weighted square-matrix bound
 sum_{a,b!=0,a!=b} (w_a/w_b)/m^2 << q+log^2(2q) << q.
Indeed d_b<=d_a+m; for each a there are at most two b per m.
Thus for fixed a the sum is O(1+log(2q)/d_a). Summing gives the claim.
For each row a apply Cauchy with weights w_b to the off-diagonal
sum. After multiplication by w_a/N and summation over points the cost is
 << (1+N/q) (q/N)^2 (1/N) (sum_b w_b|V_b|^2)
                        sum_{a,b!=0,a!=b}(w_a/w_b)/m^2
 << (q^2/N) W_q
because q<=N. This proves the required P_q bound without treating
a nonintegral period as an exact quotient. By SmallModulusReflection
(6) the mean W_q is O(N L). Now z_q=z-P_q-D_q proves (1).

## 4. Remaining signed expression

Write C_N(k)=(1/(2N))sum_{r=1}^N e(-r alpha_k). It has modulus
<<1/(1+|k|). Exact orthogonality, including that r=2N is not counted,
gives Q_N(z_q)=sum_k C_N(k) hat z_q(k)^2. Consequently
 Q_N(Lambda-1)= (1/Q) sum_{Q<=q<2Q} sum_{k not in A_q}
                   C_N(k) hat z_q(k)^2 + O(N L^2).
No estimate for the displayed signed remainder follows just from
the small measure of the deleted windows. In particular the result
does not claim an all-frequency log saving.

