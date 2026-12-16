# Exact resonance classes in the hard reflection determinant

Paper identities, not Lean checked. No smoothing or product-wall approximation. For f=Λ−1 and a(n)=−μ(n)log n−1_(n=1), one has f=a*1. Fix the true hard cutoff a+b<=N, and a consecutive integer label interval J=(A,A+H] inside 1,...,N−1. The remaining wing/middle determinant has the form
D_N(J)=Σ_(x<y in J)[f(x)f(N−y)−f(y)f(N−x)].
For a term of its expansion the true sum is N−(y−x) or N+(y−x), respectively. Thus a true-sum-preserving permutation cannot by itself match the two formal monomial sectors; the following treatment instead expands the real coefficient in the physical divisor labels and pairs congruence phases exactly.

## Residue mismatch

Write P_n(x)=1_(n|x), Δ_m(x)=1_(x≡N mod m)−1_(m|x). If W_J(u,v)=Σ_(x<y in J)(u(x)v(y)−u(y)v(x)), then
D_N(J)=Σ_(n,m>=1) a(n)a(m) W_J(P_n,Δ_m),
since W_J(P_n,P_m) is antisymmetric in the labels and its full weighted sum is zero. The sum is finite because a real active P/Δ label cannot exceed the largest true physical integer in the window/reflection. The gauge correction P_m uses labels no larger than the same global bound N; taking the formal sums to N suffices. Every m|N then has Δ_m=0 exactly on the whole hard interval. This is an exact removal of compatible true arithmetic labels, not an assumed symmetry of the primes.

Let g=gcd(n,m), L=lcm(n,m), and Ψ_m be the unique m-periodic function on integer inputs with Ψ_m(A+1)−Ψ_m(A)=Δ_m(A+1) and mean zero. It takes only two values (zero when Δ is identically zero). Let B_A=W_(A,A+L](P_n,Δ_m). The exact cycle formula is
B_A=h_g(N)+2(m/g)Ψ_m(A),
h_g(N)=0 if g|N, and 1−2{N/g} if g does not divide N.
To prove it, first average over A mod L. For each circular gap d=y−x mod L with d≡N mod g there is exactly one solution pair x≡0 mod n, y≡N mod m; there are L/g such gaps. Averaging the oriented order gives 1−2d/L for d=1,...,L−1 and zero for d=0. Sum over this coset and subtract the analogous unshifted coset to get h_g(N). On rotating the first point of the block to the end, its oriented interaction changes by 2(L/n)Δ_m(A+1), since the total Δ mass over L is zero and total P_n mass L/n. This recovers B_A exactly from its mean. In particular, at A=0, writing r∈{1,...,m} for N mod m,
B_0=2(floor(r/g)−m/g)+1−1_(g|r),
which follows either from Ψ_m(0)=−(m−r)/m or directly by counting integers on the two sides of each y.

## Exact complete period, cross-boundary and residual separation

Set q=floor(H/L), e=H mod L. Partition J first into q full L periods, then one tail. Different complete periods have zero cross term since Δ_m has mass zero on each one. The complete-vs-tail wedge is precisely q (m/g)[Ψ_m(A+H)−Ψ_m(A)] because the complete P_n mass is q m/g, the complete Δ mass is zero, and the total tail Δ is the full J Δ. By joint periodicity, translate the tail to the first e positions after A. Thus
W_J(P_n,Δ_m)
= q [ h_g(N)+(m/g)(Ψ_m(A)+Ψ_m(A+H)) ]
 + W_(A,A+e](P_n,Δ_m).
The coefficient in brackets depends on m,g,N,A,H but not on the reduced physical label n/g. This exact formula retains both endpoint phases, unlike averaging the starting point and implicitly discarding its flux.

## Complete count merged over a full true arithmetic class

Fix m and g|m, set D=H/m, write n=g u with gcd(u,m/g)=1. Then L=m u and q=floor(D/u), exactly including the constraint L<=H; no common lcm cutoff or small-label synchrony is imposed. Let
C_(m,g)(D)=Σ_(gcd(n,m)=g) a(n) floor(D/(n/g)).
All n contributing to this complete-period count are <=H g/m<=N. It vanishes for nonsquarefree g. For g>1 squarefree, let R=lcm(g,m/g), Ψ_R^sm(D)=# {v<=D: every prime factor of v divides R}, and ψ_R(t)=Σ_(k<=t,(k,R)=1)Λ(k). For g=1 use R=m. With this notation the exact formulas are:
* g>1: C_(m,g)(D)=μ(g)[Σ_(v<=D,v R-smooth) ψ_R(D/v)−log g · Ψ_R^sm(D)].
* g=1: C_(m,1)(D)=Σ_(v<=D,v m-smooth) ψ_m(D/v)−floor D.
For the first case, μ(gu) is zero unless gcd(u,g)=1 and otherwise equals μ(g)μ(u); log(gu)=log g+log u. Set μ_R=μ·1_(coprime to R). Then μ_R*1=1_(R-smooth) and (−μ_R log)*1=Λ_R*1_(R-smooth), with Λ_R=Λ·1_(coprime to R). These follow from the Euler factors or finite divisor summation, and give the two classes after expanding floor D/u. The g=1 term includes the genuine −δ₁ and specializes at m=1 to the true centered prefix f (although Δ_1=0).

Thus the entire complete contribution (including the cross-boundary wedge above) equals
Σ_(m<=H) a(m) Σ_(g|m) [h_g(N)+(m/g)(Ψ_m(A)+Ψ_m(A+H))] C_(m,g)(H/m).
This is a true Λ convolution inside the live determinant rather than a period count replaced by its approximate density. The factorized endpoint mode is still generally nonzero. The exact leftover is Σ_(n,m) a(n)a(m) W_(A,A+(H mod lcm(n,m))](P_n,Δ_m). In particular when lcm(n,m)>H, the entire original hard mismatch for those labels lives in this term. No complete-period class, independent relative-phase formula, or pointwise Λ bound justifies dropping that large short-orbit sector. No O(N log²N) bound is asserted.

