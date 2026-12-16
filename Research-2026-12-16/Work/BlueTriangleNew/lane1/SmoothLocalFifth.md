# Full smooth asymmetric local bridge to the one-fifth exponent

Paper theorem under ordinary RH. This is the local-density complement
for the asymmetric smooth true prime-pair transfer. It does not assume
a Hardy-Littlewood asymptotic for any individual pair. Write e(x) for
exp(2 pi i x) when followed by parentheses.

Fix 0<delta<1/10 and K^delta <= M <= K^(.2-delta).
Use W(u)=integral H0(t)e(Mt(u-1))dt with uniformly smooth H0 supported
on 1<=|t|<=2. For each d,e positive with (d,e)=1 and de<=C M^3
let F_de be uniformly smooth with support in a fixed compact subset of
(0,infty). For arbitrary coefficients a_de=O_eps(K^eps), including
arbitrary submasks, we have
 sum_{d,e} a_de K/(de) sum_{r>=1} S_de(r) F_de(r/K) W(r/K)
       << K^(1-3delta),                                                (1)
where S_de(r)=sum_q c_q(r)c_q(d)c_q(e)/phi(q)^2 with Ramanujan sums.
Indeed the estimate allows absolute values AFTER the r sum for each pair.
In particular for D=CM, P1=K/D, P2=K/D^2, 2<=d<D, 2<=e<D^2,
take F_de to be the convolution of b(u) chi1(Ku/(d P1)) and
b(u) chi2(Ku/(e P2)), b smooth compact inside (0,1), chi_i smooth
zero up to 1 and one from 2 on. All derivatives are uniform: on the
transition K/(d P1), respectively K/(e P2), is bounded by twice the
reciprocal of the lower support endpoint. Fixed constants C may change.
There is no assertion here of the same range for two sharp thresholds.

## 1. Exact local Dirichlet series

Put A=de, b0=1 for even A, 2 for odd A,
 C_A=(A/phi(A)) b0 product_{p not dividing 2A}(1-1/(p-1)^2).
By the coprime case of LongPairLocal (3) or AdaptivePrimeBridge §3,
 S_de(r)=C_A 1_{(r,A)=1} 1_{b0|r} sum_{l|r} f(l)/l,
 f(l)=mu(l)^2 1_{(l,2A)=1} product_{p|l} p/(p-2).
Consequently for Re s>1,
 Z_A(s)=sum_r S_de(r)/r^s
 = C_A b0^(-s) product_{p|A}(1-p^(-s))
     zeta(s) zeta(1+s)/zeta(2+2s) E_A(s),
 E_A(s)=product_{p|2A}(1+p^(-1-s))^(-1)
         product_{p not dividing 2A}
         (1+(p/(p-2)) p^(-1-s))/(1+p^(-1-s)).
Indeed l is coprime to 2A and the cofactor r/l must be a multiple
of b0 coprime to A. The second product for E_A has corrections
O_eps(p^(-5/4-eps)) on Re s >= -3/4+eps; the first is O_eps(A^eps)
by bounding all sufficiently large local factors by p^eps. Thus E_A
is holomorphic there with this bound. Likewise the finite product
over p|A costs O_eps(A^(max(0,-Re s)+eps)), and C_A <<_eps A^eps.

## 2. Shift and exact cost

For G=F_de W put G*(s)=integral_0^infty G(u)u^(s-1)du. Uniformly
on -3/4<=sigma<=2 one has
 |G*(sigma+it)| <<_B M^-1 (1+|t|/M)^(-B).
This follows from Schwartz decay in M(u-1) and integration by parts
in log u: the jth derivative has L1 norm O_j(M^(j-1)). For each of
s=0 and s=1 one even has O_B(M^-B) by the frequency gap of H0,
integrating the smooth compact envelope in u first.

In Mellin inversion of sum_r S_de(r)G(r/K), shift the contour of
K^s Z_A(s) G*(s) from 2 to -3/4+eps, with eps sufficiently small.
Under RH the reciprocal zeta in the formula is holomorphic here,
including the zero of 1/zeta at 1. The possible poles s=1 and s=0
are simple, with polynomially bounded residues before the G* factor;
they cost arbitrary negative powers of K. In fact the s=0 pole is
removable for A>1. The horizontal contours vanish by rapid decay
and polynomial growth. On this new line RH gives
 |1/zeta(2+2s)| <<_eps (2+|t|)^eps.
The functional equation, absolute convergence for zeta(1-s) and
the RH Lindelof bound for zeta(-s) give
 |zeta(s) zeta(1+s)| <<_eps (2+|t|)^(3/2+eps).
These use only standard RH consequences at a fixed positive distance
to the right of the critical line. Integrating absolutely gives
 |sum_r S_de(r)G(r/K)|
    <<_eps K^(O(eps)) (A/K)^(3/4) M^(3/2)
    <<_eps K^(O(eps)) (M^5/K)^(3/4).
The final exponent is at most -15 delta/4 + O(eps). Multiplication
by K/(de) and harmonic summation absorb the coefficient and logarithmic
losses by choosing eps small in terms of delta. This proves (1) at
the same fixed K, with no averaging over K or change of arithmetic model.
