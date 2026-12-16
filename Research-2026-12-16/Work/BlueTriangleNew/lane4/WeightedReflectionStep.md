# A genuine weighted short-average calculation for one reflected step

Paper result under ordinary RH, not Lean. Use the definitions of
NearResonance.md. This treats one discrete step of the remaining
signed reflection, with all data FROZEN at N. It is not a bound
for the prefix or a telescoping of changing data.

## 1. Statement

Let Q=floor(sqrt N), L=log(2N), delta=1/L. Take a fixed real even
smooth bump U supported in (-1,1), 0<=U<=1, U(0)=1. Periodize
W(x)=sum_{j in Z} U((x-j)/delta). Its Fourier coefficients are
 c_l=delta Uhat(delta l), Uhat(t)=integral U(x)e(-t x)dx.
In particular sum_l c_l=1, sum_l |c_l|=O(1), c_0=O(1/L).
On alpha=k/(2N), -N<k<=N, take the smooth nonresonance weight
 M_q(alpha)=1-W(q alpha)+U(q alpha/delta).
This removes the nonzero bumps and leaves the central one intact.
For fixed N and integer endpoint m let
 T_N(m)=(1/Q)sum_{Q<=q<2Q} (1/(2N))sum_k M_q(alpha) hat z_q(k)^2
                                    sum_{r=1}^m e(-r alpha).
By NearResonance.md, Q_N(Lambda-1)=T_N(N)+O(N L^2).
For every fixed A>0 we prove

 T_N(N)-T_N(N-1)
  = (1-c_0) G(N) - N sum_{0<|l|<=L^2} c_l A_l(N) + O_A(N/L^A),         (1)
 A_l(N)=2 C2 sum_{d odd squarefree}
            b(d) gcd(2d,|l|)/(2d) 1_{gcd(2d,|l|)|N}.

Here G is the ordered true log-weighted prime count, C2 and b are
as in EmpiricalEven.md. The arithmetic series is absolutely convergent
for every nonzero l. The zero-shift coefficient is 1-O(1/L), not
small. In particular, after subtracting the corresponding explicit
one-step local model
 (1-c_0)N S(N)-N sum_{0<|l|<=L^2} c_l A_l(N),
the true remainder is exactly (1-c_0)(G(N)-N S(N)) to arbitrary log
precision. A short-average theorem cannot simply erase this term.

## 2. Central lobe and periodic class cancellation

The extra U(q alpha/delta) term in this one step costs
O_A(N/L^A) on average. Indeed on |alpha|<=delta/q use the interval
transform of length floor(Q/8). The discrete Fejer estimate proved
in NearResonance.md Section 1 gives
 (1/(2N)) sum_{|alpha|<=delta/q} |hat z(k)|^2 << N L^2/Q.
For D_q the full average over frequencies is O(q^2 L/N) by (9) of
SmallModulusReflection.md. For P_q, writing V_b=Z(b/q), use
 |hat P_q(k)| << (1/N) sum_{1<=b<q} |V_b|/||b/q||
               << sqrt(q L W_q/N).
This follows by geometric summation since every nonzero center is
at distance at least half its distance to 0 from the central lobe.
Even ignoring the lobe's small width, averaging the square over q
costs O(Q L^2) by (6) of SmallModulusReflection.md. All these costs
save a fixed power.

For the remaining mask 1-W(q alpha), its Fourier coefficients are
d_l=1_{l=0}-c_l at shifts lq. Thus sum_l d_l=0 exactly.
Fourier orthogonality yields the weighted average of
 C_q(r)=sum_{1<=u,v<=N,u+v=r} z_q(u)z_q(v)
at r=N-lq, with periodicity modulo 2N. Terms |l|>L^2 contribute
O_A(N/L^A), since the Fourier tail has arbitrary log savings and
each reflected coefficient is O(N L^2) even on the circle.
All remaining endpoints satisfy 0<N-lq<2N, with no alias.

Write z_q=z-B_q where B_q is the finite class average minus the
overall average, periodic in its argument modulo q and O(L).
At exactly these integer shifts,
 C_q(N-lq)-C_z(N-lq)=C_q(N)-C_z(N)+O((1+|l|q)L^2),
where C_z denotes the corresponding uncorrected sum on [1,N].
Indeed in the mixed term sum z(u)B_q(r-u) the second factor is
unchanged and the summation range differs at no more than O(1+|l|q)
endpoints. The same holds with both factors B_q. Symmetry handles
the other mixed term. There is no assumption that q divides N.
The constant term therefore cancels against sum_l d_l=0, up to
negligible Fourier tails. The endpoint cost is O(Q L^4).

## 3. Short-shift input and its limits

Using RH for Theta, uniformly for |l|<=L^2,
 C_z(N-lq)=G(N-lq)-N+O(sqrt(N)L^4).
Indeed the full positive convolution is G(r)-2Theta(r-1)+(r-1).
For r>N the truncation at N omits O(|l|q) terms of size O(L^2).
The -N term cancels in the signed mask.

For fixed 0<|l|<=L^2, apply Matomaki, Radziwill and Tao,
https://arxiv.org/pdf/1707.01315 , Theorem 1.3(iv), (13), to an
interval containing all r=N-lq. Its length can be taken
3|l|Q, beginning at X=N-2|l|Q for l>0 or X=N for l<0.
With, for example, epsilon=1/10 the bounds
 X^(8/33+epsilon)<=3|l|Q<=X^(1-epsilon)
hold for large N. The theorem allows O_B(|l|Q/L^B) exceptions
at error size O_B(N/L^B), for every fixed B. It applies to
Lambda*Lambda; replacing prime powers costs O(sqrt(N)L^3)
uniformly by counting powers on either side. The q-to-r map is
injective, and the exceptions each cost O(N L^2) including the
model by the elementary S(r)<<L estimate. Dividing by Q and taking
B>A+6 thus gives
 (1/Q) sum_q G(N-lq) = (N/Q) sum_q S(N-lq)+O_A(N/L^A).
In pulling out N use |r-N|<=2L^2Q and S(r)<<L. No such application
is possible at l=0: the q-to-r map would be constant.

Finally S(r)=2 C2 sum_{2d|r} b(d). The congruence lq=N mod 2d
is solvable precisely when g=gcd(2d,|l|) divides N, in which case
its density in q is g/(2d) with counting error at most one. Use
d<=2N, sum b(d)<<L, and extend the main series by the bound
sum_{d>2N} b(d)/d << L/N. We get
 (1/Q) sum_q S(N-lq)=A_l(N)+O(L/Q+|l| L/N),
proving (1) after summing the absolutely bounded Fourier weights.
The comparison does not use the stronger-than-needed claim that all
shifts are typical. It uses the actual exception count only after
normalizing by Q. The theorem in https://arxiv.org/pdf/2606.29559,
Theorem 1.1, instead allows O_B(N/L^B) exceptions on intervals of
length comparable to N; that statement alone would not supply this
argument. Neither theorem controls the zero shift by itself.

