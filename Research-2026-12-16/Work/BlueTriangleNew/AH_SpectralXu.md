# The derivative mark does not break the half-grid: matching the long mixed density

Paper theorem for an explicit finite point model. Comparison input:
Yuanda Xu, [Simple zeros of the Riemann zeta-function: a local multiplicity
test and long mixed moments, v3](https://arxiv.org/pdf/2611.34546v3),
Lemma 2.3, Corollary 4.4 and [Theorem 5.1, (5.1)–(5.2)](https://arxiv.org/pdf/2611.34546v3#page=14).
The arithmetic theorem there is conditional on RH; the calculation here
is a finite-ensemble identity and limit. It is not a theorem transferring
arbitrary marked laws of zeta to the model.

## 1. A natural mark on a genuine half-grid

Use the N-point discrete unitary ensemble on the 2N-th roots, with
Vandermonde squared weight, as in AH_SpectralAlias. Write z_i for the
selected roots, P_k=Σ_i z_i^k, P_0=N, P_{−k}=conjugate P_k.
Choose a uniformly random selected index i and evaluate at w=1/z_i.
This extra sampling is included in expectation E*. Every spacing in
mean-spacing units is a positive half-integer.

Write D(w)=∏(1−wz_i)=Σ (−1)^k e_k w^k and 1/D(w)=Σ h_m w^m
as a formal series at zero. For real piecewise smooth continuous
taper f supported on [0,θ], 0<θ<1/2, vanishing at θ and extended
by zero to its right, put f_m=f(m/N). It suffices to take piecewise
C¹ functions with bounded derivative and finitely many pieces. Set

    F(w)=−w D'(w) Σ_m f_m h_m w^m /N.

Thus the mark uses the derivative at the actual sampled zero and
the tapered coefficients of the reciprocal of the SAME polynomial.
For a fixed positive integer d and a bounded symmetric Riemann integrable
test K supported on Σu_i≤ψ<1 as in Xu, define

    A(w)=(−1)^d/(d! N^d) Σ_{k_i≥1} K(k/N) ∏_{i=1}^d P_{k_i} w^{Σk_i}.

The negative sign per trace is from the logarithmic derivative of D.
One can restrict to distinct k_i without changing the mixed limit
below. The 1/d! is for ordered tuples.

**Result.** With I_f(s)=∫_s^∞ f and I=I_f(0),

    E* F → f(0)/2 + I,
    Var* F → [f(0)²+∫ f'²]/12,
    E* F conjugate(A) → (1/d!) ∫ K(u) D_d(u) du                     (1)

for real K (conjugate K for complex tests). Here D_d is EXACTLY Xu's
(5.1). For S⊆{1,…,d} put x=Σ_{i∈S}u_i, s=Σ_{i∉S}u_i,
V=Σ_{i∉S}u_i². Then

    D_d(u)=Σ_S (−1)^|S| { [1/2−s+s²/2−V] f(x)+(1−s)I_f(x) }.         (2)

Thus the leading derivative Gram and ALL these mixed moments alone,
even with the exact grid and this same-point derivative mark, are
compatible. This does not address finer-order errors, larger support,
or other products of marks.

## 2. Hook expansion, first and second moment

Write H_{m,j}=s_{(m+1,1^j)}, with m≥0 and 0≤j<N, of degree
l=m+j+1. By the two hooks in e_k h_m (Pieri's rule),

    N F(w)=Σ_{m,j} (−1)^j b_{m,j} H_{m,j} w^{m+j+1},
    b_{m,j}=(j+1) f_m − j f_{m+1}.

Indeed the first term comes from k=j+1, the second from k=j with
complete index m+1; when j=0 only the first appears. All these hooks
fit in the N×N square for N sufficiently large. Write
T_l=Σ_{m+j+1=l} b_{m,j}. Telescoping in j gives

    T_l=l f_0                      if 1≤l≤N,
    T_l=N f_{l−N}                  if l>N.

Whenever two homogeneous factors of degrees l,l' are sampled at w,
the extra sampling gives P_{l'−l}/N if the first is analytic and
the second conjugated. Thus in the resulting ordinary inner product
the LOWER degree side acquires a positive power sum. In all the
computations below the higher side is either an original hook or
a polynomial of degree ≤N. Total matched degree is <2N. By Alias §2,
the Schur inner product against that higher side is precisely the
stable one: any extra partitions outside the box drop out. In
particular a single cycle has character (−1)^j on H_{m,j}, giving
E*F=N^−2 Σ_l T_l and the first assertion.

For E*|F|², equal degrees contribute only matching hooks by
orthogonality. At unequal degrees, multiplication by a power sum
connects nested hooks by a single border strip (Murnaghan–Nakayama).
The skew shape is disconnected unless only the arm or only the leg
grows. After both hook signs the first case is positive and the second
negative. Consequently

    E*|F|² = N^−2 Σ b_{m,j}²
          + N^−3 [Σ_j (Σ_m b_{m,j})² − Σ_m (Σ_j b_{m,j})²].

Diagonal corrections in the bracket cancel. In Riemann sums b tends
to B(t,v)=f(t)−v f'(t), t=m/N, v=j/N. The expression becomes

    ∫∫ B² + ∫₀¹ (I+v f(0))² dv − ∫ (f−f'/2)²
    = ∫ f'²/12 + I² + I f(0) + f(0)²/3.

Subtracting the squared mean gives (1); polarization gives the full
real taper Gram.

## 3. Mixed moment at an arbitrary fixed tuple of cycles

Fix k=(k₁,…,k_d), U=Σ k_i<N. For an index set B write b=Σ_{i∈B} k_i,
σ_B=(−1)^|B|. In this section b is a subset sum, not a hook coefficient.
Consider first the UNsigned trace product, without the factor (−1)^d.
The mixed expectation with F has an overall N^−2 factor from F and
sampling. For a cycle list λ of total degree l, the signed hook
character (−1)^j χ^{(l−j,1^j)}(λ) is

    Σ_{B⊆cycles(λ)} σ_B 1_{b≤j}.

This is the coefficient of t^j in ∏_{k∈λ}(1−t^k)/(1−t):
the hooks are exterior powers of the standard representation, obtained
from the permutation representation by removing the constant line.
For clarity define the corresponding tail

    C_l(b)=Σ_{m+j+1=l, j≥b} b_{m,j}
          = T_l−b f_{l−b}   for 0≤b≤min(l,N),
          = 0                for b>N.

The value at b=l≤N is zero, as it must be. The identity follows by
telescoping the excluded j<b terms. We only use b≤l.

Three cases give the following contributions before N^−2.

* l=U: the sampling factor P_0=N gives N Σ_B σ_B C_U(b).
* l>U: the additional cycle l−U on the trace side gives
  Σ_B σ_B [C_l(b)−C_l(b+l−U)].
* l<U: on the F side multiply by P_{U−l}. In the stable power-sum
  inner product its adjoint is (U−l) ∂/∂P_{U−l}. It can therefore
  remove any one k_i=U−l on the trace side, with weight k_i.
  Summing over l gives
  Σ_i k_i Σ_{B⊆[d] except i} σ_B C_{U−k_i}(b).
  For d=1 the latter is zero (degree 0 has no F); define C_0(0)=0.
  Repeated k_i are counted once for each occurrence.

We record explicitly the asymptotic algebra. In this paragraph put
s=b/N, x=(U−b)/N and V=Σ_{i∈B}(k_i/N)², and keep the common σ_B.
Since Σ_B σ_B=0, the l=U contribution reduces to −s f(x).
For l>U the first tail C_l(b) contributes −s I_f(x). The second
tail is present only for l≤N+U−b. Its negative contributes, after
dropping the subset-independent integral from U/N to 1,

    −∫₀ˣ f(t)dt + (1−s²) f(x)/2.

Here the first term integrates T_l beyond N, and the second sums
(b+l−U) f_{U−b}. Replace −∫₀ˣ f by I_f(x) modulo a constant.
Finally for d≥2 the T_{U−k_i} terms in the third case vanish under
the alternating sum over the d−1 remaining indices. Group each
remaining term by B AFTER adjoining i. The sign changes once,
giving the positive correction

    Σ_{i∈B} (k_i/N)(s−k_i/N) f(x) = (s²−V) f(x).

This is zero also for d=1. Omitting this shorter-degree term would
give a false mismatch already at d=2. Adding gives exactly the
bracket in (2). The normalization (−1)^d turns σ_B into
(−1)^|S| with S the complement of B. All finite sums above have
uniform O_f,d(1/N) Riemann errors after normalization, by bounded
piecewise derivatives; the number of subsets is fixed. Thus repeated
frequencies on O_d(N^{d−1}) tuples have negligible total effect.
Riemann summation against K proves (1).

## 4. Check and scope

For d=1 the covariance density with the long witness is
    c_f(u)=(1−u−u²) f(0)/2 + ∫₀ᵘ f(t)dt − f(u)/2.
The witness mean density is −u by single-cycle orthogonality.
For f(t)=1−t−2t² up to 1/2 and zero after, the model gives
EF=19/24, Var F=19/72, and c_f(u)=u−2u³/3 below 1/2,
19/24−u/2−u²/2 above. These agree with Xu §1.4 as endpoint
values from below. Arithmetic hypotheses and limiting order are
those in Xu, not consequences of this ensemble construction.

For unmarked A,B of degrees at most N, the same sampling rule
matches their ordinary CUE Palm Gram exactly, because the matched
degree never exceeds N. This observation is not an identification
of every higher arithmetic moment. The proof of (1) uses only the
specified leading data, not any unknown joint-law transfer.

