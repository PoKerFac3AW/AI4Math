# Why the unlocalized Harper operator cannot merge a positive-width band

This is a lower bound on the actual non-radial Mellin norm of the
original coefficients. It is NOT a lower bound on the physical
shell or on a signed coprime integral. Assume RH. Let
      1/2<a<b<c<e<1,  0<η<min(a/4,(1-e)/2)
be fixed. Let X^.91<=T<=X, L=log T. Put I=[T^a,T^b].
For statements about large-large terms one can take a>.55.
Use exactly b_q of BlueMirrorAssembly and
  C_d(s)=sum_{q in I,d|q} b_q prod_{l|q, l prime}(l^(1-s)-1).
Then for s=1/2+it and any fixed nonzero smooth nonnegative
weight W supported in (1,2),

    int W(t/T) |ζ(s) C_1(s)|² dt       ~_order T L²,               (1)
    sum_d int W(t/T) |ζ(s) C_d(s)|² dt ~_order T L³.               (2)

The upper bounds follow from VaughanHarperGram and the exact
inversion in VaughanHarperWindows. Both lower bounds persist
after deleting the Dirichlet coefficients at n<=T^c. They even
persist after projecting onto a single well-separated set of
frequencies common to all the dyadic q bins in I. Thus no TT*
argument bounding the ORIGINAL unlocalized positive integrals
can remove the extra log, regardless of the tightness of its
operator estimate.

## 1. Stable resonance of actual coefficients

By the Mellin shift in VaughanMirrorRough section 3,
uniformly for squarefree q<=T^b,
            μ(q)b_q=(1+O(X^(-κ)))/φ(q)                          (3)
for some κ>0. Indeed on Re z=-1/4 the local product is q^o(1),
(3X/q)^(-1/4)<<X^(-(1-b)/4), 1/ζ(1+z)<< (2+|Im z|)^.1
under RH, and the remaining denominator is z². In particular
the signs here concern the actual b_q, not an invented mask.

Write the Dirichlet coefficients of ζ(s) C_d(s) as A_d(n);
they are sum_{q in I,d|q} b_q c_q(n). For squarefree d<=T^η
and prime p in (T^c,T^e], the prime p does not divide q. Since
q is squarefree and d|q,
          c_q(d p)=φ(d) μ(q/d).
Consequently
        A_d(d p)=μ(d) φ(d) sum_{q in I,d|q} μ(q) b_q.             (4)
Its absolute value is >> L φ(d)/d. To see this write q=d m,
and use (3) and 1/φ(m)>=1/m. Uniformly in these d one has
 sum_{n<=Y,(n,d)=1} μ²(n)
    = Y (φ(d)/d) prod_{l prime,l not dividing d}(1-l^(-2))
                           +O(tau(d) sqrt(Y)).
Expand μ² by square divisors, count coprime multiples with
the elementary divisor formula and extend the square-divisor
sum. Partial summation over T^a/d<=m<=T^b/d proves the assertion.
In particular for d=1 all A_1(p) are of order L, with the SAME
positive sign in every constituent bin of q. For a complete
doubled q interval inside I the corresponding coefficient is
bounded below by a positive constant by the same calculation.

## 2. Testing on a genuinely separated polynomial

For each d above test against
        B_d(s)=sum_{T^c<p<=T^e} (d p)^(-s).
Then
   int W(t/T) ζ(s) C_d(s) conj(B_d(s)) dt
     = T (int W) sum_p A_d(d p)/(d p) + O(T^(-10)),               (5)
   int W(t/T) |B_d(s)|² dt ~_order T/d.
For detail, truncate ζ by the elementary Euler summation
formula at T^100 (round to an integer). For t~T the integral
correction of size T^50/T cannot be dropped by magnitude.
It is proportional to (T^100)^(1-s)/(s-1); against the indicated
test every log frequency from the numerator is separated by
>>log T, and repeated integration by parts in t/T kills this
term to any prescribed power, differentiating the smooth
rational factor as well. The remainder O(T (T^100)^(-1/2))
is negligible even with the polynomial bounds for C_d and B_d.
In the finite sum any distinct integer frequencies m,n with
n=d p<=T^(e+η) have |log(m/n)|>>T^(-e-η). The rapid Fourier
decay of W removes all such terms to any prescribed power
since e+η<1, even after all polynomially many terms are summed.
This also proves (5) if the low coefficients n<=T^c are deleted.
The prime harmonic sum here tends to log(e/c)>0.

Cauchy now gives a lower bound
                    >> T L² (φ(d)/d)²/d.
Use d=1 for (1); summing over squarefree d<=T^η proves (2).
Indeed their harmonic sum is of order L, and the weighted
average of d/φ(d) on that set is bounded by sum_{d<=T^η}1/φ(d)
divided by their harmonic sum. Hence a positive fraction of
the harmonic mass has φ(d)/d bounded below.

For d=1 the same fixed test simultaneously projects every
complete doubled q bin onto a vector pointing in the same
direction. The squared projection of the sum of order L
such bins is order T L², not T L. This is a concrete failure
of a proposed unlocalized almost-orthogonality estimate.

## 3. Exact limitation

The C_1 integral has kept all gcds in a Hermitian majorant;
(2) is instead the cost of a PARTICULAR positive divisor
vector for the exact gcd-one test. It does not bound below
a signed sum with coefficients μ(d). Neither proves that any
true radial piece is large. In fact d p<=T^(e+η)<X/L² for
large X, so precisely these witnesses are outside the lower
physical taper of BlueMirrorAssembly. This is a necessary
distinction: any improved argument must use the actual
log-frequency localization before discarding the phases or
else stay with a signed form. Removing the constant Dirichlet
coefficient alone will not suffice.
