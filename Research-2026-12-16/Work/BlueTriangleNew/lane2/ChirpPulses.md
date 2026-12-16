# Local log windows: an exact sampled chirp and a sparse dyadic RMS obstruction
Paper supplement to AdditiveSaddle, SeriesResidual, OddLogRMS. Assume RH.
Let X be large, L=log X, X/2≤N≤3X, y=log N. Use A(N)=tri or the
corrected signed even residual D(N) of SeriesResidual; the same estimates apply.
All constants below are independent of X. This is not a pointwise bound.

## 1. Fixing the list, then sampling the phases
Use all ordinates 1≤g,u (as in OddLogRMS §1) with ψ((g+u)/(2πV)).
Over the indicated N one can fix the common list of dyadic V from
exp(L^{2/3}) through X/L² in the identity up to O(L²) on A(N)/N.
Indeed the two actual thresholds vary by bounded factors. Each altered
whole shell has absolute bound O(log²(2V)), uniformly in y: this follows
also from the elementary sampling estimate below. Thus only O(1) such
shells are changed.

Define
  P_V(w)=∑_{1≤g≤4πV} exp(i g[w−log(g/V)]),
  K_V(s)=ψ(s/(2πV)) s^{-3/2} exp(i s log(s/V)), s>0, zero otherwise.
Use angular Fourier transform K̂(r)=∫ K(s)exp(−irs)ds. The shell is
  B_V(y)=∑_{g,u} a(g,u)ψ((g+u)/(2πV)) exp(−i(g+u)y)
        =δ/(2π) ∑_{j∈ℤ} P_V(w_j)^2 K̂_V(w_j+y),                         (1)
where a is from OddLogRMS, δ=1/(20V), w_j=jδ. To check it, expand P²
and apply Poisson summation to each exponential times K̂. The desired
frequency is g+u∈[0,8πV], and the replicas are spaced by 40πV, outside
supp K_V⊆[πV,4πV]. The phase s log(s/V) cancels the +s log V from
the two P factors. Thus the square is complex, not |P|².

In (1) keep only |w_j+L|≤10. The discarded sum is O_A(V^{−A}) for
every fixed A by nonstationary integration in the scaled variable s/V:
the derivative log(s/V)+1 ranges inside [2,4] on the support, while
|y−L|≤log 3. For all r the second derivative test gives |K̂_V(r)|≪1/V.
On any fixed-length interval I,
  ∑_{w_j∈I}|P_V(w_j)|² ≪ V² log²(2V).                                   (2)
Indeed on every unit interval ∫|P_V|²≪V log²(2V) by smooth majorization
and the ordinary unit zero counts. To pass to the samples use a Schwartz
reproducing kernel at bandwidth 4πV (Fourier transform 1 on [0,4πV]).
By Cauchy,
  |P_V(w)|² ≪ V∫(1+V|w−z|)^{-4}|P_V(z)|² dz.
The translated weights at the grid have bounded overlap; outside I
enlarged by 1, sum their tails against the same uniform unit-interval
bound. This proves (2) and the asserted uniform O(log²(2V)) bound.

Furthermore on every interval of length L one has
  ∑_{w_j∈I}|P_V(w_j)|² ≪ L V² log(2V).                                   (3)
To see this, bin the individual g into intervals of width 1/(4L).
By Montgomery's proved estimate OddLogRMS (3), the squared ℓ² norm of
the bin counts is O(V log(2V)) for V≤X/L². Smoothly majorizing the
length-L interval and summing the decaying inter-bin kernel gives
∫_I |P_V|²≪L V log(2V), uniformly under translation. Apply the same
reproducing argument on I and its translates. In particular in any
length-L interval there are O(L) grid nodes with
  |P_V(w_j)|>V√log(2V).                                                  (4)
No Lipschitz persistence loss is used.

## 2. Good nodes meet the ordinary dyadic RMS target
Separate the retained nodes in (1) into good (not (4)) and exceptional.
Let G_V(y) and E_V(y) denote the corresponding sums, and put G=∑G_V,
E=∑E_V. Both sums are finite. For **any** coefficients c_j in the retained
grid, Plancherel and ordinary Fourier-series orthogonality give
  ∫_ℝ |δ/(2π)∑_j c_j K̂_V(w_j+y)|² dy ≪ V^{-4} ∑_j |c_j|².                (5)
In fact the left side is δ²/(2π) times
∫|K_V(s)|² |∑ c_j exp(−ijδs)|² ds. Its support fits into one period
2π/δ and |K_V|²≪V^{-3}. Different V have bounded-overlap frequency
supports. By (2), (4), (5),
  ∫_ℝ |G(y)|² dy ≪ ∑_V V^{-4} V² log(2V)∑_{j retained}|P_V(w_j)|²
                   ≪ ∑_V log³(2V) ≪ L⁴.
The integer samples satisfy
  ∑_{X/2≤n≤3X} |G(log n)|²/n ≪ L⁴.                                      (6)
For instance G is band limited to |s|≤4πX/L²; reproduce as above at
bandwidth O(X) and sum the kernels, since log n have spacing ≫1/X.
This is a unit-length log window, not the length-L window of OddLogRMS.

It follows that
  ∑_{X/2≤n≤3X} |A(n)/n−2√(2π) Re(exp(3πi/4) E(log n))|²/n ≪ L⁴.         (7)
The remaining E involves only O(log(2V)) exceptional samples per V by
(2), and O(L) per V even across length-L windows by (3). A sufficient
condition for ordinary dyadic RMS is therefore
  ∑_V ∑_{j retained exceptional} |P_V(w_j)|⁴/V⁴ ≪ L⁴.                  (8)
This is not proved: (2) and the trivial sup bound give O(L⁵).
Also (6) is a mean bound; it does not say that only exceptional nodes
matter for a **pointwise** value. In particular K̂ sweeps a fixed-width
range of output log frequencies, not a window of width 1/V.

## 3. The actual phase on a microscopic interval
Write b_j=exp(w_j−1) and ω_{Vj}=V b_j. Uniform stationary phase in (1)
on the retained compact set gives
  K̂_V(w_j+y)=√(2π) exp(iπ/4) (Nω_{Vj})^{-1}
                   ψ(Nω_{Vj}/(2πV)) exp(−iNω_{Vj})+O(V^{-2}).
Indeed the saddle is s=Nω_{Vj}, with second derivative 1/s.
The error per shell after (2) is O(log²(2V)/V), summable.
Consequently, for fixed n∈[X,2X], integer |m|≤R≤X/L²,
  A(n+m)/(n+m) =
     −2 Re ∑_{V,j retained} C_{Vj}(n) exp(−i m ω_{Vj}) + O(L²),           (9)
  C_{Vj}(n)= δ P_V(w_j)² ψ(nω_{Vj}/(2πV)) exp(−inω_{Vj})/(nω_{Vj}).
Here δ and w_j are V-dependent. The slow amplitudes can be frozen at n
since their total change is O((R/X)∑_V log²(2V))=O(L). The signs in
(9) use exp(3πi/4)exp(iπ/4)=−1. Frequencies at each V in this expression
are ≍V/X with spacing ≍1/X where the amplitude is nonzero.

For a precise local sufficient test partition the ω axis into intervals
I_b=[b/R,(b+1)/R), R≥1. Let
  Q_b(n,R)=sup_{v∈I_b} |∑_{ω_{Vj}∈I_b, ω_{Vj}≤v} C_{Vj}(n)|.
Then
  (2R+1)^{-1}∑_{|m|≤R}|A(n+m)/(n+m)|² ≪ L⁴+∑_b Q_b(n,R)².              (10)
To check this, dominate the integer averaging by a nonnegative smooth
bump of m/R. The resulting normalized kernel and its first two derivatives
in R(ω−ω') decay as O((1+R|ω−ω'|)^{-3}) by Poisson summation (all active
frequencies are o(1), so the other 2π translates are harmless). On each
pair of bins summation by parts once in each variable, including endpoints,
therefore costs O(Q_b Q_{b'} (1+|b−b'|)^{-3}); sum this kernel.
In particular the additional estimate ∑ Q_b²≪B^{2−ε} L⁴ at the radii
of TruePersistence (5), for those radii ≤X/L², would rule out a peak
of height B via that persistence argument. One can choose the exponential
constant there small so this restriction holds for all relevant B: (1),
(2) give the a priori A(n)/n≪L³, hence B≪L.

This last criterion is not an unconditional pointwise achievement.
When R=O(L²), there are only O(1) active bins; for every V≪X/R
the whole active shell even lies in the first bin. Control of (4)
alone cannot imply the needed cumulative signed cancellation inside
that bin. The ordinary dyadic RMS reduction (7) and the micro test
(10) concern different levels of averaging.

