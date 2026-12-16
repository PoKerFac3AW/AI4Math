# Complementary integer resonance packets for the true zeta-zero pairs

Paper extension of MellinPairs.md, independent of any unproved pair-correlation assumption. Everything below concerns the RH reduction there. It does **not** bound the last exceptional packets.

The new point is that the two frequencies are not arbitrary and are not both log N. They come from **complementary positive integers X+Y=N**, rounded only after accounting for the gamma quotient. A large zero sum at one location need not hurt if it does not line up with the other sum at its complement.

## 1. Definition and unconditional-in-pair-correlation deletion

Keep precisely the middle range T,U of (R) in MellinPairs.md. The notation L=log N is unchanged; here use Z₀=N/L² for the frequency cap so that Y is free. Write M=ceil(√U), a=T/M, b=U/M. Divide [T,2T),[U,2U) into M half-open cells each, of lengths a,b, with respective centers c_i,d_j. In each cell pair define
 X_ij=floor(N c_i/(c_i+d_j)),     Y_ij=N−X_ij.
Then X_ij ≍ N and Y_ij ≍ NU/T, uniformly >1. Multiplicity is retained. Define the integer-phase score on a cell I:
 D(I,x)=sup_{s real} |sum_{γ in I,γ≤s} x^{iγ}|.

**Deletion rule.** With no auxiliary hypothesis, retain only cell pairs satisfying
 D(I_i,X_ij) D(J_j,Y_ij) > √T L.                                          (1)
Keeping the exact original terms B on those pairs, with the same m(T,U), signs and real part as in (R), changes S(N) by O(N L²). This rule can be applied after dropping the low-resonance whole rectangles of GammaResonances (C), or by itself. It is not asserted that any particular number of pairs fail (1).

Proof. For real t in I_i and u in J_j let s=t+u, and form the demodulated coefficient
 A(t,u)= T^{3/2} Γ(1/2+it)Γ(1/2+iu)/Γ(2+is)
              × exp(i[s log N−t log X_ij−u log Y_ij]) χ(s/Z₀).
Uniformly the function A(c_i+a z,d_j+b w) on |z|,|w|≤3/4 has bounded derivatives of all fixed orders. Indeed Stirling leaves, aside from a constant and uniformly smooth amplitudes, the phase
 Φ=t log t+u log u−s log s+s log N−t log X_ij−u log Y_ij.
At the center the two first derivatives are log((N c_i/(c_i+d_j))/X_ij) and log((N d_j/(c_i+d_j))/Y_ij), bounded respectively by O(1/N) and O(T/(NU)). After scaling, both are O(T/(N M)). Pure t derivatives of order k≥2 are O_k(U/T^k) by subtraction of the corresponding derivative at s; pure u derivatives are O_k(U^{1−k}). Mixed derivatives of total order k are O_k(T^{1−k}). In every case scaling gives O_k(U/M^k) or better, hence bounded. The central first derivative bounds then extend over the box. The gamma exponential factors cancel exactly in magnitude; the amplitude T^{3/2}s^(−3/2) and Stirling corrections are smooth on these scaled boxes (sectorial expansion with differentiated remainder). The cutoff derivatives are bounded because T≤Z₀. In particular the zeroth, separate first, and mixed first derivatives are bounded.

Twice applying partial summation in the normalized cell coordinates now gives, for the actual contribution B_ij to B(T,U;N),
 |B_ij| ≪ T^(−3/2) D(I_i,X_ij) D(J_j,Y_ij).                            (2)
There is no Taylor truncation error: only the derivatives of the **exact** multiplier were estimated. Dropped cells cost O(L/T) each. There are M²≤4U cells and sum_{U≤T dyadic} U/T≤2. Summing over the O(L) dyadic T proves the deletion at total cost O(L²) before multiplying by N.

## 2. A stronger optional score with a proved mean-square budget

For a cell I of length a put
 P(I,x)=sum_{l in Z}(1+|l|)^(−4)
         |sum_{γ in I} exp(iγ(log x+πl/(2a)))|.
Use b in place of a for J. Multiplying A in normalized coordinates by smooth cutoffs equal to 1 on [−1/2,1/2], supported in (−3/4,3/4), and expanding with period 4, the coefficients are bounded by C(1+|l|)^(−4)(1+|r|)^(−4) via integration by parts. Therefore (2) also holds with the two P scores. It holds for either mixed choice D,P or P,D as well: Fourier expand just the P coordinate and apply partial summation in the other, using the same derivative estimates with one extra derivative. Thus (1) may be strengthened by replacing both scores with R(I,x)=min(D(I,x),P(I,x)).

These localized scores satisfy
 sum_{i,j} R(I_i,X_ij)² ≪ a T log²(2T),
 sum_{i,j} R(J_j,Y_ij)² ≪ b U log²(2U).                                 (3)
For fixed i the log X_ij range has bounded length and spacing ≫ b/T ≍1/a: this is immediate before rounding by differentiating in d_j, and the rounding error O(1/N) is o(b/T). For fixed j the log Y_ij range has bounded length and spacing ≫ a/T ≍1/b: the unrounded derivative in c_i is −1/(c_i+d_j), and the rounding error O(T/(NU)) is o(a/T) since T≤N/L² and M≍√U. Both assertions survive translation by the Fourier shift for each fixed l.

For the first score use f(v)=sum_{γ in I_i} exp(i(γ−c_i)v). On any fixed-length interval its squared L² norm is O(log(2T) #I_i), where # counts zeros with multiplicity, by (3) of MellinPairs. For f' it is O(a² log(2T) #I_i). Averaging |f|² on disjoint intervals of length c/a about the sample points, plus the integral of 2|f f'| over their union, bounds the sum of sampled squares by O(a log(2T) #I_i). This is uniform in l; sum the Fourier weights by Cauchy, then sum in i. The second estimate follows in the same way. This proves (3) without assuming that a maximum of partial sums obeys a large sieve bound.

## 3. Precisely what is still needed

The two budgets (3) alone still give only O(√(U/T) log(2T)log(2U)) for each full rectangle and O(L³) in total by Cauchy. They do not imply a saving in the overlap. For instance a sufficient, not necessary, estimate is
 sum_{T,U} T^(−3/2) sum_{i,j passing (1) with R} R(I_i,X_ij) R(J_j,Y_ij) ≪ L².
What is actually necessary and sufficient under RH is the O(L²) bound on the real part of the remaining **signed** sum, with the factor m(T,U), by (R) and the proved deletions. This construction localizes the obstruction to complementary integer phases and does not replace it with a presumed random-phase law.

