# Summing both cofactor directions: a uniform signed large-gcd saving

Paper proof under ordinary RH. Supplement to CrossDilation.md, with the
same notation and smooth frequency shell. In (2) of that note one can
remove D/G entirely. Indeed, for each fixed epsilon>0,
   |C_G| << K^(1+epsilon) [sqrt(M/G)+1/sqrt M].                            (7)
The same estimate holds when both variables d,e are restricted to
(d,P)=(e,P)=1, OR with the single restriction gcd(d,e,P)=1, for
any integer 1<=P<=G0. By subtraction it holds on the complementary
masks too. Thus for every fixed nu>0, all smooth dyadic pieces with
G>=V K^nu together have a power saving at K, since M>>K^delta.
The finitely many dyadic endpoint transition profiles must remain
smooth. In the numerical example of CrossDilation, nu=.001 removes
all such G>=K^.009 up to D=8K^.909, not just the uppermost portion.
No statement for gcd below this cutoff or for the whole triangle
follows. The important changes are not taking absolute values in the
two cofactor directions and keeping the simultaneous signs of the
ordinates.

## 1. The joint sum that the two saddles leave

By §4 there it suffices for every gamma,gamma' in the indicated
positive range, t=-(gamma+gamma'), to bound
  Q=sum_{A,B,g>=1,(A,B)=1}
      A^(-1/2+i gamma) B^(-1/2+i gamma') g^(-1-it)
      chi(Ag/D)chi(Bg/D) W(g/G) z_(Ag) z_(Bg)
   << K^epsilon (G^(-1/2)+1/M).                                          (8)
In Q optional restrictions are imposed as in (7) on d=Ag,e=Bg.
We have temporarily included A=B=1, the only equal case by coprimality.
It satisfies (8) separately: use §3 of CrossDilation with the new
line Re s=1/2+eta instead of 3/4 (eta>0 fixed arbitrarily small);
the unexceptional Euler error becomes O_eta(p^(-1-2eta)) for eta<1/4.
For p|P and A=B=1 either mask just forces p not to divide g, so its
local contribution is bounded as before. W0(x)=W(x)chi(Gx/D)^2 has
bounded seminorms, since G<=2D. Subtracting this case is legitimate.

## 2. Euler factorization for all three integer variables

Keep the two truncated Perron variables v,w, Re v=Re w=c=1/log K,
and F_n of §3. In addition to the g variable s introduce u,u' for A,B.
The absolutely convergent series starting at real parts 1+c is
   Z3=sum_{(A,B)=1,g>=1} A^(-u) B^(-u') g^(-s) F_(Ag)(v) F_(Bg)(w).
For each prime write U=p^(-u)/(1-p^(-u)), U'=p^(-u')/(1-p^(-u')),
S=p^(-s)/(1-p^(-s)). Use A_v=A_p(v), B_v=B_p(v), and likewise for w.
The local factor is exactly
   A_v A_w + U B_v A_w + U' A_v B_w + S (1+U+U') B_v B_w.
Indeed when p divides g both factors are of B type, and p cannot
divide both A and B. When p|P with the first mask keep only A_v A_w;
with the second mask remove only the S term. It follows that
 Z3 = zeta(sigma+v) zeta(sigma+w)
       [zeta(s)zeta(s+v+w)/(zeta(s+v)zeta(s+w))]
       [zeta(u)/zeta(u+v)] [zeta(u')/zeta(u'+w)] E3.
The linear terms in each of p^(-u), p^(-u'), p^(-s) agree precisely,
including the factors p^(-v),p^(-w). For Re s,Re u,Re u'>=1/2+eta,
0<eta<1/4, the unexceptional factors of E3 are 1+O_eta(p^(-1-2eta)).
This follows by expanding all three geometric series; the mixed
products have real exponent at least 1+2eta. The p|P factors are each
bounded by an absolute constant there, costing K^o(1). No division by
a local F factor is used. RH gives subpower bounds for the remaining
zeta functions and reciprocals as in §3, now at distance eta from the
critical line; in the three-circles proof use outer radius 1.5-eta/4,
intermediate 1.5-eta/2 and target 1.5-eta. Standard pole factors
are treated explicitly below.

## 3. The simultaneous Mellin inversion and the height shift

As in §3 we may replace z by the two truncated Perron integrals first:
the sum over the original finite support is polynomially bounded and
the earlier O(K^(-40)) error is more than sufficient. Write
   u=1/2+alpha-i gamma,    u'=1/2+beta-i gamma'.
Initially take Re alpha=Re beta=1/2+c, Re s=1+c.
Apart from the two Perron factors, the joint inverse Mellin integral
has integrand
  chitilde(alpha) chitilde(beta) (D/G)^(alpha+beta)
  Wtilde(s-1-it-alpha-beta) G^(s-1-it) Z3.                               (9)
This follows by Mellin inversion in A,B and then in g, or by using
the two variables Ag/D,Bg/D together with g/G. The transforms of
chi decay to every order on fixed closed sub-strips of Re alpha>0
(integrate by parts once to reach the compact support of chi').
The transform of W is entire and rapidly decreasing on vertical strips.
Their product in (9) thus controls Im alpha, Im beta and
Im s-t-Im alpha-Im beta simultaneously.

Move alpha and beta successively to real part eta while keeping s
on its initial line. Their only crossed poles are respectively
1/2+i gamma and 1/2+i gamma' from zeta(u),zeta(u'). They have negligible
residues because the corresponding chitilde arguments have imaginary
parts of size M, greater than a fixed power of K. All other factors
cost at most a polynomial before that rapid decay, including the two
Perron integrations. No pole of chitilde at zero is crossed.
Now move Re s to 1/2+eta. Away from the extracted poles the zeta
bounds are uniform up to arbitrary small powers of K and polynomial
growth in the three rapidly decaying directions; use c^{-1} for
distance to the pole on the initial lines. The residues are precisely
the ones described in §3, at s=1 and s=1-v-w. Horizontal edges vanish
by the transform bounds, shifting one variable at a time. The new
line costs
   << K^epsilon (D/G)^(2eta) G^(-1/2+eta),
before rechoosing epsilon and eta. At s=1, the product of the three
transforms decays to every order in t, since at least one of their
three imaginary arguments is large. At s=1-v-w, first integrate the
two alpha,beta heights in absolute value: the result is bounded by
a constant times (1+|t+Im v+Im w|)^(-4), times the already allowed
small powers and (D/G)^(2eta). This is the convolution of three rapidly
decaying functions and requires no separation of the zeros. The double
Perron integration now gives the factor 1/M by the explicit split in
§3. Since D<=K and G<=2D, choosing eta sufficiently small and then
decreasing all intermediate epsilons proves (8).

Finally insert (8) in the double-zero expansion of §4. Its shell integral
costs M^(-3/2) and its number of pairs O(M^2 log^2(2M)), proving (7).
The simultaneous shift would not remove the D/G loss if one first
took absolute values in A,B. The power-saving 1/M in (8) would also
be lost for opposite signs because the total ordinate could be small.

