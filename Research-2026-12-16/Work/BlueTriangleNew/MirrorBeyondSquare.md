# Later cells beyond the frequency square

Paper theorem for the sharp integral of BlueMirrorAssembly. Take doubled
boxes g~G,u~U,v~V,a~Y, q=gu<q'=gv, g=(q,q'), D_lcm=g u v>X.
Put F=XY/(GU), P=GUV/X. For any fixed delta>0, the integral over
the boxes with
      Y>=U/2,   U^(3/2) X^delta <= F <= U²,
      F X >= U³ V X^delta                                      (1)
is O_delta(X^(1-eta)) for some eta>0. The proof allows the usual monomial
cuts (q,q',lcm) and smooth alpha shell. Example in exponent notation:
G=.40, U=.35, V=.37, Y=.35 gives F=.60 and P=X^.12 in ordinary
notation. Thus U>.30 in exponents, beyond the F>=U² approach, with
both q,q' well above the square root of X.

## Preliminary restriction

Set A=Y/U, lambda=U²/F>=1, kappa=delta/10. Here U is at least a
fixed power (U>=X^(2 delta)), u>1, and P>>1. We have
   lambda²/U <= X^(-2delta),
   lambda P/G <= X^(-delta),
   lambda A/G=U²/X << X^(-delta/2).
The last bound uses V>>U, F<=U² in (1) and, more sharply,
F<<X by the first numerator support, so U^4 << X^(2-delta).
In fact the same bound follows already from F<=U² and V>>U,
giving U²<<X^(1-delta).

Use the preliminary restriction of SharpMirrorTwoPhases section 1,
with r,k here corresponding to its s,f respectively. In detail, open
the second primitive indicator using r|g, k|v, rk|a' with coefficient
mu(r)mu(k). On r~R,k~K with RK>P X^kappa, do NOT restore the second
kernel yet. Write v=k b, a'=rk c. Then
    j=a b-r c u,     0<|j|<<P L³/K.
The zero case is impossible as (u,v)=1, (a,u)=1, u>1. Also c>0
by middle support and both narrow kernels. For fixed a,b,j the product
r u divides the positive integer a b-j, giving X^o(1) possibilities
for r,u,c. There are O(G/R) choices of g/r. Thus the absolute cost
in this block is at most
   X^(1+o(1))/(G V Y) * Y (V/K) (P/K) (G/R) K
    = X^(1+o(1)) P/(R K).
The prefactor follows from the two K kernels, Jacobian, W, b_q,b_q'.
This proves the power saving on the removed blocks.

On all remaining blocks restore the second kernel sum as in
MirrorDirectLater. This indeed gives EXACTLY its d,r,b,k opening:
the full residue sum on multiples of rk is (g/r)(v/k) 1_{(g/r)(v/k)|n},
so d=g/r, b=v/k, n=d m, b|m. In particular throughout we retain
                     R <= P X^kappa.
The d scale D of the earlier notes satisfies D R comparable to G,
and t=ru~T, T comparable to RU. Use l|b,t and the first frequency a/t,
second frequency a/(t/l) as in those notes. The large-sieve multiplier
is 1+R/(H l), with H=X/(GU²)=1/(lambda A).

## Complementary bounds

Write J=A l/R up to fixed dyadic constants. For J>X^kappa lambda
use (2),(3) of MirrorDirectLater. The squared cost relative to X^(2+o(1))
after summing d and a dyadic l block is
  << 1/(A²l²)+R/(A² H l³) = 1/(J²R²)+lambda/(J l²),
which saves X^(-kappa).

Now J<=X^kappa lambda. Use the short-repeat proof of MirrorDirectFirst
for arbitrary J, keeping the exact repetition factor of (4) in
MirrorFirstMean. In (5) of that note the precise bound is
  E² << X^o(1) [ 1/(D h) + TD/(X Y h²) + l/(Y h) + l/(T h) ].
Indeed the zero target there was already bounded with the extra 1/Y,
and the nonzero targets with k0=0 can cost O(Y+T) instead of O(T)
by the same divisor count, all other k0 using the harmonic sum. This
handles even Y much larger than T. Recall TD/(XY) is comparable to 1/F.
After factoring X^(1+o(1))/(hl), the remaining squared cost per h,l is
therefore at most a constant times
  [ 1/R² + 1/(R A l) + lambda (1+J)/l² ]
       * [ R/G + 1/F + l/Y + l/(RU) ].                        (2)

For clarity the R/G product is at most
 C [ 1/G + lambda R/G + lambda A/G ]
 << X^(-delta/2)+X^(kappa-delta).
The 1/F product is O(X^kappa lambda²/F). For l/Y use l=JR/A
in the first two terms, giving O(X^kappa lambda/Y); the last gives
O(X^kappa lambda²/Y). For l/(RU) use l/(RU)=J/Y in the first two
terms, and R,l>=1 in the last to obtain
 O(X^kappa (lambda/Y+lambda²/U)).
All are power savings by (1). Sum over h,l harmonically. Together with
the preliminary restriction and dyadic and harmonic costs this proves
(1). This estimate is for the reflected integral only, not a positive
Hermitian bound or a submission of the entire triangle.

