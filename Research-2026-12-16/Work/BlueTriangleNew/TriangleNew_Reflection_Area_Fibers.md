# Exact reflection area fibers and the missing transition

Paper-level. No bound for the full signed area or the remaining additive wall is established.

Let J be a finite reflection-invariant subset of {1,...,N-1}; extend f by zero off J. Define
D(J)=sum_{x<y in J} [f(x) f(N-y)-f(y) f(N-x)].
For every summand put h=y-x>0 and d=x+y-N. The two product nodes are t_-=x(N-y), t_+=y(N-x). Their additive sums are N-h,N+h, and
t_+-t_-=Nh, (N-h)^2-4t_-=(N+h)^2-4t_+=d².
Thus the signed area is a transfer between distinct multiplicative nodes at exact displacement Nh within an identical integer discriminant label. This is an exact hard reflection, not a nearby-frequency or real-domain approximation. Equivalent fixed-discriminant formulation: set C_d=(N+d)/2 and h_d(t)=f(t)f(t-d). Then
D(J)=sum_d [ sum_{t<C_d} h_d(t)-sum_{t>C_d} h_d(t) ] .
Indeed x+y=N+d, so f(x)f(N-y)=h_d(x), and the second term is h_d(y). The equality seam does not enter. The required object is an asymmetry of fixed-shift products about their exact moving midpoints, not conventional unweighted-in-location shift correlations. For primes dividing N the product nodes already share all congruence obstructions, because t_+ ≡ t_- mod N; this does not control primality away from that local data.

## What the four-generator jet sees, and what it misses
For raw f(p)=log p on primes, outside the midpoint axes 2x=N or 2y=N and the seam d=0, the four labels x,y,N-x,N-y are distinct. When both product channels are supported on primes, they belong to one squarefree four-generator node, and the exact term is nonpositive: y>x and N-x>N-y, so log y log(N-x) >= log x log(N-y). If only one channel is supported, there is no four-generator jet involving all four prime labels; these one-sided channels supply either sign. Adding the uniform background produces further linear terms. Thus a sign theorem on the simultaneous four-prime configurations alone cannot prove a sign bound on the full area.

For example, no operation keeping the two prime labels of a positive channel fixed can switch it to a negative hard channel: the same pair would have to satisfy both sum<N and sum>N. A useful transfer must compare distributions of distinct pairs, or exploit a true arithmetic identity between different nodes, not just redo the complement switch inside one four-generator node.

## Selective impossibility from the prior AP/Selberg fixture
For the FULL interval and a centered array f=w-1, write A_f=sum_{x<N}f(x), S_f(N)=sum_{x+y<=N}f(x)f(y), and G_f(N)=sum_{x+y=N}f(x)f(y). Partitioning all ordered pairs by their position relative to x+y=N gives the exact identity
D=2 S_f(N)-G_f(N)-A_f².
Use the sparse, actual-prime-support AP+Selberg fixture of TriangleNew_Selberg_AP_Polarization.md with its sharper log^(5/2) version, unchanged higher prime powers, and change the adaptive sign choice to target S_current(N_j)-S_Lambda(N_j) instead of S_current(N_j) at each stage. Subtracting the constant true value leaves the same nonzero second finite difference in stages 1,2,3; the proof of a selected variation of order >=N_j log^(5/2)N_j is therefore unchanged. All completed perturb stages sum to zero and finish before N_j-1, and all future stages are absent there, so A_f(N_j-1)=A_true(N_j-1) exactly. The diagonal G variation is O(N_j log N_j) by Cauchy, since weights differ by o(1) only on genuine primes and higher powers remain unchanged. Consequently the signed area changes by at least order N_j log^(5/2)N_j at those endpoints, while preserving the original fixture's AP prefix bounds, all short-window Selberg estimates, and fixed-character meromorphic singularities. In particular no generic O(N log²N) stability of full area can follow from those relaxed data even when the exact endpoint sum is imposed. This fixture does not preserve exact numerical von Mangoldt weights and is not a counterexample for them.


## Independent two-column supports (general hard J)
Do not set f to zero outside J before evaluating the reflected argument. Instead define u(t)=1_J(t)f(t), v(t)=1_J(t)f(N-t), as two independently restricted records. For arbitrary J, including J wholly below N/2, define h_d(t)=u(t)v(N+d-t)=1_J(t)1_J(N+d-t)f(t)f(t-d). The exact unrestricted-support formula is
D(J)=sum_d sum_t sgn(N+d-2t) h_d(t).
This follows directly from the signed pair kernel sgn(y-x)u(x)v(y), and the seam contributes zero. The previous formula with h_d=f(t)f(t-d) and f zero off J is valid only when J is reflection invariant; the two-column formula supersedes it for all other J. The jet identification of the individual channels and their product/discriminant relation are unchanged by this correction. The earlier perturbation result remains stated only on the FULL interval; it is not automatically transferrable to a narrow one-sided moving window.

