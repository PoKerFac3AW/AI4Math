# The radial odd form as signed winding: a deterministic multiscale certificate

Paper theorem under ordinary RH via RadialWindowCollapse.md. All geometric
steps below are deterministic. They apply at each K, to the actual
centered measure, not to a phase model. The estimate for large coherent
components still remains open.

Use its dMcal supported in [Z,2K], Z=K/L^2, L=1+log K, and put a=L^2.
In particular ||Mcal||_TV << K and m=Mcal(R)<<sqrt K. Write D for the
original centered ordered triangle or for the odd radial term at the end
of that note. Both differ from the sharp Mcal simplex mass by O(K a).
We give an integer certificate uniform in the origin and rotation of
the new planar grid. This grid is in cumulative-error space, not a
partition of the additive center or Fourier frequencies.

## 1. The oriented path

Trace the cumulative pair
  X(t)=Mcal((-infinity,t]),   Y(t)=Mcal([K-t,infinity))
from t=-K-1 to 2K+1, with the simultaneous jumps filled by straight
segments, then close (m,m) to (0,0) by a straight chord. Write Gamma
for the resulting rectifiable path; its length P is O(K).
Its signed area A=integral X dY satisfies
  A = integral (1_{x+y<K} + (1/2)1_{x+y=K}) dMcal(x)dMcal(y) - m^2/2.      (1)
Indeed an atom of dY at t contributes the midpoint of the two X
values times the atom. The continuous part gives the ordinary
Stieltjes integral, and the last chord contributes -m^2/2. Equality
pairs have absolute mass O(K L) by Chebyshev and the pointwise atom
bound; m^2=O(K). Thus D=A+O(K a), including the original edge convention.
This evaluates an oriented integral and never replaces it by unsigned
area.

## 2. A whole-form cancellation and an integer representative

Every bounded smooth b-periodic planar multiplier f with average zero
on its square fundamental domain satisfies
  |integral f(z) wind_Gamma(z) dz| <= C b P ||f||_infty.                  (2)
This holds at any rotation and translation. In axes along the periods
write g(y)=avg_x f(x,y). Take Q(x,y)=integral_0^x (f(v,y)-g(y))dv
and B(y)=-integral_0^y g(v)dv. Then Q,B are bounded by 2b||f||_infty
by periodicity and d(B dx+Q dy)=f dx dy. Green's formula with winding
gives (2); one may also deduce it by polygonal approximation. For
clarity the measure form follows directly by filling a Lipschitz
parametrization Gamma(t) by the cone z(r,t)=r Gamma(t), 0<=r,t<=1.
The change-of-variables formula with signed Jacobian counts degree,
equal to winding off the boundary; Stokes gives the stated line integral.
Thus an arbitrary entire mean-zero periodic pattern of period O(a)
costs only the target error. This deduction by itself does not control
the constant component.

A finite version avoiding any degree theory is as follows. For every
oriented orthonormal frame and every lattice translate with mesh a,
there exists a closed nearest-neighbor lattice walk of at most C K/a
edges with signed cell windings W(i,j) (integers with finite support)
such that
   D = a^2 sum_{i,j} W(i,j) + O(K a),
   sum_{i,j} (|W(i+1,j)-W(i,j)|+|W(i,j+1)-W(i,j)|) <= C K/a.               (3)
Construct it by sampling Gamma at increments of arc length a,
including both ends, rounding each point to a nearest lattice vertex
with consistent ties, and joining consecutive rounded vertices by
horizontal then vertical steps. Every subpath and its surrogate,
with their two connectors, form a loop of diameter O(a) and length
O(a). Its area is O(a^2) by subtracting a constant from the first
coordinate in integral X dY. Summing cancels the connectors and costs
O(P a+a^2). This argument requires no bound on how often the original
path grazes a lattice line. For the walk, windings can equivalently be
defined by counting signed vertical crossings of a ray to the right
from each cell center, upward positive. Their difference across an
edge equals the signed traversal count, by conservation at vertices;
hence the variation estimate. Summing crossings gives the area in
mesh units since vertical crossings in each horizontal row sum to zero.
This proves (3) entirely by finite geometry once the path is sampled.

## 3. Thin loops and incoherent patches cannot carry a peak

At integer levels k>=1 consider the two cell sets W>=k and W<=-k,
and split both into nearest-neighbor connected components. Denote
their areas (cell counts) by S_C and their perimeter edge counts by P_C.
Summing absolute jumps edge by edge gives exactly
   sum_C P_C = TV(W),   sum W = sum_positive S_C - sum_negative S_C.
For ANY chosen collection with S_C<=r P_C the entire unsigned
contribution is <=r TV(W). In particular, uniformly bounded area/perimeter
components may all be removed at a cost O(K a) in (3), even if there
are many nested levels. Thin components are included: a horizontal
span at most r has area at most r times the number of occupied rows,
and each occupied row contributes at least two boundary edges.
Small connected pieces need not be selected independently of the data.

There is also a simultaneous coherence conclusion. For a dyadic integer
R>=1 let
  O_R(i)=average_{|h|_infty<=R} |W(i+h)-W(i)|,    i in Z^2.
Translation and telescoping along coordinate paths imply
  sum_i O_R(i) <= 2R TV(W).
Fix 0<eps<1/2. For all dyadic R<=r together, the total |W|-mass of
cells failing O_R(i)<=eps |W(i)| at least once is at most
  (4r/eps) TV(W).                                                         (4)
This follows by summing the preceding inequality geometrically. No
loss proportional to the number of scales and no averaging over the
choice of planar grid occur.

Consequently if |D|>=B K a with B sufficiently large, choose
r=c eps B with a sufficiently small fixed c. In EVERY such planar
grid, cells of sign sgn D obeying all these coherence tests carry
at least c' B K/a winding mass. At each such cell and each tested
radius, all but a 2eps fraction of the square have the same sign
and magnitude >=|W(i)|/2 by Markov. Separately, favorable-sign level
components with S_C>r P_C carry at least c' B K/a layer mass. These
statements follow from (3)-(4) by subtracting the discarded unsigned
mass from the favorable part. The same cells need not certify both
assertions. This is an actual signed multiscale obstruction in the
plane of the two reflected prime errors; the existence or exclusion
of those large coherent winding regions is not settled by (3).

