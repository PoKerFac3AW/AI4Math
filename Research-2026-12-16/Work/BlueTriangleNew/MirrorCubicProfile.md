# An l^3 budget for sharp mirror shells and a quartic moving edge

Paper consequence under ordinary RH of SharpMirrorCubicSquare
(SCS), SharpMirrorEntireSquare (SES) and their cited inputs.
It concerns the original two terms of BlueMirrorAssembly (1),
NOT an arbitrary signed lcm submatrix. Let L=log(2X), J=log L.
Use the same dyadic frequencies T and sharp denominators.

Choose individually on the shells T>=X^.86 numbers
       0 <= d_T <= 1/(1000 J),     sum_T d_T^3 <= C.             (1)
On each such shell remove all terms with
                  max(q,q') <= T^(4/7+d_T).                    (2)
The sum of absolute values of the removed shell integrals is
O_C(X L^2), for both the mixed and the large-large terms and
either lcm convention of SES. The same holds for arbitrary
smaller upper cutoffs in (2). No coprimality projection.
The omission of smaller T concerns only this stated window.

One direct application: for ANY fixed K>0 we can remove the
entire rectangle
       T>=X^(7/8-K L^(-1/4)),   max(q,q')<=X^(.5+K L^(-1/4)).    (3)
Indeed put d_T=max(0,(.5+K L^(-1/4)) log X/log T - 4/7) on the
required shells, zero otherwise. This is O_K(L^(-1/4)) and
nonzero on only O_K(L^(3/4)) shells. The desired cutoff need not
be extended on the other shells. This improves the cubic width
for this specific edge in both coordinates; it is NOT a uniform
quartic extension on all shells. In particular it is compatible
with a possible residual two-prime signal in BlueHarperQuarticSignal.
More generally, any M preselected shells can receive an exponent
increment min(1/(1000J), K M^(-1/3)) each. The conclusion is a
simultaneous sum over these shells, not a bound on their pointwise
Fourier values.

## Proof of the budget

Repeat the positive, unprojected estimate of SCS with
       h=max(L^(-1/3),d_T),  theta=4/7+h,
       z=100h, b=1/7+3h, c=2/7-4h.
Write D_h=1+L h^3. The required cost in squared norm in each
shell is now O(X L D_h), not O(X L). Here are the uniformities.

* In SCS section 1 the large-marked-mass vector and the lower
  vector still cost O(X L). Indeed h tends to zero, h log T
  is at least a fixed multiple of L^(2/3), the separating margin
  in exponents is still >>h, and all logarithmic losses are
  absorbed. The physical-axis error with q<=T^.58 and rough
  part >=T^(4/7-h-z)>T^.50 retains fixed slack. The single
  narrow-prime charge in SCS (1) now costs
               (1+z L)(h+1/L)^2 << D_h.
  VHW is linear in this H0 charge for the squared norm.
* In SCS section 2 the constant component has the same charge;
  the x=1 branch has bounded charge. The original rough-prime
  frequency axis is controlled since
            J^2 (1+z L)(h+1/L) << L
  by h<=1/(1000J). For the axes of the removed errors, use
  the same SCS Gram estimate, paying O(X L D_h). Subtraction
  is inside the two axis norms; no restricted signed quadratic
  form is deleted by positivity.
* The fixed initial rough cutoff in SCS section 3 is unchanged.
  The exceptional products s,t/s cost O(D_h) by the same
  reciprocal-mass calculation. In the later de-sieving step
  the moving u=1/J still satisfies z<=u/10. All de-sieving
  errors with L^(-30) savings retain more than enough room;
  for these one can pay the full x mass O(L) and O(L)
  doubled intervals. The extra divisor exponent O(1/log J)
  is used only on the branch with fixed slack. In SCS section
  4 all fixed-gap and multiplicity arguments remain uniform:
  b+z=1/7+o(1), theta=4/7+o(1), and the losses on the selected
  branch are polynomial in L against exp(-c_1 h log T).
  A bounded number of vector additions thus proves the claimed
  squared norm simultaneously for each whole sharp interval
  below T^theta.

Finally apply SES section 2 in each shell, splitting the sharp
cutoff at Q=sqrt(X L). Cauchy pays O(X L D_h) per shell before
the diagonal and lcm corrections. Their summed bound is
unchanged: the only variable dependence used in SES is that
each endpoint is a fixed sharp cut once the shell is fixed.
In the shallow mixed exceptional boxes at fixed G,U,A there
are only O(1) intersecting shells, not a variation norm in
the sequence of cutoffs. Absolute estimates use bounded overlap
after dropping cuts, and arbitrary logarithmic savings allow
separate summation. Thus the corrections cost O(X L^2).
Since sum_T D_h << L + L sum_T d_T^3, this proves (1)-(2).

