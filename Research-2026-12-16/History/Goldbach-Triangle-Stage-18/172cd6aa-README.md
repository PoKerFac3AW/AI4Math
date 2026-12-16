# Goldbach Centered Triangle / Stage 18
Independently checked paper proofs, not a new Lean theorem, a complete
proof, or a submission.

1. ChirpPulses: exact zero-spectrum sampling, and RMS at the target
   order on an ordinary interval X<=N<=2X *for the part after removal
   of the exceptional chirp samples*. Per height band the exceptional
   samples are sparse; their signed contribution is not yet bounded.
   This is stronger localization of the missing ordinary RMS, not
   an ordinary RMS estimate for the whole sum.
2. LocalDeterminant: an equivalent common-grid certificate using an
   oriented signed determinant of actual prime discrepancies on
   sibling windows. Its expectation gives the appropriate odd tapered
   window; bounded short endpoint corrections are explicit. Finding
   even one good common origin per N, with the stated simultaneous
   conditions, remains open. The updated SingleEndpoint in this
   subarchive fixes the wording for the weighted odd kernel.
3. SwitchedPrimeCollision: independent arithmetic comparison, exact
   random-density rewriting and removal of all but the stated
   intermediate prime collision in the specified second-convolution
   subregion (both m=1 and m=2 treated). This is not a removal of the
   arithmetic complement. Do not add it to an older density split.

Earlier bundles contain dependencies and the corresponding RH input.
