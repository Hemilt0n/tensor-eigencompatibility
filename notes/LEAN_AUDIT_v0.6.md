# Lean 4 audit of v0.6

Lean 4.19.0, mathlib v4.19.0. Status: partial formal verification of the manuscript, now including the concrete polynomial and tensor realization arguments.

## Verified milestones

- [Run 5](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48331959130), source commit `c5066610c8e26e13a397131835615e8cf61d9012`: abstract zero-sum model, rank-nullity reduction, projective scale uniqueness, radial/tangential disjointness and root-of-unity sum.
- [Run 13](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48338485824): the concrete polynomial proof step passed. This includes `wedge_radial`, `radial_gradient_classification`, `radial_gradient_odd`, `radial_gradient_even`, `diagonal_grid_reconstruction`.
- [Run 16](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48339390321): the concrete polynomial proof step passed, including `radialGradientSpace_finrank_odd`, `radialGradientSpace_finrank_even` and `diagonal_grid_reconstruction_complex`.
- [Run 22](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48341229961), source commit `a24e712f3488548d53dc5403bbde3a2a1b6ab1b5`: abstract, concrete polynomial and concrete tensor proof steps all passed. The concrete tensor module includes `actual_dot`, `actual_derivative`, `actual_permute`, `diagonal_surjective`, `actual_mean_lift`, `first_mode_surjective`, `partial_symmetric_lift`, `normalized_tangent_lift` and `actual_compatible_realization`. In the Fourier step, the axiom reports for `actual_fourier_synthesis` and `recover_fourier_coefficients` also contained only the three standard axioms; the complete step failed at the separate concrete common-kernel lemma. See later runs for repairs and parity corollaries.

All the named verified declarations above depend only on `propext`, `Classical.choice`, and `Quot.sound`. A failed workflow is not a successful whole-project build, even if some individual declarations are verified independently.

- [Run 26](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48342467873), source commit `3e509ae26f7406987c112552b926e993b93e9a92`: all four proof stages (abstract, concrete polynomial, concrete tensor, and concrete Fourier/common kernel) completed successfully, including the axiom audits. This verifies `actual_common_kernel_radial`, `actual_common_kernel_odd` and `actual_common_kernel_even` together with Fourier synthesis/recovery and the complex interpolation theorem. The cache/cleanup stages are not mathematical proof steps.

## Scope

- `formal/Eigencompatibility.lean`: abstract linear-algebra reduction.
- `formal/AlgebraicKernel.lean`: polynomial wedge kernel, radial-gradient classification and parity dimensions, and diagonal unit-root grid reconstruction. The grid proof uses mathlib's combinatorial Nullstellensatz (not an unproved interpolation assumption).
- `formal/ConcreteContractions.lean`: actual coefficient tensors indexed by ordered words, contraction and permutation identities, and explicit realizations.
- `formal/ConcreteFourier.lean`: synthesis and recovery of independent cyclic characters and concrete common-kernel classification.

The diagonal-grid theorem is the concrete witness used in the generic reconstruction argument, not a formalization of the Zariski-open or birational argument itself. The binomial dimension counts for homogeneous coefficient spaces and their assembly with the concrete rank-nullity statement remain separate formalization tasks. Thus this is **not yet an end-to-end Lean proof of the manuscript's main dimension theorem**.

## Reproduction

```sh
cd formal
lake update
lake exe cache get
lake build ConcreteFourier
lake env lean Eigencompatibility.lean
lake env lean AlgebraicKernel.lean
lake env lean ConcreteContractions.lean
lake env lean ConcreteFourier.lean
```

The workflow checks for `sorryAx` in the printed axiom dependencies and for declarations using `sorry`. No proof placeholders or custom axioms were intentionally introduced. The separate Python rank/interpolation checks are computational cross-checks, not substitutes for a general proof. The manuscript on main has not been changed.

## Third-stage dimension audit (in progress)

The source branch now contains the additional concrete rank and chart modules.
The following milestones have been verified in actual CI logs, not inferred from source:

- [Run 43](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48348025504), source commit `f60abe10b6ef1d2eacb0774794ebbf645564fbbb`: `Dimensions.lean` built successfully. `hom_finrank`, `tang_finrank_add`, `tangWedge_injective` and `gradKernel_finrank` have only the three standard axioms. This proves the general homogeneous coefficient dimension, the tangent dimension from the surjective dot map, and the gradient-wedge kernel dimension.
- [Run 38](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48346550323): the individual declarations `projectiveChart_injective`, `projectiveChart_range` and `chart_kernel_dimension` passed the axiom audit. The full file at that commit had a separate finite-basis elaboration issue.
- [Run 52](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48349039369): `DiagonalGeometry.lean` built successfully: every diagonal eigenpoint has a normalized unit-root-grid representative, and the diagonal chart Jacobian is nonsingular. These statements are for the actual diagonal field.

The newly written `ConcreteRank.lean` connects the actual maps to the abstract rank theorem. `ConcreteCharts.lean` constructs a common-form functional by evaluation at an isotropic complex point. `RecoveryChart.lean` implements the polynomial determinant certificate and rational recovery for a normalized polynomial evaluation matrix. Their final compilation status must be checked against the latest CI logs. A proof file or a pending CI run is not itself a formal proof.

The Zariski-dense-open transfer, construction of the generic configuration map, and dimension/birationality of the actual symmetric-power/Hilbert model are not yet fully formalized. A coordinate-chart parameter count and a diagonal recovery witness alone are insufficient for that conclusion.
