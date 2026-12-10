# Lean 4 audit of v0.6

The local v0.6 proof culminates in `Eigencompatibility.main_theorem` for all `n ≥ 2` and `m ≥ 3`. It gives the common-kernel dimension and identifies the function fields of the symmetric-power and Hilbert image closures on the generic reduced locus. The [verification guide](../formal/README.md) names the declarations and gives the pinned build command.

The run numbers below document earlier commits on GitHub Actions. The local build uses Lean 4.19.0 and mathlib v4.19.0.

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

The diagonal grid supplies the witness for generic reconstruction. Later modules combine it with the homogeneous coefficient counts, the actual tensor rank, finite reduced fibers, and descent for constructible observations.

## Reproduction

```sh
cd formal
lake exe cache get
lake build
```

The default `ProofAudit` target checks the transitive axiom dependencies of the formalization. Its allowlist contains `propext`, `Quot.sound`, and `Classical.choice`.

## Historical dimension audit

The third stage introduced the concrete rank and chart modules. These runs record intermediate milestones.

- [Run 43](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48348025504), source commit `f60abe10b6ef1d2eacb0774794ebbf645564fbbb`: `Dimensions.lean` built successfully. `hom_finrank`, `tang_finrank_add`, `tangWedge_injective` and `gradKernel_finrank` have only the three standard axioms. This proves the general homogeneous coefficient dimension, the tangent dimension from the surjective dot map, and the gradient-wedge kernel dimension.
- [Run 38](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48346550323): the individual declarations `projectiveChart_injective`, `projectiveChart_range` and `chart_kernel_dimension` passed the axiom audit. The full file at that commit had a separate finite-basis elaboration issue.
- [Run 52](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48349039369): `DiagonalGeometry.lean` built successfully: every diagonal eigenpoint has a normalized unit-root-grid representative, and the diagonal chart Jacobian is nonsingular. These statements are for the actual diagonal field.

The local default target now also checks `ConcreteRank`, `ConcreteCharts`, and `RecoveryChart`. The geometric proof continues through `ConfigurationClosure`, `SymmetricClosure`, `HilbertClosure`, and `MainTheorem`.
