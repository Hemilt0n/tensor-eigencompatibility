# Lean 4 audit of v0.6

Status: **partial formal verification**. Lean 4.19.0 and mathlib v4.19.0.
Verified source commit: c5066610c8e26e13a397131835615e8cf61d9012.
[Successful GitHub Actions run 5](https://github.com/Hemilt0n/tensor-eigencompatibility/actions/runs/48331959130).

The build and the axiom audit completed successfully. The following named theorems were checked with only propext, Classical.choice, Quot.sound:
- root_sum_zero
- realize_balanced
- coupled_rank_add_kernel
- common_kernel_reduction
- scale_unique
- radial_tangential_zero

The first two rank theorems are about the abstract mean/tangential model. In particular common_kernel_reduction assumes equality of the actual joint map's range with the coupled model, and realize_balanced assumes the stated normalized partial-symmetry lift identities. These hypotheses have not yet been discharged for general concrete tensors in Lean. The gradient-kernel parity computation, identification of homogeneous polynomial dimensions with binomial coefficients, interpolation/reconstruction, and algebraic-geometric dimension/birationality argument also remain to be formalized. Do not cite this audit as a complete Lean proof of the manuscript's main theorem.

Build: cd formal; lake update; lake exe cache get; lake build; lake env lean Eigencompatibility.lean. The CI checks for sorryAx in the printed axiom dependencies. The previous failed builds exposed Lean elaboration/rewrite issues; the final successful build resolved those issues. They do not themselves refute the mathematical manuscript.

The original paper on main remains unchanged. The separate Python rank/interpolation checks are computational cross-checks, not substitutes for the general formalization.
