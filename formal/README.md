# Lean 4 proof audit of manuscript v0.6

Pinned to Lean 4 / mathlib v4.19.0. This is a staged formalization, not yet a claimed proof of the full main theorem.

The source implements:
- zero-sum mode parametrization and explicit realization from normalized column lifts;
- the exact kernel and rank-nullity reduction of the mean/tangential model;
- uniqueness of relative projective scales;
- the polynomial radial/tangential intersection and the nontrivial root-of-unity sum.

The tensor-to-polynomial identification, homogeneous coefficient-space dimensions, even/odd radial-gradient kernel, and interpolation/birational geometry remain separate proof obligations until explicitly formalized. No placeholder axioms are introduced. Compiler status must be read from the CI result; do not infer success merely from the existence of this source.

Run:
```sh
cd formal
lake update
lake exe cache get
lake build
```
