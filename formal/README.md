# Lean verification of manuscript v0.6

[`Eigencompatibility.main_theorem`](MainTheorem.lean) proves the v0.6 main theorem over
ℂ for every vector dimension `n ≥ 2` and tensor order `m ≥ 3`. Write
`R = choose(n+m−1,m) + (m−1)² choose(n+m−2,m)` and let `e` be one for even order and
zero for odd order. The common kernel has dimension `nᵐ − R + e`. The symmetric-power
and Hilbert image closures are irreducible on their generic charts and have isomorphic
function fields, purely transcendental over ℂ of degree `R − e − 1`.

The proof uses affine charts meeting the generic projective configurations. It expresses
dimension as the transcendence degree of the function field of an irreducible variety.
The Hilbert coordinates record multiplication by each coordinate function in a power
basis of the quotient by the dehomogenized wedge ideal.

## Reproduce the verification

```sh
cd formal
lake exe cache get
lake build
```

The toolchain and manifest pin Lean 4.19.0 and mathlib v4.19.0. The default target
imports every proof module. `ProofAudit.lean` traverses the kernel's
axiom dependencies for declarations in the `Eigencompatibility` namespace, including
their dependencies in mathlib. The permitted axioms are `propext`, `Classical.choice`
and `Quot.sound`.

## Main declarations

| Result | Module and declaration |
| --- | --- |
| Independent Fourier realization by actual tensors | `ConcreteFourier.lean`, `Concrete.actual_fourier_synthesis` |
| Dimension of the common wedge kernel | `ConcreteRank.lean`, `Dimensions.common_kernel_dimension` |
| Linear compatibility modulo the quadratic form and decomposition into a gradient block and independent tangential components | `LinearCompatibility.lean`, `Dimensions.linear_compatibility` and `Dimensions.coefficientDecomposition` |
| Coordinates on the normalized projective coefficient image | `ConcreteCharts.lean`, `Dimensions.actualChartCoordinates` |
| Polynomial coordinate ring of the normalized tuples, with transcendence degree `R − e − 1` | `CoefficientCoordinateRing.lean`, `Dimensions.normalizedCoordinateRingEquiv` and `Dimensions.normalizedCoordinateRing_trdeg` |
| Number of distinct diagonal projective eigenpoints, and their one-dimensional evaluation kernel | `EigenpointRecovery.lean`, `EigenpointRecovery.diagonal_eigenpoints_card` and `EigenpointRecovery.diagonal_kernel_iff` |
| A polynomial denominator equal to one at the diagonal configuration, and rational recovery from point representatives | `EigenpointRecovery.lean`, `EigenpointRecovery.diagonal_certificate` and `EigenpointRecovery.recover_from_eigenpoints` |
| Recovery by inverting a matrix of symmetric polynomial moments of the unordered points in a common affine chart, with a diagonal witness | `UnorderedRecovery.lean`, `EigenpointRecovery.unordered_diagonal_chart` and `EigenpointRecovery.recover_unordered` |
| A nonzero polynomial in tensor entries ensuring simultaneous recovery in every mode | `TensorReconstruction.lean`, `EigenpointRecovery.generic_tensor_recovery` |
| Equality of generic configuration fibers and joint projective coefficient fibers | `TensorReconstruction.lean`, `EigenpointRecovery.generic_configuration_fibers` |
| Splitting of the affine fixed-point algebra and absence of basepoints | `FiniteEigenalgebra.lean`, `FiniteEigenalgebra.generic_split_fixed_algebra` and `FiniteEigenalgebra.generic_basepoint_free` |
| Generic projective degree and reducedness of the wedge ideals in every affine chart and every mode | `EigenpointScheme.lean`, `EigenpointScheme.generic_tensor_eigenschemes` |
| A symmetric-moment inverse valid on complete generic configurations of actual tensors | `ConfigurationFamily.lean`, `ConfigurationFamily.generic_tensor_moment_chart` |
| Descent of polynomial observations from constructible fibers to generated function fields in characteristic zero | `FunctionFieldDescent.lean`, `FunctionFieldDescent.observation_descent` |
| Function field of the image closure in finite Chow coordinates | `ConfigurationClosure.lean`, `ConfigurationFamily.chow_rationality_dimension` |
| Image ideal in the invariant ring for independent permutations in each mode | `SymmetricClosure.lean`, `ConfigurationFamily.symmetric_coefficient_birational` |
| Power basis of the actual wedge quotient and its multiplication matrices | `HilbertCoordinates.lean`, `HilbertCoordinates.power_basis_chart` and `HilbertCoordinates.represents_iff_hilbertPoint` |
| Matrix equations characterizing ideals on the Hilbert chart over any commutative base ring | `HilbertPowerChart.lean`, `HilbertCoordinates.power_chart_equations` |
| Rationality and transcendence degree of the Hilbert image | `HilbertClosure.lean`, `ConfigurationFamily.hilbert_rationality_dimension` |

All namespaces in the table are relative to `Eigencompatibility`.

`IncidenceProjection.lean` proves that a finite system of polynomial equations and one
inequation over ℂ whose projection contains a Euclidean neighborhood also has solutions
over a nonempty principal Zariski open in parameter space. It uses Chevalley's theorem
and the Nullstellensatz on complex points. `GenericRecovery.lean` supplies that
neighborhood using the inverse function theorem at the simple diagonal solutions.

The parameter called `d` in `ConcreteRank.lean` is the tensor order minus one.
In the configuration theorems it is the tensor order minus two.

## From points to function fields

The fixed-point algebra splits as a product of `(m−1)ⁿ` copies of ℂ on a nonempty
principal open. Removing the origin and quotienting by the free action of the
`(m−2)`-th roots of unity gives precisely `((m−1)ⁿ−1)/(m−2)` projective eigenpoints.
The chart ideals are reduced. All modes admit complete normalized lists on a common
open, where the same linear coordinate separates each list.

The finite Chow coordinates are the coefficients of the product of the linear factors
of the points. The symmetric-power calculation uses the full invariant ring modulo
the ideal vanishing on the generic image. In the Hilbert calculation, evaluation
identifies the actual chart quotient with functions on the points. The powers of the
separating coordinate form a basis, and the multiplication matrices determine its
ideal. Both constructions compare the fraction fields of the resulting coordinate
rings to the normalized coefficient field. The Hilbert chart equations require the
multiplication matrices to commute and the powers of the separating coordinate
applied to the unit vector to give the specified basis. Every solution over a
commutative base ring determines a unique ideal with that power basis.
