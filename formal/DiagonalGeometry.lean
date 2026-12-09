import AlgebraicKernel

namespace Eigencompatibility.DiagonalGeometry
noncomputable section
open scoped BigOperators Classical
open MvPolynomial

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

/-- The diagonal field of degree d+1. -/
def diagonalEigenvector (d : ℕ) (x : ι → K) : Prop :=
  ∀ i j, x i * (x j)^(d+1) = x j * (x i)^(d+1)

theorem grid_coordinate_iff (d : ℕ) (hd : 0 < d) (z : K) :
    z ∈ Eigencompatibility.rootGrid d ↔ z = 0 ∨ z^d = 1 := by
  classical
  rw [Eigencompatibility.rootGrid, Finset.mem_insert, Polynomial.mem_nthRootsFinset hd]

theorem grid_is_eigenvector (d : ℕ) (hd : 0 < d) (x : ι → K)
    (hx : ∀ i, x i ∈ Eigencompatibility.rootGrid d) : diagonalEigenvector d x := by
  have h (i : ι) : (x i)^(d+1) = x i := by
    rcases (grid_coordinate_iff d hd (x i)).mp (hx i) with hz | hz
    · simp [hz]
    · rw [pow_succ,hz,one_mul]
  intro i j
  rw [h i,h j,mul_comm]

/-- Every nonzero diagonal eigenvector is represented on the unit-root
grid; the representative has coordinate j equal to one. -/
theorem normalize_to_grid (d : ℕ) (hd : 0 < d) (x : ι → K)
    (j : ι) (hj : x j ≠ 0) (hx : diagonalEigenvector d x) :
    ∃ y : ι → K, y j = 1 ∧
      (∀ i, y i ∈ Eigencompatibility.rootGrid d) ∧
      x = (x j) • y := by
  let y (i : ι) := x i / x j
  refine ⟨y, div_self hj, ?_, ?_⟩
  · intro i
    apply (grid_coordinate_iff d hd (y i)).mpr
    by_cases hi : x i = 0
    · left; simp [y,hi]
    · right
      have hh := hx j i
      simp only [pow_succ] at hh
      have he : (x j * x i) * (x i)^d = (x j * x i) * (x j)^d := by
        linear_combination hh
      have he' := mul_left_cancel₀ (mul_ne_zero hj hi) he
      rw [show y i = x i / x j from rfl,div_pow,he',div_self (pow_ne_zero _ hj)]
  · funext i
    change x i = x j * (x i / x j)
    field_simp

theorem simple_diagonal_chart_coordinate (d : ℕ) (hd : 0 < d) (z : K)
    (hz : z ∈ Eigencompatibility.rootGrid d) :
    (((d+1 : ℕ) : K) * z^d - 1) ≠ 0 := by
  rcases (grid_coordinate_iff d hd z).mp hz with hz | hz
  · simp [hz,zero_pow (ne_of_gt hd)]
  · rw [hz,mul_one,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact_mod_cast (ne_of_gt hd)

theorem diagonal_chart_jacobian_nonsingular (d : ℕ) (hd : 0 < d)
    (x : ι → K) (hx : ∀ i, x i ∈ Eigencompatibility.rootGrid d) :
    (Matrix.diagonal (fun i : ι => (((d+1 : ℕ) : K) * (x i)^d - 1))).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr
    (fun i _ => simple_diagonal_chart_coordinate d hd (x i) (hx i))

end
end Eigencompatibility.DiagonalGeometry

#print axioms Eigencompatibility.DiagonalGeometry.grid_is_eigenvector
#print axioms Eigencompatibility.DiagonalGeometry.normalize_to_grid
#print axioms Eigencompatibility.DiagonalGeometry.diagonal_chart_jacobian_nonsingular
