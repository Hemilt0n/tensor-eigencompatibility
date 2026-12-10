import Mathlib

/-! A polynomial evaluation matrix has an explicit rational recovery
chart wherever a fixed square left-compression is nonsingular. This
formalizes the algebraic rank-open argument on ordered point coordinates,
without assuming the existence of a generic family of eigenpoints. -/
namespace Eigencompatibility.RecoveryChart
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
variable {K ρ r c : Type*} [Field K] [Fintype r] [Fintype c]

def evalMatrix (M : Matrix r c (MvPolynomial ρ K)) (x : ρ → K) : Matrix r c K :=
  M.map (eval x)

def recoveryDet (B : Matrix c r K) (M : Matrix r c (MvPolynomial ρ K)) :
    MvPolynomial ρ K :=
  ((B.map C) * M).det

theorem eval_recoveryDet (B : Matrix c r K) (M : Matrix r c (MvPolynomial ρ K))
    (x : ρ → K) :
    eval x (recoveryDet B M) = (B * evalMatrix M x).det := by
  unfold recoveryDet evalMatrix
  rw [(eval x).map_det]
  congr 1
  change ((B.map C) * M).map (eval x) = B * M.map (eval x)
  ext i j
  change eval x (∑ k, C (B i k) * M k j) = ∑ k, B i k * eval x (M k j)
  simp only [map_sum, map_mul, eval_C]

theorem recoveryDet_nonzero (B : Matrix c r K) (M : Matrix r c (MvPolynomial ρ K))
    (x0 : ρ → K) (h0 : B * evalMatrix M x0 = 1) :
    recoveryDet B M ≠ 0 := by
  intro h
  have he := eval_recoveryDet B M x0
  rw [h,map_zero,h0,Matrix.det_one] at he
  exact zero_ne_one he

theorem evaluation_injective (B : Matrix c r K) (M : Matrix r c (MvPolynomial ρ K))
    (x : ρ → K) (hx : eval x (recoveryDet B M) ≠ 0) :
    Function.Injective (evalMatrix M x).mulVec := by
  have hd : (B * evalMatrix M x).det ≠ 0 := by
    rw [← eval_recoveryDet B M x]
    exact hx
  have hi : Function.Injective (B * evalMatrix M x).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (B * evalMatrix M x)).mpr (isUnit_iff_ne_zero.mpr hd))
  intro u v huv
  apply hi
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]

/-- Explicit rational reconstruction of a normalized coefficient vector.
Matrix inverse is determinant inverse times adjugate (mathlib inv_def). -/
def recover (B : Matrix c r K) (M : Matrix r c (MvPolynomial ρ K))
    (x : ρ → K) (rhs : r → K) : c → K :=
  ((B * evalMatrix M x)⁻¹).mulVec (B.mulVec rhs)

theorem recover_exact (B : Matrix c r K) (M : Matrix r c (MvPolynomial ρ K))
    (x : ρ → K) (hx : eval x (recoveryDet B M) ≠ 0)
    (u : c → K) (rhs : r → K) (hu : (evalMatrix M x).mulVec u = rhs) :
    recover B M x rhs = u := by
  have hd : (B * evalMatrix M x).det ≠ 0 := by
    rw [← eval_recoveryDet B M x]
    exact hx
  unfold recover
  rw [← hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]

end
end Eigencompatibility.RecoveryChart

#print axioms Eigencompatibility.RecoveryChart.recoveryDet_nonzero
#print axioms Eigencompatibility.RecoveryChart.evaluation_injective
#print axioms Eigencompatibility.RecoveryChart.recover_exact
