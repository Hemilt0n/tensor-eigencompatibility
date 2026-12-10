import ConcreteRank
import ProjectiveCharts

namespace Eigencompatibility.Dimensions
noncomputable section
open scoped BigOperators Classical LinearAlgebra.Projectivization
open MvPolynomial
open Eigencompatibility.Concrete
open Eigencompatibility.ProjectiveCharts
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

variable {ι : Type*} [Fintype ι]

/-- An isotropic point of the complex quadratic form. -/
def isoPoint (a b : ι) : ι → ℂ :=
  fun j => (if j = a then 1 else 0) + (if j = b then Complex.I else 0)

def blockFunctional (a b : ι) : Equations ℂ ι →ₗ[ℂ] ℂ where
  toFun w := Complex.I * eval (isoPoint a b) (w a b)
  map_add' w u := by simp [Pi.add_apply,mul_add]
  map_smul' c w := by
    simp [Pi.smul_apply,smul_eq_C_mul,map_mul,smul_eq_mul,mul_left_comm]

/-- On wedge equations, this functional recovers the common diagonal
form evaluated at the isotropic point. -/
theorem blockFunctional_wedge (a b : ι) (hab : a ≠ b)
    (g : ι → MvPolynomial ι ℂ) :
    blockFunctional a b (fun i j => X i * g j - X j * g i) =
      eval (isoPoint a b) (∑ j : ι, X j * g j) := by
  classical
  change Complex.I * eval (isoPoint a b) (X a * g b - X b * g a) = _
  simp only [map_sub,map_mul,eval_X,map_sum]
  have ha : isoPoint a b a = 1 := by simp [isoPoint,hab]
  have hb : isoPoint a b b = Complex.I := by simp [isoPoint,Ne.symm hab]
  rw [ha,hb,one_mul]
  have hs : (∑ j : ι, isoPoint a b j * eval (isoPoint a b) (g j)) =
      eval (isoPoint a b) (g a) + Complex.I * eval (isoPoint a b) (g b) := by
    simp only [isoPoint,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [hs]
  linear_combination -eval (isoPoint a b) (g a) * Complex.I_mul_I

abbrev CoefficientImage (ι : Type*) [Fintype ι] (d : ℕ) :=
  ↥(LinearMap.range (jointWedge (K := ℂ) (ι := ι) d))

theorem common_functional_actual (d : ℕ) (a b : ι) (hab : a ≠ b)
    (A : Tensor ℂ (Fin (d+1)) ι) (j : Fin (d+1)) :
    blockFunctional a b (jointWedge d A j) = eval (isoPoint a b) (diagonal A) := by
  simp only [jointWedge, projectedJoint, wedgeField, jointHom, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (blockFunctional_wedge a b hab (joint A j)).trans
    (congrArg (eval (isoPoint a b)) (actual_dot A j))

theorem image_common (d : ℕ) (a b : ι) (hab : a ≠ b)
    (z : CoefficientImage ι d) (j : Fin (d+1)) :
    blockFunctional a b (z.val j) =
      commonFunctional (LinearMap.range (jointWedge (K := ℂ) (ι := ι) d))
        (blockFunctional a b) 0 z := by
  obtain ⟨A,hA⟩ := z.property
  change blockFunctional a b (z.val j) = blockFunctional a b (z.val 0)
  rw [← hA, common_functional_actual d a b hab, common_functional_actual d a b hab]

/-- A nonempty normalization chart, witnessed by an actual pure tensor. -/
def chartPoint (d : ℕ) (a b : ι) (hab : a ≠ b) :
    Chart (LinearMap.range (jointWedge (K := ℂ) (ι := ι) d)) (blockFunctional a b) 0 := by
  classical
  let A : Tensor ℂ (Fin (d+1)) ι := Pi.single (fun _ => a) 1
  refine ⟨⟨jointWedge d A, ⟨A,rfl⟩⟩,?_⟩
  change blockFunctional a b (jointWedge d A 0) = 1
  rw [common_functional_actual d a b hab]
  simp [A,diagonal,Fintype.linearCombination_apply_single,wordForm,isoPoint,hab]

/-- The actual compatible coefficient image on the nonzero-common-form
chart has exactly the number of coordinates predicted by v0.6. -/
theorem actual_chart_dimension [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (a b : ι) (hab : a ≠ b) :
    Module.finrank ℂ (LinearMap.ker
      (commonFunctional (LinearMap.range (jointWedge (K := ℂ) (ι := ι) d))
        (blockFunctional a b) 0)) =
      rankFormula (Fintype.card ι) d - parity (d+1) - 1 := by
  rw [chart_kernel_dimension (chartPoint d a b hab)]
  exact coefficient_projective_chart_dimension (K := ℂ) (ι := ι) d hd

def actualChartCoordinates [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (a b : ι) (hab : a ≠ b) :
    Chart (LinearMap.range (jointWedge (K := ℂ) (ι := ι) d))
        (blockFunctional a b) 0 ≃
      (Fin (rankFormula (Fintype.card ι) d - parity (d+1) - 1) → ℂ) :=
  (chartCoordinates (chartPoint d a b hab)).trans
    (Equiv.piCongrLeft' (fun _ => ℂ)
      (finCongr (coefficient_projective_chart_dimension (K := ℂ) (ι := ι) d hd)))

end
end Eigencompatibility.Dimensions

#print axioms Eigencompatibility.Dimensions.blockFunctional_wedge
#print axioms Eigencompatibility.Dimensions.image_common
#print axioms Eigencompatibility.Dimensions.chartPoint
#print axioms Eigencompatibility.Dimensions.actual_chart_dimension
#print axioms Eigencompatibility.Dimensions.actualChartCoordinates
