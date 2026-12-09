import Mathlib

/-! The actual projectivizations of compatible coefficient blocks admit
an explicit affine-linear normalization chart.  The theorem concerns the
image, not an unformalized Chow/Hilbert compactification. -/

namespace Eigencompatibility.ProjectiveCharts
noncomputable section
open scoped LinearAlgebra.Projectivization
variable {K E J : Type*} [Field K] [AddCommGroup E] [Module K E] [Nonempty J]

variable (C : Submodule K (J → E)) (ell : E →ₗ[K] K) (j0 : J)

def commonFunctional : C →ₗ[K] K where
  toFun z := ell (z.val j0)
  map_add' x y := by change ell (x.val j0 + y.val j0) = _; rw [map_add]
  map_smul' a x := by change ell (a • x.val j0) = _; rw [map_smul]; rfl

def Chart := {z : C // commonFunctional C ell j0 z = 1}

variable {C ell j0}

theorem normalized_block (hcommon : ∀ z : C, ∀ j, ell (z.val j) =
    commonFunctional C ell j0 z) (z : Chart C ell j0) (j : J) :
    ell (z.val.val j) = 1 :=
  (hcommon z.val j).trans z.property

theorem normalized_block_ne_zero
    (hcommon : ∀ z : C, ∀ j, ell (z.val j) = commonFunctional C ell j0 z)
    (z : Chart C ell j0) (j : J) : z.val.val j ≠ 0 := by
  intro hz
  have h := normalized_block hcommon z j
  rw [hz, map_zero] at h
  exact zero_ne_one h

def projectiveChart
    (hcommon : ∀ z : C, ∀ j, ell (z.val j) = commonFunctional C ell j0 z) :
    Chart C ell j0 → (J → ℙ K E) :=
  fun z j => Projectivization.mk K (z.val.val j) (normalized_block_ne_zero hcommon z j)

theorem projectiveChart_injective
    (hcommon : ∀ z : C, ∀ j, ell (z.val j) = commonFunctional C ell j0 z) :
    Function.Injective (projectiveChart hcommon) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext j
  have hxy := congrFun h j
  change Projectivization.mk K (x.val.val j) _ =
    Projectivization.mk K (y.val.val j) _ at hxy
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hxy
  have ha1 := congrArg ell ha
  rw [map_smul,normalized_block hcommon y j,normalized_block hcommon x j,
    smul_eq_mul,mul_one] at ha1
  rw [ha1,one_smul] at ha
  exact ha.symm

/-- Exactly the tuples of projective blocks arising from a compatible
coefficient vector with nonzero common functional. -/
def openImage : Set (J → ℙ K E) :=
  {p | ∃ z : C, ∃ hz : commonFunctional C ell j0 z ≠ 0,
    ∃ hn : ∀ j, z.val j ≠ 0,
      ∀ j, Projectivization.mk K (z.val j) (hn j) = p j}

theorem projectiveChart_range
    (hcommon : ∀ z : C, ∀ j, ell (z.val j) = commonFunctional C ell j0 z) :
    Set.range (projectiveChart hcommon) = openImage (C := C) (ell := ell) (j0 := j0) := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z.val, ?_, normalized_block_ne_zero hcommon z, ?_⟩
    · rw [z.property]; exact one_ne_zero
    · intro j; rfl
  · rintro ⟨z,hz,hn,hp⟩
    let a := (commonFunctional C ell j0 z)⁻¹
    let x : Chart C ell j0 := ⟨a • z, by
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hz]⟩
    refine ⟨x,?_⟩
    funext j
    rw [← hp j]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    exact ⟨a,rfl⟩

/-- Translation of the normalized affine hyperplane to a genuine
linear kernel; the inverse is addition of the fixed point. -/
def chartKernelEquiv (x0 : Chart C ell j0) :
    Chart C ell j0 ≃ ↥(LinearMap.ker (commonFunctional C ell j0)) where
  toFun x := ⟨x.val-x0.val, by
    change commonFunctional C ell j0 (x.val-x0.val) = 0
    rw [map_sub,x.property,x0.property,sub_self]⟩
  invFun u := ⟨u.val+x0.val, by
    rw [map_add,show commonFunctional C ell j0 u.val = 0 from u.property,
      x0.property,zero_add]⟩
  left_inv x := by apply Subtype.ext; exact sub_add_cancel _ _
  right_inv u := by apply Subtype.ext; exact add_sub_cancel_right _ _

theorem chart_kernel_dimension [FiniteDimensional K C] (x0 : Chart C ell j0) :
    Module.finrank K (LinearMap.ker (commonFunctional C ell j0)) =
      Module.finrank K C - 1 := by
  have hs : Function.Surjective (commonFunctional C ell j0) := by
    intro c
    refine ⟨c • x0.val,?_⟩
    rw [map_smul,x0.property,smul_eq_mul,mul_one]
  have hr := LinearMap.finrank_range_add_finrank_ker (commonFunctional C ell j0)
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at hr
  omega

/-- An explicit affine coordinate chart on the projective coefficient
image.  The parameter count is the finite dimension of the actual
linear coefficient image minus one. -/
def chartCoordinates [FiniteDimensional K C] (x0 : Chart C ell j0) :
    Chart C ell j0 ≃ (Fin (Module.finrank K C - 1) → K) :=
  (chartKernelEquiv x0).trans
    ((Module.finBasis K ↥(LinearMap.ker (commonFunctional C ell j0))).equivFun.toEquiv.trans
      (Equiv.piCongrLeft' (fun _ : Fin (Module.finrank K ↥(LinearMap.ker (commonFunctional C ell j0))) => K)
        (finCongr (chart_kernel_dimension x0))))

end
end Eigencompatibility.ProjectiveCharts

#print axioms Eigencompatibility.ProjectiveCharts.projectiveChart_injective
#print axioms Eigencompatibility.ProjectiveCharts.projectiveChart_range
#print axioms Eigencompatibility.ProjectiveCharts.chart_kernel_dimension
