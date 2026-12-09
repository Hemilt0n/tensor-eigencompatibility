import Dimensions

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace Eigencompatibility.Dimensions
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
open Eigencompatibility.Concrete
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
local notation "R" => MvPolynomial ι K

theorem actual_joint_homogeneous (d : ℕ) (A : Tensor K (Fin (d+1)) ι)
    (j : Fin (d+1)) (a : ι) : (joint A j a).IsHomogeneous d := by
  classical
  letI : DecidableEq (Fin (d+1)) := Classical.decEq _
  simp only [joint, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
  apply IsHomogeneous.sum
  intro w _
  rw [smul_eq_C_mul]
  apply IsHomogeneous.C_mul
  unfold wordField
  split_ifs
  · have hh := IsHomogeneous.prod
      ((Finset.univ : Finset (Fin (d+1))).erase j)
      (fun k => (X (w k) : R)) (fun _ => 1)
      (fun k _ => isHomogeneous_X K (w k))
    simpa [Finset.card_erase_of_mem (Finset.mem_univ j), Fintype.card_fin] using hh
  · exact isHomogeneous_zero ι K d

def jointHom (d : ℕ) : Tensor K (Fin (d+1)) ι →ₗ[K] (Fin (d+1) → Fields K ι d) where
  toFun A j a := ⟨joint A j a, actual_joint_homogeneous d A j a⟩
  map_add' A B := by
    funext j a
    apply Subtype.ext
    change joint (A+B) j a = joint A j a + joint B j a
    rw [map_add]
    rfl
  map_smul' c A := by
    funext j a
    apply Subtype.ext
    change joint (c • A) j a = c • joint A j a
    rw [map_smul]
    rfl

def diagonalHom (d : ℕ) (A : Tensor K (Fin (d+1)) ι) : Hom K ι (d+1) :=
  ⟨diagonal A, actual_diagonal_homogeneous d A⟩

theorem dot_jointHom (d : ℕ) (A : Tensor K (Fin (d+1)) ι) (j : Fin (d+1)) :
    dotMap d (jointHom d A j) = diagonalHom d A := by
  apply Subtype.ext
  exact actual_dot A j

theorem sum_jointHom (d : ℕ) (A : Tensor K (Fin (d+1)) ι) :
    (∑ j : Fin (d+1), jointHom d A j) =
      ((d+1 : ℕ) : K) • meanGrad d (diagonalHom d A) := by
  funext a
  apply Subtype.ext
  change (↑((∑ j : Fin (d+1), jointHom d A j) a) : R) =
    ((d+1 : ℕ) : K) • ((((d+1 : ℕ) : K)⁻¹) • pderiv a (diagonal A))
  rw [Finset.sum_apply]
  change (homogeneousSubmodule ι K d).subtype (∑ j, jointHom d A j a) = _
  rw [map_sum]
  change (∑ j, joint A j a) = _
  have hm : ((d+1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  rw [actual_derivative, smul_smul, mul_inv_cancel₀ hm, one_smul]

variable {H : Type*} [AddCommGroup H] [Module K H]

def projectedJoint (d : ℕ) (Q : Fields K ι d →ₗ[K] H) :
    Tensor K (Fin (d+1)) ι →ₗ[K] (Fin (d+1) → H) where
  toFun A j := Q (jointHom d A j)
  map_add' A B := by funext j; simp only [map_add, Pi.add_apply]
  map_smul' c A := by funext j; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- This closes the previous range-equality hypothesis for every
linear observation of the actual joint contractions. -/
theorem projected_range_eq (d : ℕ) (hd : 0 < d) (Q : Fields K ι d →ₗ[K] H) :
    LinearMap.range (projectedJoint d Q) =
      LinearMap.range (Eigencompatibility.coupled (K := K) (P := Hom K ι (d+1))
        (W := Tang (K := K) (ι := ι) d) (H := H) d (Q.comp (meanGrad d))
        (Q.comp (LinearMap.ker (dotMap (K := K) (ι := ι) d)).subtype)) := by
  classical
  ext h
  constructor
  · rintro ⟨A,rfl⟩
    let f := diagonalHom d A
    let g (j : Fin (d+1)) : Tang (K := K) (ι := ι) d :=
      ⟨jointHom d A j - meanGrad d f, by
        change dotMap d (jointHom d A j - meanGrad d f) = 0
        rw [map_sub,dot_jointHom,dot_mean]
        exact sub_self _⟩
    have hz : (∑ j : Fin (d+1), g j) = 0 := by
      apply Subtype.ext
      change (LinearMap.ker (dotMap d)).subtype (∑ j, g j) = 0
      rw [map_sum]
      change (∑ j : Fin (d+1), (jointHom d A j - meanGrad d f)) = 0
      rw [Finset.sum_sub_distrib,sum_jointHom,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,Nat.cast_smul_eq_nsmul,sub_self]
    have hbal := Eigencompatibility.balance_surjective d g hz
    refine ⟨(f, fun i => g i.succ),?_⟩
    funext j
    change Q (meanGrad d f) +
      Q ((Eigencompatibility.balance d (fun i => g i.succ) j).1) = Q (jointHom d A j)
    rw [congrFun hbal j, ← map_add]
    congr 1
    change meanGrad d f + (jointHom d A j - meanGrad d f) = jointHom d A j
    abel
  · rintro ⟨⟨f,t⟩,rfl⟩
    let g := Eigencompatibility.balance d t
    have ht (j : Fin (d+1)) : (∑ a : ι, X a * ((g j).1 a : R)) = 0 := by
      exact congrArg Subtype.val (show dotMap d (g j).1 = 0 from (g j).2)
    have hs (a : ι) : (∑ j : Fin (d+1), ((g j).1 a : R)) = 0 := by
      have hh := Eigencompatibility.sum_balance d t
      have h1 := congrArg (LinearMap.ker (dotMap d)).subtype hh
      rw [map_sum, map_zero] at h1
      have h2 := congrFun h1 a
      simp only [Finset.sum_apply, Pi.zero_apply] at h2
      have h3 := congrArg (homogeneousSubmodule ι K d).subtype h2
      rw [map_sum,map_zero] at h3
      exact h3
    obtain ⟨A,hA⟩ := actual_compatible_realization d hd (f : R) f.property
      (fun j a => ((g j).1 a : R)) (fun j a => ((g j).1 a).property) ht hs
    refine ⟨A,?_⟩
    funext j
    have he : jointHom d A j = meanGrad d f + (g j).1 := by
      funext a
      apply Subtype.ext
      exact hA j a
    change Q (jointHom d A j) = Q (meanGrad d f) + Q ((g j).1)
    rw [he,map_add]

def jointWedge (d : ℕ) : Tensor K (Fin (d+1)) ι →ₗ[K] (Fin (d+1) → Equations K ι) :=
  projectedJoint d (wedgeField d)

theorem jointWedge_kernel_iff (d : ℕ) (A : Tensor K (Fin (d+1)) ι) :
    A ∈ LinearMap.ker (jointWedge d) ↔
      ∀ j a b, X a * joint A j b = X b * joint A j a := by
  constructor
  · intro h j a b
    have hh := congrFun (congrFun (congrFun
      (show jointWedge d A = 0 from h) j) a) b
    change X a * joint A j b - X b * joint A j a = 0 at hh
    exact sub_eq_zero.mp hh
  · intro h
    change jointWedge d A = 0
    funext j a b
    change X a * joint A j b - X b * joint A j a = 0
    exact sub_eq_zero.mpr (h j a b)

theorem choose_count_identity (n d : ℕ) (hn : 0 < n) :
    n * (n+d-1).choose d = (n+d).choose (d+1) +
      d * (n+d-1).choose (d+1) := by
  have h := Nat.choose_succ_right_eq (n+d-1) d
  rw [show n+d-1-d = n-1 by omega] at h
  have hp := Nat.choose_succ_succ' (n+d-1) d
  rw [show n+d-1+1 = n+d by omega] at hp
  calc
    n * (n+d-1).choose d = ((n-1)+1) * (n+d-1).choose d := by
      rw [show n-1+1 = n by omega]
    _ = (n-1) * (n+d-1).choose d + (n+d-1).choose d := by ring
    _ = (n+d-1).choose (d+1) * (d+1) + (n+d-1).choose d := by
      rw [mul_comm (n-1), ← h]
    _ = (n+d).choose (d+1) + d * (n+d-1).choose (d+1) := by rw [hp]; ring

theorem tang_finrank [Nonempty ι] (d : ℕ) :
    Module.finrank K (Tang (K := K) (ι := ι) d) =
      d * (Fintype.card ι + d - 1).choose (d+1) := by
  have h := tang_finrank_add (K := K) (ι := ι) d
  rw [show Fintype.card ι + (d+1)-1 = Fintype.card ι+d by omega,
    choose_count_identity _ _ Fintype.card_pos] at h
  omega

def rankFormula (n d : ℕ) : ℕ :=
  (n+d).choose (d+1) + d^2 * (n+d-1).choose (d+1)

theorem tensor_finrank (d : ℕ) :
    Module.finrank K (Tensor K (Fin (d+1)) ι) = (Fintype.card ι)^(d+1) := by
  unfold Tensor
  rw [Module.finrank_pi_fintype]
  simp

theorem joint_rank [Nonempty ι] (d : ℕ) (hd : 0 < d) :
    Module.finrank K (LinearMap.range (projectedJoint d (LinearMap.id :
      Fields K ι d →ₗ[K] Fields K ι d))) =
      rankFormula (Fintype.card ι) d := by
  let Q : Fields K ι d →ₗ[K] Fields K ι d := LinearMap.id
  let U : Hom K ι (d+1) →ₗ[K] Fields K ι d := Q.comp (meanGrad d)
  let J : Tang (K := K) (ι := ι) d →ₗ[K] Fields K ι d :=
    Q.comp (LinearMap.ker (dotMap (K := K) (ι := ι) d)).subtype
  have hJ : Function.Injective J := Subtype.val_injective
  have hU : Function.Injective U := by
    intro f g h
    change meanGrad d f = meanGrad d g at h
    exact (dot_mean d f).symm.trans ((congrArg (dotMap d) h).trans (dot_mean d g))
  have hr := Eigencompatibility.coupled_rank_add_kernel (K := K) (P := Hom K ι (d+1))
    (W := Tang (K := K) (ι := ι) d) (H := Fields K ι d) d U J hJ
  have hker : LinearMap.ker U = ⊥ := (LinearMap.ker_eq_bot (f := U)).mpr hU
  rw [hker, finrank_bot, add_zero,
    hom_finrank,tang_finrank] at hr
  change Module.finrank K (LinearMap.range (projectedJoint d Q)) = _
  rw [projected_range_eq d hd Q]
  change Module.finrank K (LinearMap.range (Eigencompatibility.coupled (K := K) (P := Hom K ι (d+1))
    (W := Tang (K := K) (ι := ι) d) (H := Fields K ι d) d U J)) = _
  rw [hr,rankFormula,show Fintype.card ι + (d+1)-1 = Fintype.card ι+d by omega]
  ring

/-- Rank of the actual common wedge map, with no rank or range hypothesis. -/
theorem jointWedge_rank [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    Module.finrank K (LinearMap.range (jointWedge (K := K) (ι := ι) d)) +
      parity (d+1) = rankFormula (Fintype.card ι) d := by
  have hr := Eigencompatibility.coupled_rank_add_kernel (K := K)
    (P := Hom K ι (d+1)) (W := Tang (K := K) (ι := ι) d) (H := Equations K ι) d
    (gradWedge (K := K) (ι := ι) d) (tangWedge (K := K) (ι := ι) d)
    (tangWedge_injective (K := K) (ι := ι) d)
  have he : LinearMap.range (jointWedge (K := K) (ι := ι) d) =
      LinearMap.range (Eigencompatibility.coupled (K := K) (P := Hom K ι (d+1))
        (W := Tang (K := K) (ι := ι) d) (H := Equations K ι) d
        (gradWedge (K := K) (ι := ι) d) (tangWedge (K := K) (ι := ι) d)) :=
    projected_range_eq d hd (wedgeField (K := K) (ι := ι) d)
  rw [← he,gradKernel_finrank,hom_finrank,tang_finrank] at hr
  rw [hr,rankFormula,show Fintype.card ι + (d+1)-1 = Fintype.card ι+d by omega]
  ring

/-- The actual common-kernel dimension theorem for arbitrary n >= 2 and
m = d+1 >= 2 over a characteristic-zero field. -/
theorem common_kernel_dimension [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    Module.finrank K (LinearMap.ker (jointWedge (K := K) (ι := ι) d)) =
      (Fintype.card ι)^(d+1) - rankFormula (Fintype.card ι) d + parity (d+1) := by
  have hr := jointWedge_rank (K := K) (ι := ι) d hd
  have hk := LinearMap.finrank_range_add_finrank_ker (jointWedge (K := K) (ι := ι) d)
  rw [tensor_finrank] at hk
  have hj := joint_rank (K := K) (ι := ι) d hd
  have hb := LinearMap.finrank_range_add_finrank_ker (projectedJoint d (LinearMap.id :
      Fields K ι d →ₗ[K] Fields K ι d))
  rw [hj,tensor_finrank] at hb
  omega

/-- The projectivized linear coefficient image has the predicted
number of affine coordinates on a standard projective chart. This is
not a statement about the dimension of a Chow or Hilbert scheme. -/
theorem coefficient_projective_chart_dimension [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    Module.finrank K (LinearMap.range (jointWedge (K := K) (ι := ι) d)) - 1 =
      rankFormula (Fintype.card ι) d - parity (d+1) - 1 := by
  have hr := jointWedge_rank (K := K) (ι := ι) d hd
  omega

end
end Eigencompatibility.Dimensions

#print axioms Eigencompatibility.Dimensions.projected_range_eq
#print axioms Eigencompatibility.Dimensions.jointWedge_kernel_iff
#print axioms Eigencompatibility.Dimensions.joint_rank
#print axioms Eigencompatibility.Dimensions.jointWedge_rank
#print axioms Eigencompatibility.Dimensions.common_kernel_dimension
#print axioms Eigencompatibility.Dimensions.coefficient_projective_chart_dimension
