import GenericRecovery
import ConcreteCharts

namespace Eigencompatibility.EigenpointRecovery
noncomputable section
open scoped BigOperators Classical LinearAlgebra.Projectivization
open MvPolynomial Concrete Dimensions

variable {ι : Type*} [Fintype ι]

private def diagonalTensor (d : ℕ) : Tensor ℂ (Fin (d+2)) ι :=
  ∑ i : ι, Pi.single (fun _ => i) 1

private theorem diagonalTensor_joint (d : ℕ) (j : Fin (d+2)) (i : ι) :
    joint (diagonalTensor (ι := ι) d) j i = X i ^ (d+1) := by
  classical
  simp [diagonalTensor,joint,Fintype.linearCombination_apply_single,Finset.sum_apply,
    wordField,Finset.card_erase_of_mem]

/-- Translate a polynomial certificate from displacements about the diagonal tensor
to the usual tensor entries. Translation preserves nonvanishing of the polynomial. -/
private def translate {α : Type*} (v : α → ℂ) : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial α ℂ :=
  aeval fun i => X i - C (v i)

private theorem eval_translate {α : Type*} (v a : α → ℂ) (f : MvPolynomial α ℂ) :
    eval a (translate v f) = eval (a-v) f := by
  change aeval a (aeval _ f) = aeval _ f
  rw [comp_aeval_apply]
  apply congrArg (fun x : α → ℂ => aeval x f)
  funext i
  simp

def tensorBlock (d : ℕ) (A : Tensor ℂ (Fin (d+2)) ι) (j : Fin (d+2)) : Block ι (d+1) :=
  (wedgeField (d+1)).rangeRestrict (jointHom (d+1) A j)

/-- Transfer a principal-open result for field families through the diagonal field
to one principal open of unshifted tensor entries, simultaneously for all modes. -/
theorem generic_tensor_fields (d : ℕ) (P : Fields ℂ ι (d+1) → Prop)
    (hP : ∀ G : (Fin (d+2) → ι) → Fields ℂ ι (d+1),
      ∃ f : MvPolynomial (Fin (d+2) → ι) ℂ, f ≠ 0 ∧
        ∀ a, eval a f ≠ 0 → P (fieldFamily d G a)) :
    ∃ f : MvPolynomial (Fin (d+2) → ι) ℂ, f ≠ 0 ∧
      ∀ A : Tensor ℂ (Fin (d+2)) ι, eval A f ≠ 0 → ∀ j, P (jointHom (d+1) A j) := by
  classical
  let T := Tensor ℂ (Fin (d+2)) ι
  let A₀ : T := diagonalTensor d
  let S (j : Fin (d+2)) : T →ₗ[ℂ] Fields ℂ ι (d+1) := (LinearMap.proj j).comp (jointHom (d+1))
  let G (j : Fin (d+2)) (w : Fin (d+2) → ι) := S j (Pi.single w 1)
  choose f hf h using (fun j => hP (G j))
  let p := ∏ j, f j
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)
  refine ⟨translate A₀ p,?_,fun A hA j => ?_⟩
  · intro hzero
    apply hp
    apply MvPolynomial.funext
    intro a
    have he := eval_translate A₀ (a + A₀) p
    simpa only [hzero,map_zero,add_sub_cancel_right] using he.symm
  · rw [eval_translate] at hA
    have hall : (∏ j, eval (A-A₀) (f j)) ≠ 0 := by simpa only [p,map_prod] using hA
    have hrec := h j (A-A₀) (Finset.prod_ne_zero_iff.mp hall j (Finset.mem_univ j))
    have h₀ : S j A₀ = (fun i => ⟨X i ^ (d+1),isHomogeneous_X_pow i _⟩ : Fields ℂ ι (d+1)) := by
      funext i
      exact Subtype.ext (diagonalTensor_joint d j i)
    have hsum (a : T) : (∑ w, a w • G j w) = S j a := by
      simp only [G,← map_smul,← map_sum]
      apply congrArg (S j)
      calc
        _ = ∑ w, Pi.single w (a w) := Finset.sum_congr rfl fun w _ => by
          rw [← Pi.single_smul',smul_eq_mul,mul_one]
        _ = a := Finset.univ_sum_single a
    have hfield : fieldFamily d (G j) (A-A₀) = S j A := by
      rw [fieldFamily,hsum,map_sub]
      exact (congrArg (· + (S j A - S j A₀)) h₀.symm).trans (add_sub_cancel _ _)
    rw [hfield] at hrec
    exact hrec

/-- A single nonzero polynomial in unshifted tensor entries suffices for recovery
from the unordered projective eigenpoints simultaneously in every mode. -/
theorem generic_tensor_recovery [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    ∃ f : MvPolynomial (Fin (d+2) → ι) ℂ, f ≠ 0 ∧
      ∀ A : Tensor ℂ (Fin (d+2)) ι, eval A f ≠ 0 → ∀ j, Recoverable (tensorBlock d A j) :=
  generic_tensor_fields d (fun F => Recoverable ((wedgeField (d+1)).rangeRestrict F))
    (generic_field_recovery d hd)

/-- On the generic locus, equality of the unordered point sets gives equality of
the projectivized coefficient tuple, even if the points are enumerated differently. -/
theorem projective_blocks_of_eigenpoints (d : ℕ)
    {A B : Tensor ℂ (Fin (d+2)) ι}
    (hA : ∀ j, Recoverable (tensorBlock d A j)) (hB : ∀ j, tensorBlock d B j ≠ 0)
    (he : ∀ j, eigenpoints (tensorBlock d A j) = eigenpoints (tensorBlock d B j)) :
    (fun j => Projectivization.mk ℂ (tensorBlock d A j) (hA j).1) =
      (fun j => Projectivization.mk ℂ (tensorBlock d B j) (hB j)) := by
  funext j
  obtain ⟨c,hc⟩ := (hA j).2 _ (he j).le
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,hc.symm⟩).symm

/-- On a single nonempty principal open of tensor space the unordered configurations
have exactly the same fibers as the simultaneously projectivized joint wedge map. -/
theorem generic_configuration_fibers [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    ∃ p : MvPolynomial (Fin (d+2) → ι) ℂ, p ≠ 0 ∧
      ∀ A B : Tensor ℂ (Fin (d+2)) ι, eval A p ≠ 0 → eval B p ≠ 0 →
        ((∀ j, eigenpoints (tensorBlock d A j) = eigenpoints (tensorBlock d B j)) ↔
          ∃ u : ℂˣ, jointWedge (d+1) B = (u : ℂ) • jointWedge (d+1) A) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  obtain ⟨f,hf,hrec⟩ := generic_tensor_recovery (ι := ι) d hd
  let g : MvPolynomial (Fin (d+2) → ι) ℂ :=
    ∑ w, C (eval (isoPoint a b) (wordForm w)) * X w
  have hg (A : Tensor ℂ (Fin (d+2)) ι) : eval A g = eval (isoPoint a b) (diagonal A) := by
    simp [g,diagonal,Fintype.linearCombination_apply,smul_eq_C_mul,mul_comm]
    exact Finset.sum_congr (Finset.ext (by simp)) fun _ _ => rfl
  have hg0 : g ≠ 0 := by
    intro h
    let e : Tensor ℂ (Fin (d+2)) ι := Pi.single (fun _ => a) 1
    have he := hg e
    rw [h,map_zero] at he
    simp [e,diagonal,Fintype.linearCombination_apply_single,wordForm,isoPoint,hab] at he
  refine ⟨f*g,mul_ne_zero hf hg0,fun A B hA hB => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hA hB
  constructor
  · intro h
    let u := Units.mk0 (eval B g / eval A g) (div_ne_zero hB.2 hA.2)
    refine ⟨u,funext fun j => ?_⟩
    obtain ⟨c,hc⟩ := (hrec A hA.1 j).2 _ (h j).le
    have hj : jointWedge (d+1) B j = c • jointWedge (d+1) A j := congrArg Subtype.val hc
    have he := congrArg (blockFunctional a b) hj
    rw [map_smul,common_functional_actual _ a b hab,common_functional_actual _ a b hab,
      ← hg,← hg,smul_eq_mul] at he
    have hscalar : (u : ℂ) = c := (div_eq_iff hA.2).mpr he
    change jointWedge (d+1) B j = (u : ℂ) • jointWedge (d+1) A j
    rwa [hscalar]
  · rintro ⟨u,hu⟩ j
    ext p
    have hw (i t : ι) : (tensorBlock d B j).val i t = (u : ℂ) • (tensorBlock d A j).val i t :=
      congrFun (congrFun (congrFun hu j) i) t
    change (∀ i t, eval p.rep ((tensorBlock d A j).val i t) = 0) ↔
      ∀ i t, eval p.rep ((tensorBlock d B j).val i t) = 0
    simp only [hw,smul_eq_C_mul,map_mul,eval_C,mul_eq_zero,u.ne_zero,false_or]

end
end Eigencompatibility.EigenpointRecovery

#print axioms Eigencompatibility.EigenpointRecovery.generic_tensor_recovery
#print axioms Eigencompatibility.EigenpointRecovery.projective_blocks_of_eigenpoints
#print axioms Eigencompatibility.EigenpointRecovery.generic_configuration_fibers
