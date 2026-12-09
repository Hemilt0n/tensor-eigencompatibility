import Mathlib

/-! Ordered-word coefficient tensors.  This is a concrete realization
of the tensor product, with no assumed contraction identities. -/
namespace Eigencompatibility.Concrete
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
local notation "R" => MvPolynomial I K

abbrev Tensor (K J I : Type*) := (J → I) → K

def wordForm (w : J → I) : R := ∏ j : J, X (w j)

def wordField (w : J → I) (j : J) (a : I) : R := by
  classical
  exact if w j = a then ∏ k ∈ (Finset.univ : Finset J).erase j, X (w k) else 0

def joint : Tensor K J I →ₗ[K] (J → I → R) :=
  Fintype.linearCombination K (fun w => wordField w)

def diagonal : Tensor K J I →ₗ[K] R :=
  Fintype.linearCombination K (fun w => wordForm w)

theorem wordField_dot (w : J → I) (j : J) :
    (∑ a : I, X a * wordField w j a) = wordForm (K := K) w := by
  classical
  simp only [wordField, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (w j)]
  · simp only [if_pos rfl, wordForm]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ j)
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

theorem pderiv_finset_prod (a : I) (s : Finset J) (f : J → R) :
    pderiv a (∏ j ∈ s, f j) =
      ∑ j ∈ s, pderiv a (f j) * ∏ k ∈ s.erase j, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, pderiv_mul, ih, Finset.sum_insert hj, Finset.mul_sum]
    congr 1
    · simp [hj]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      have he : (insert j s).erase k = insert j (s.erase k) := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_insert]
        tauto
      rw [he, Finset.prod_insert (by simp [hj])]
      ring

theorem wordField_derivative (w : J → I) (a : I) :
    (∑ j : J, wordField w j a) = pderiv a (wordForm (K := K) w) := by
  classical
  rw [wordForm, pderiv_finset_prod]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : w j = a
  · simp [wordField, h]
  · simp [wordField, h, pderiv_X_of_ne h]

/-- x^T F_j = f on the actual coefficient tensor. -/
theorem actual_dot (A : Tensor K J I) (j : J) :
    (∑ a : I, X a * joint A j a) = diagonal A := by
  classical
  simp only [joint, diagonal, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply]
  simp_rw [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, wordField_dot]

/-- Sum_j F_j = grad f on the actual coefficient tensor. -/
theorem actual_derivative (A : Tensor K J I) (a : I) :
    (∑ j : J, joint A j a) = pderiv a (diagonal A) := by
  classical
  simp only [joint, diagonal, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, wordField_derivative]

theorem wordForm_perm (p : Equiv.Perm J) (w : J → I) :
    wordForm (K := K) (w ∘ p) = wordForm w := by
  exact p.prod_comp (fun j => (X (w j) : R))

theorem wordField_perm (p : Equiv.Perm J) (w : J → I) (j : J) (a : I) :
    wordField (K := K) (w ∘ p) j a = wordField w (p j) a := by
  classical
  simp only [wordField, Function.comp_apply]
  split_ifs
  apply mul_left_cancel₀ (X_ne_zero (w (p j)))
  have h₁ := Finset.mul_prod_erase (Finset.univ : Finset J)
    (fun k => (X (w (p k)) : R)) (Finset.mem_univ j)
  have h₂ := Finset.mul_prod_erase (Finset.univ : Finset J)
    (fun k => (X (w k) : R)) (Finset.mem_univ (p j))
  rw [h₁,h₂]
  exact p.prod_comp (fun k => (X (w k) : R))

def permWords (p : Equiv.Perm J) : (J → I) ≃ (J → I) where
  toFun w := w ∘ p
  invFun w := w ∘ p.symm
  left_inv w := by funext j; simp [Function.comp_def]
  right_inv w := by funext j; simp [Function.comp_def]

def permTensor (p : Equiv.Perm J) (A : Tensor K J I) : Tensor K J I :=
  fun w => A ((permWords p).symm w)

theorem actual_permute (p : Equiv.Perm J) (A : Tensor K J I) (j : J) (a : I) :
    joint (permTensor p A) j a = joint A (p j) a := by
  classical
  simp only [joint, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
  calc
    (∑ w : J → I, permTensor p A w • wordField w j a) =
      ∑ w : J → I, permTensor p A (permWords p w) • wordField (permWords p w) j a :=
        ((permWords p).sum_comp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [permTensor, Equiv.symm_apply_apply]
      rw [show permWords p w = w ∘ p from rfl, wordField_perm]

theorem actual_diag_perm (p : Equiv.Perm J) (A : Tensor K J I) :
    diagonal (permTensor p A) = diagonal A := by
  classical
  simp only [diagonal, Fintype.linearCombination_apply]
  calc
    (∑ w : J → I, permTensor p A w • wordForm w) =
      ∑ w : J → I, permTensor p A (permWords p w) • wordForm (permWords p w) :=
        ((permWords p).sum_comp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [permTensor, Equiv.symm_apply_apply]
      rw [show permWords p w = w ∘ p from rfl, wordForm_perm]

/-- Every degree-d monomial is represented by a word of length d. -/
theorem multiset_word (s : Multiset I) :
    ∃ w : Fin s.card → I, (∏ j, (X (w j) : R)) = (s.map X).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨Fin.elim0, by simp⟩
  | cons i s ih =>
    obtain ⟨w,hw⟩ := ih
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    refine ⟨Fin.cons i w, ?_⟩
    simpa [Fin.prod_univ_succ, hw]

theorem monomial_word (e : I →₀ ℕ) (d : ℕ) (h : e.degree = d) :
    ∃ w : Fin d → I, wordForm (K := K) w = monomial e 1 := by
  classical
  have hc : e.toMultiset.card = d := by
    rw [Finsupp.card_toMultiset]
    exact h
  have hprod : (e.toMultiset.map (X : I → R)).prod = monomial e 1 := by
    rw [Finsupp.toMultiset_apply, Multiset.map_sum, Multiset.prod_sum]
    simp only [Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul,
      Multiset.prod_singleton]
    rw [monic_monomial_eq]
    rfl
  obtain ⟨w,hw⟩ := multiset_word (K := K) e.toMultiset
  subst d
  rw [← hc] at *
  exact ⟨w, hw.trans hprod⟩

/-- A coefficient tensor with any prescribed homogeneous diagonal. -/
theorem diagonal_surjective (d : ℕ) (p : R) (hp : p.IsHomogeneous d) :
    ∃ A : Tensor K (Fin d) I, diagonal A = p := by
  classical
  have hword (e : I →₀ ℕ) (he : e ∈ p.support) :
      ∃ w : Fin d → I, wordForm (K := K) w = monomial e 1 := by
    apply monomial_word e d
    by_contra hn
    exact (mem_support_iff.mp he) (hp.coeff_eq_zero hn)
  let w (e : I →₀ ℕ) (he : e ∈ p.support) := Classical.choose (hword e he)
  let A : Tensor K (Fin d) I :=
    ∑ e : p.support, Pi.single (w e.1 e.2) (coeff e.1 p)
  refine ⟨A,?_⟩
  simp only [A, map_sum, diagonal, Fintype.linearCombination_apply_single]
  have hh (e : p.support) : (coeff e.1 p) • wordForm (K := K) (w e.1 e.2) =
      monomial e.1 (coeff e.1 p) := by
    rw [Classical.choose_spec (hword e.1 e.2), smul_monomial, smul_eq_mul, mul_one]
  simp_rw [hh]
  rw [← Finset.sum_attach]
  exact (p.as_sum).symm

/-- The uniform cyclic orbit average has the common gradient
contraction. This gives a concrete mean lift, without polarization. -/
theorem actual_mean_lift (d : ℕ) (p : R) (hp : p.IsHomogeneous (d+1)) :
    ∃ A : Tensor K (Fin (d+1)) I, ∀ j a,
      joint A j a = (((d+1 : ℕ) : K)⁻¹) • pderiv a p := by
  classical
  obtain ⟨B,hB⟩ := diagonal_surjective (d+1) p hp
  let A : Tensor K (Fin (d+1)) I :=
    (((d+1 : ℕ) : K)⁻¹) •
      ∑ j : Fin (d+1), permTensor (Equiv.addRight j) B
  refine ⟨A,fun j a => ?_⟩
  simp only [A, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, actual_permute]
  have hh : (∑ k : Fin (d+1), joint B ((Equiv.addRight k) j) a) =
      ∑ k : Fin (d+1), joint B k a := by
    exact (Equiv.addLeft j).sum_comp (fun k => joint B k a)
  rw [hh, actual_derivative, hB]

end
end Eigencompatibility.Concrete

#print axioms Eigencompatibility.Concrete.actual_dot
#print axioms Eigencompatibility.Concrete.actual_derivative
#print axioms Eigencompatibility.Concrete.actual_permute
#print axioms Eigencompatibility.Concrete.diagonal_surjective
#print axioms Eigencompatibility.Concrete.actual_mean_lift
