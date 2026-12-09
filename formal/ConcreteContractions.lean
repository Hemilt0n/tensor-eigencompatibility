import Mathlib

/-! Ordered-word coefficient tensors.  This is a concrete realization
of the tensor product, with no assumed contraction identities. -/
namespace Eigencompatibility.Concrete
noncomputable section
open scoped BigOperators Classical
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
    exact Finset.mul_prod_erase (Finset.univ : Finset J) (fun k => (X (w k) : R)) (Finset.mem_univ j)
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
        aesop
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
  apply Finset.sum_congr rfl
  intro w _
  exact ((pderiv a).map_smul _ _).symm

theorem wordForm_perm (p : Equiv.Perm J) (w : J → I) :
    wordForm (K := K) (w ∘ p) = wordForm w := by
  exact Equiv.prod_comp p (fun j => (X (w j) : R))

theorem wordField_perm (p : Equiv.Perm J) (w : J → I) (j : J) (a : I) :
    wordField (K := K) (w ∘ p) j a = wordField w (p j) a := by
  classical
  simp only [wordField, Function.comp_apply]
  split_ifs <;> try rfl
  apply mul_left_cancel₀ (X_ne_zero (w (p j)))
  have h₁ := Finset.mul_prod_erase (Finset.univ : Finset J)
    (fun k => (X (w (p k)) : R)) (Finset.mem_univ j)
  have h₂ := Finset.mul_prod_erase (Finset.univ : Finset J)
    (fun k => (X (w k) : R)) (Finset.mem_univ (p j))
  rw [h₁,h₂]
  exact Equiv.prod_comp p (fun k => (X (w k) : R))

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
    let e : Fin (i ::ₘ s).card ≃ Fin (s.card+1) := finCongr (Multiset.card_cons _ _)
    let v : Fin (s.card+1) → I := Fin.cons i w
    refine ⟨fun j => v (e j), ?_⟩
    rw [Equiv.prod_comp e (fun j => (X (v j) : R))]
    simp [v, Fin.prod_univ_succ, hw]

theorem monomial_word (e : I →₀ ℕ) (d : ℕ) (h : e.degree = d) :
    ∃ w : Fin d → I, wordForm (K := K) w = monomial e 1 := by
  classical
  have hc : e.toMultiset.card = d := by
    rw [Finsupp.card_toMultiset]
    exact h
  have hprod : (e.toMultiset.map (X : I → R)).prod = monomial e 1 := by
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      monic_monomial_eq]
  obtain ⟨w,hw⟩ := multiset_word (K := K) e.toMultiset
  let b : Fin d ≃ Fin e.toMultiset.card := finCongr hc.symm
  refine ⟨fun j => w (b j), ?_⟩
  unfold wordForm
  rw [Equiv.prod_comp b (fun j => (X (w j) : R)), hw, hprod]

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
  change (∑ e ∈ p.support.attach, monomial e.1 (coeff e.1 p)) = p
  exact (Finset.sum_attach p.support (fun e => monomial e (coeff e p))).trans (p.as_sum).symm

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
    exact Equiv.sum_comp (Equiv.addLeft j) (fun k => joint B k a)
  rw [hh, actual_derivative, hB]

end
end Eigencompatibility.Concrete

#print axioms Eigencompatibility.Concrete.actual_dot
#print axioms Eigencompatibility.Concrete.actual_derivative
#print axioms Eigencompatibility.Concrete.actual_permute
#print axioms Eigencompatibility.Concrete.diagonal_surjective
#print axioms Eigencompatibility.Concrete.actual_mean_lift

namespace Eigencompatibility.Concrete
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
variable {K I : Type*} [Field K] [CharZero K] [Fintype I]
local notation "R" => MvPolynomial I K

theorem wordField_first (d : ℕ) (a b : I) (w : Fin d → I) :
    wordField (K := K) (Fin.cons a w) 0 b =
      if a = b then wordForm w else 0 := by
  classical
  letI : DecidableEq (Fin (d+1)) := Classical.decEq _
  simp only [wordField, Fin.cons_zero]
  split_ifs <;> try rfl
  let v : Fin (d+1) → I := Fin.cons a w
  change (∏ k ∈ (Finset.univ : Finset (Fin (d+1))).erase 0, (X (v k) : R)) = wordForm (K := K) w
  apply mul_left_cancel₀ (X_ne_zero a)
  have hh := Finset.mul_prod_erase (Finset.univ : Finset (Fin (d+1)))
    (fun k => (X (v k) : R)) (Finset.mem_univ 0)
  have hv0 : v 0 = a := rfl
  rw [hv0] at hh
  rw [hh, wordForm, Fin.prod_univ_succ]
  simp [v]

/-- Arbitrary homogeneous vector fields occur as a concrete contraction. -/
theorem first_mode_surjective (d : ℕ) (G : I → R)
    (hG : ∀ a, (G a).IsHomogeneous d) :
    ∃ A : Tensor K (Fin (d+1)) I, ∀ a, joint A 0 a = G a := by
  classical
  have hw (a : I) (e : I →₀ ℕ) (he : e ∈ (G a).support) :
      ∃ w : Fin d → I, wordForm (K := K) w = monomial e 1 := by
    apply monomial_word e d
    by_contra hn
    exact (mem_support_iff.mp he) ((hG a).coeff_eq_zero hn)
  let w (a : I) (e : (G a).support) := Classical.choose (hw a e.1 e.2)
  let A : Tensor K (Fin (d+1)) I :=
    ∑ a : I, ∑ e : (G a).support, Pi.single (Fin.cons a (w a e)) (coeff e.1 (G a))
  refine ⟨A, fun b => ?_⟩
  simp only [A, map_sum, joint, Fintype.linearCombination_apply_single,
    Finset.sum_apply, Pi.smul_apply, wordField_first]
  rw [Finset.sum_eq_single b]
  · simp only [if_pos rfl]
    have hh (e : (G b).support) :
        coeff e.1 (G b) • wordForm (K := K) (w b e) =
          monomial e.1 (coeff e.1 (G b)) := by
      rw [Classical.choose_spec (hw b e.1 e.2), smul_monomial, smul_eq_mul, mul_one]
    calc
      (∑ e : (G b).support, coeff e.1 (G b) • wordForm (K := K) (w b e)) =
        ∑ e : (G b).support, monomial e.1 (coeff e.1 (G b)) := by
          apply Finset.sum_congr rfl
          intro e _
          exact hh e
      _ = G b :=
        (Finset.sum_coe_sort (G b).support (fun e => monomial e (coeff e (G b)))).trans ((G b).as_sum).symm
  · intro a _ hab
    simp [hab]
  · simp

theorem any_mode_surjective (d : ℕ) (j : Fin (d+1)) (G : I → R)
    (hG : ∀ a, (G a).IsHomogeneous d) :
    ∃ A : Tensor K (Fin (d+1)) I, ∀ a, joint A j a = G a := by
  classical
  obtain ⟨B,hB⟩ := first_mode_surjective d G hG
  refine ⟨permTensor (Equiv.swap 0 j) B,fun a => ?_⟩
  rw [actual_permute, Equiv.swap_apply_right, hB]

/-- Average over the actual permutations fixing one distinguished slot.
The distinguished contraction is unchanged and all other slots agree. -/
theorem partial_symmetric_lift (d : ℕ) (j : Fin (d+1)) (G : I → R)
    (hG : ∀ a, (G a).IsHomogeneous d) :
    ∃ A : Tensor K (Fin (d+1)) I,
      (∀ a, joint A j a = G a) ∧
      (∀ k l : Fin (d+1), k ≠ j → l ≠ j → ∀ a, joint A k a = joint A l a) := by
  classical
  obtain ⟨B,hB⟩ := any_mode_surjective d j G hG
  let T := {p : Equiv.Perm (Fin (d+1)) // p j = j}
  letI : Fintype T := Fintype.ofFinite T
  let A : Tensor K (Fin (d+1)) I :=
    ((Fintype.card T : K)⁻¹) • ∑ p : T, permTensor p.1 B
  have hpos : 0 < Fintype.card T :=
    Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _, rfl⟩⟩
  have hcard : (Fintype.card T : K) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  refine ⟨A,?_,?_⟩
  · intro a
    simp only [A, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, actual_permute]
    have hp (p : T) : joint B (p.1 j) a = G a := by rw [p.2, hB]
    simp_rw [hp]
    have hcs : (Fintype.card T) • G a = (Fintype.card T : K) • G a := by
      simp only [Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_const, Finset.card_univ, hcs,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro k l hk hl a
    simp only [A, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, actual_permute]
    let swapRight (p : T) : T :=
      ⟨(Equiv.swap k l).trans p.1, by
        change p.1 ((Equiv.swap k l) j) = j
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm hl), p.2]⟩
    have hInv (p : T) : swapRight (swapRight p) = p := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      change p.1 ((Equiv.swap k l) ((Equiv.swap k l) i)) = p.1 i
      simp
    let e : T ≃ T := ⟨swapRight,swapRight,hInv,hInv⟩
    have hh := Equiv.sum_comp e (fun p : T => joint B (p.1 k) a)
    have hh' (p : T) : joint B ((e p).1 k) a = joint B (p.1 l) a := by
      change joint B (p.1 ((Equiv.swap k l) k)) a = _
      rw [Equiv.swap_apply_left]
    simp only [hh'] at hh
    rw [hh]

/-- Normalized tangential lift, exactly the concrete column identity
needed by the earlier abstract realization theorem. -/
theorem normalized_tangent_lift (d : ℕ) (hd : 0 < d)
    (j : Fin (d+1)) (G : I → R)
    (hG : ∀ a, (G a).IsHomogeneous d)
    (ht : ∑ a : I, X a * G a = 0) :
    ∃ A : Tensor K (Fin (d+1)) I, ∀ k a,
      joint A k a = (if j = k then G a else 0) -
        (((d+1 : ℕ) : K)⁻¹) • G a := by
  classical
  obtain ⟨B,hB,hsym⟩ := partial_symmetric_lift d j G hG
  have hf : diagonal B = 0 := by
    rw [← actual_dot B j]
    simp_rw [hB]
    exact ht
  have hdK : (d : K) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hmK : ((d+1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hother (k : Fin (d+1)) (hk : k ≠ j) (a : I) :
      joint B k a = -(d : K)⁻¹ • G a := by
    have hh := actual_derivative B a
    rw [hf, map_zero] at hh
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hB] at hh
    have hs : (∑ l ∈ (Finset.univ : Finset (Fin (d+1))).erase j, joint B l a) =
        ∑ _l ∈ (Finset.univ : Finset (Fin (d+1))).erase j, joint B k a := by
      apply Finset.sum_congr rfl
      intro l hl
      exact hsym l k (Finset.mem_erase.mp hl).1 hk a
    rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin] at hh
    simp only [Nat.add_sub_cancel] at hh
    have hcs : d • joint B k a = (d : K) • joint B k a := by
      simp only [Nat.cast_smul_eq_nsmul]
    rw [hcs] at hh
    have hneg : (d : K) • joint B k a = -G a := eq_neg_of_add_eq_zero_left hh
    have h := congrArg (fun r : R => (d : K)⁻¹ • r) hneg
    simpa [smul_smul, hdK, smul_neg, neg_smul] using h
  refine ⟨((d : K) * (((d+1 : ℕ) : K)⁻¹)) • B,fun k a => ?_⟩
  simp only [map_smul, Pi.smul_apply]
  by_cases hk : k = j
  · subst k
    rw [hB, if_pos rfl]
    have hm : (d : K) + 1 ≠ 0 := by simpa only [Nat.cast_add, Nat.cast_one] using hmK
    have hc : (d : K) * (((d+1 : ℕ) : K)⁻¹) = 1 - (((d+1 : ℕ) : K)⁻¹) := by
      push_cast
      field_simp [hm] <;> ring
    rw [hc, sub_smul, one_smul]
  · rw [hother k hk, if_neg (Ne.symm hk), zero_sub, smul_smul, ← neg_smul]
    have hm : (d : K) + 1 ≠ 0 := by simpa only [Nat.cast_add, Nat.cast_one] using hmK
    have hc : (d : K) * (((d+1 : ℕ) : K)⁻¹) * (-(d : K)⁻¹) = -(((d+1 : ℕ) : K)⁻¹) := by
      push_cast
      field_simp [hdK,hm] <;> ring
    rw [hc]

/-- Concrete realization of every compatible family of contractions.
The mean part is a cyclic orbit average. The zero-sum part is built
from actual partially symmetric coefficient tensors. -/
theorem actual_compatible_realization (d : ℕ) (hd : 0 < d)
    (f : R) (hf : f.IsHomogeneous (d+1))
    (G : Fin (d+1) → I → R)
    (hG : ∀ j a, (G j a).IsHomogeneous d)
    (ht : ∀ j, ∑ a : I, X a * G j a = 0)
    (hs : ∀ a, ∑ j, G j a = 0) :
    ∃ A : Tensor K (Fin (d+1)) I, ∀ j a,
      joint A j a = (((d+1 : ℕ) : K)⁻¹) • pderiv a f + G j a := by
  classical
  obtain ⟨S,hS⟩ := actual_mean_lift d f hf
  choose B hB using fun j => normalized_tangent_lift d hd j (G j) (hG j) (ht j)
  refine ⟨S + ∑ j, B j,fun j a => ?_⟩
  simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply, hS, hB]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hs, smul_zero, sub_zero]
  simp

end
end Eigencompatibility.Concrete

#print axioms Eigencompatibility.Concrete.first_mode_surjective
#print axioms Eigencompatibility.Concrete.partial_symmetric_lift
#print axioms Eigencompatibility.Concrete.normalized_tangent_lift
#print axioms Eigencompatibility.Concrete.actual_compatible_realization
