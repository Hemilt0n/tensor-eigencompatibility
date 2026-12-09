import Eigencompatibility
import AlgebraicKernel
import ConcreteContractions

/-! Concrete Fourier realization and the kernel of all mode wedge equations. -/
namespace Eigencompatibility.Concrete
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
variable {K I : Type*} [Field K] [CharZero K] [Fintype I]
local notation "R" => MvPolynomial I K

theorem character_sum (d : ℕ) (ω : K) (hω : IsPrimitiveRoot ω (d+1))
    (k : Fin d) :
    (∑ j : Fin (d+1), (ω^k.succ.val)^j.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  apply Eigencompatibility.root_sum_zero
  · apply hω.pow_ne_one_of_pos_of_lt
    · exact Nat.succ_pos _
    · exact k.succ.isLt
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]

/-- All nontrivial characters may be prescribed independently.
The conclusion is the actual inverse Fourier expansion of the
contractions, with an explicitly normalized gradient as zero mode. -/
theorem actual_fourier_synthesis (d : ℕ) (hd : 0 < d)
    (ω : K) (hω : IsPrimitiveRoot ω (d+1))
    (f : R) (hf : f.IsHomogeneous (d+1))
    (H : Fin d → I → R)
    (hH : ∀ k a, (H k a).IsHomogeneous d)
    (ht : ∀ k, ∑ a : I, X a * H k a = 0) :
    ∃ A : Tensor K (Fin (d+1)) I, ∀ j a,
      joint A j a = (((d+1 : ℕ) : K)⁻¹) • pderiv a f +
        ∑ k : Fin d, (ω^k.succ.val)^j.val • H k a := by
  let G (j : Fin (d+1)) (a : I) : R :=
    ∑ k : Fin d, (ω^k.succ.val)^j.val • H k a
  have hG (j : Fin (d+1)) (a : I) : (G j a).IsHomogeneous d := by
    apply IsHomogeneous.sum
    intro k _
    rw [smul_eq_C_mul]
    exact (hH k a).C_mul _
  have hGt (j : Fin (d+1)) : ∑ a : I, X a * G j a = 0 := by
    simp only [G, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, ht, smul_zero, Finset.sum_const_zero]
  have hGs (a : I) : ∑ j : Fin (d+1), G j a = 0 := by
    simp only [G]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, character_sum d ω hω, zero_smul, Finset.sum_const_zero]
  exact actual_compatible_realization d hd f hf G hG hGt hGs

/-- The Fourier coefficients in an inverse expansion really are
recoverable by the finite Fourier transform. -/
theorem character_orthogonality (d : ℕ) (ω : K) (hω : IsPrimitiveRoot ω (d+1))
    (l k : Fin (d+1)) :
    (∑ j : Fin (d+1), ((ω^l.val)⁻¹ * ω^k.val)^j.val) =
      if l = k then ((d+1 : ℕ) : K) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (Nat.succ_ne_zero d)
  have hpow (a : ℕ) : (ω^a)^(d+1) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  by_cases h : l = k
  · subst k
    simp [inv_mul_cancel₀ (pow_ne_zero _ hω0), Nat.cast_succ]
  · rw [if_neg h, Fin.sum_univ_eq_sum_range]
    apply Eigencompatibility.root_sum_zero
    · intro he
      have he' := congrArg (fun z : K => ω^l.val * z) he
      have hh : ω^k.val = ω^l.val := by
        simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hω0), one_mul, mul_one] using he'
      exact h (Fin.ext (hω.pow_inj l.isLt k.isLt hh.symm))
    · rw [mul_pow, inv_pow, hpow, hpow]
      simp

theorem recover_fourier_coefficients (d : ℕ) (ω : K)
    (hω : IsPrimitiveRoot ω (d+1)) (H : Fin (d+1) → R) (l : Fin (d+1)) :
    (((d+1 : ℕ) : K)⁻¹) •
      (∑ j : Fin (d+1), ((ω^l.val)⁻¹)^j.val •
        (∑ k : Fin (d+1), (ω^k.val)^j.val • H k)) = H l := by
  have hm : ((d+1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have hinner : (∑ j : Fin (d+1), ((ω^l.val)⁻¹)^j.val •
      (∑ k : Fin (d+1), (ω^k.val)^j.val • H k)) =
      ((d+1 : ℕ) : K) • H l := by
    simp_rw [Finset.smul_sum, smul_smul, ← mul_pow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, character_orthogonality d ω hω]
    simp
  rw [hinner, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- In the common wedge kernel, all actual mode contractions are equal
to the same radial field; their common diagonal is a radial-gradient
form. No tensor-to-polynomial realization hypothesis is needed. -/
theorem actual_common_kernel_radial [Nontrivial I] (d : ℕ)
    (A : Tensor K (Fin (d+1)) I)
    (h : ∀ j a b, X a * joint A j b = X b * joint A j a) :
    ∃ p : R, (∀ j a, joint A j a = X a * p) ∧
      (∀ a b, X a * pderiv b (diagonal A) = X b * pderiv a (diagonal A)) := by
  have hex (j : Fin (d+1)) := wedge_radial (joint A j) (h j)
  choose P hP using hex
  have hdiag (j : Fin (d+1)) : (quad : R) * P j = diagonal A := by
    rw [← actual_dot A j]
    simp_rw [hP j, ← mul_assoc, ← pow_two]
    exact (Finset.sum_mul _ _ _).symm
  have heq (j : Fin (d+1)) : P j = P 0 :=
    mul_left_cancel₀ quad_nonzero ((hdiag j).trans (hdiag 0).symm)
  have hall (j : Fin (d+1)) (a : I) : joint A j a = X a * P 0 := by rw [hP j,heq j]
  refine ⟨P 0, hall, fun a b => ?_⟩
  rw [← actual_derivative A a, ← actual_derivative A b]
  simp_rw [hall]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The actual diagonal contraction is homogeneous of the tensor order. -/
theorem actual_diagonal_homogeneous (d : ℕ) (A : Tensor K (Fin (d+1)) I) :
    (diagonal A).IsHomogeneous (d+1) := by
  simp only [diagonal, Fintype.linearCombination_apply]
  apply IsHomogeneous.sum
  intro w _
  rw [smul_eq_C_mul]
  apply IsHomogeneous.C_mul
  have hh := IsHomogeneous.prod (Finset.univ : Finset (Fin (d+1)))
    (fun j => (X (w j) : R)) (fun _ => 1)
    (fun j _ => isHomogeneous_X K (w j))
  simpa [wordForm] using hh

/-- In odd order, the concrete common wedge kernel equals the
invisible contraction subspace. -/
theorem actual_common_kernel_odd [Nontrivial I] (d : ℕ)
    (ho : (d+1) % 2 = 1) (A : Tensor K (Fin (d+1)) I) :
    (∀ j a b, X a * joint A j b = X b * joint A j a) ↔
      ∀ j a, joint A j a = 0 := by
  constructor
  · intro h
    obtain ⟨p,hp,hgrad⟩ := actual_common_kernel_radial d A h
    have hz := radial_gradient_odd (d+1) (diagonal A)
      (actual_diagonal_homogeneous d A) hgrad ho
    have hqp : (quad : R) * p = 0 := by
      rw [quad, Finset.sum_mul, ← hz, ← actual_dot A (0 : Fin (d+1))]
      simp_rw [hp, pow_two, mul_assoc]
    have hp0 : p = 0 := (mul_eq_zero.mp hqp).resolve_left quad_nonzero
    simp [hp,hp0]
  · intro h j a b
    simp [h]

/-- In positive even order, the only visible common-kernel direction
is the field x times a power of the quadratic form. -/
theorem actual_common_kernel_even [Nontrivial I] (d k : ℕ)
    (hm : d+1 = 2*(k+1)) (A : Tensor K (Fin (d+1)) I) :
    (∀ j a b, X a * joint A j b = X b * joint A j a) ↔
      ∃ c : K, ∀ j a, joint A j a = C c * X a * quad^k := by
  constructor
  · intro h
    obtain ⟨p,hp,hgrad⟩ := actual_common_kernel_radial d A h
    have hf : (diagonal A).IsHomogeneous (2*(k+1)) :=
      (congrArg (fun t : ℕ => (diagonal A).IsHomogeneous t) hm).mp
        (actual_diagonal_homogeneous d A)
    obtain ⟨c,hc⟩ := radial_gradient_even (k+1) (diagonal A) hf hgrad
    have hqp : (quad : R) * p = diagonal A := by
      rw [quad, Finset.sum_mul, ← actual_dot A (0 : Fin (d+1))]
      simp_rw [hp, pow_two, mul_assoc]
    have hqp' : (quad : R) * p = quad * (C c * quad^k) := by
      rw [hqp,hc,pow_succ]
      ring
    have hp' := mul_left_cancel₀ quad_nonzero hqp'
    refine ⟨c,fun j a => ?_⟩
    rw [hp,hp']
    ring
  · rintro ⟨c,hc⟩ j a b
    rw [hc,hc]
    ring

end
end Eigencompatibility.Concrete

#print axioms Eigencompatibility.Concrete.actual_fourier_synthesis
#print axioms Eigencompatibility.Concrete.recover_fourier_coefficients
#print axioms Eigencompatibility.Concrete.actual_common_kernel_radial

#print axioms Eigencompatibility.Concrete.actual_common_kernel_odd
#print axioms Eigencompatibility.Concrete.actual_common_kernel_even
