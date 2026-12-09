import Mathlib

/-! Concrete polynomial lemmas used in Sections 2--3 of v0.6.
This file is independent of the abstract rank model. -/
open scoped BigOperators
open MvPolynomial
namespace Eigencompatibility
noncomputable section

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
local notation "R" => MvPolynomial ι K

theorem exp_degree_sum (e : ι →₀ ℕ) : e.degree = ∑ i, e i := by
  classical
  change (e.sum fun _ n => n) = _
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem hom_coeff_degree {p : R} {d : ℕ} (hp : p.IsHomogeneous d)
    (e : ι →₀ ℕ) (he : coeff e p ≠ 0) : e.degree = d := by
  by_contra hn
  exact he (hp.coeff_eq_zero hn)

theorem hom_of_coeff_degree {p : R} {d : ℕ}
    (h : ∀ e, coeff e p ≠ 0 → e.degree = d) : p.IsHomogeneous d := by
  intro e he
  rw [← Finsupp.degree_eq_weight_one]
  exact h e he

/-- Coefficient criterion for divisibility by a variable. -/
theorem variable_dvd_iff (i : ι) (p : R) :
    X i ∣ p ↔ ∀ e : ι →₀ ℕ, e i = 0 → coeff e p = 0 := by
  classical
  constructor
  · rintro ⟨r,rfl⟩ e he
    rw [coeff_X_mul', if_neg]
    simpa [Finsupp.mem_support_iff, he]
  · intro h
    rw [X_dvd_iff_modMonomial_eq_zero]
    ext e
    simp only [coeff_zero]
    by_cases he : Finsupp.single i 1 ≤ e
    · exact coeff_modMonomial_of_le _ he
    · rw [coeff_modMonomial_of_not_le _ he]
      apply h
      rw [Finsupp.single_le_iff] at he
      omega

/-- The wedge kernel consists exactly of radial fields. -/
theorem wedge_radial [Nontrivial ι] (G : ι → R)
    (hw : ∀ i j, X i * G j = X j * G i) :
    ∃ p : R, ∀ i, G i = X i * p := by
  classical
  have hd (i : ι) : X i ∣ G i := by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [variable_dvd_iff]
    intro e he
    have h := congrArg (coeff (Finsupp.single j 1 + e)) (hw i j)
    rw [coeff_X_mul] at h
    have hnot : i ∉ (Finsupp.single j 1 + e).support := by
      simp [Finsupp.mem_support_iff, Finsupp.single_apply, hj, he]
    rw [coeff_X_mul', if_neg hnot] at h
    exact h.symm
  choose P hP using hd
  let a : ι := Classical.choice (inferInstance : Nonempty ι)
  refine ⟨P a, fun i => ?_⟩
  have hh := hw a i
  rw [hP i, hP a] at hh
  have heq : (X a * X i) * P i = (X a * X i) * P a := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hc : P i = P a := mul_left_cancel₀ (mul_ne_zero (X_ne_zero a) (X_ne_zero i)) heq
  rw [hP i, hc]

/-- Homogeneity after dividing out a variable; also detects degree zero. -/
theorem radial_factor_degree (i : ι) (p : R) (d : ℕ)
    (h : (X i * p).IsHomogeneous d) (hp : p ≠ 0) :
    0 < d ∧ p.IsHomogeneous (d-1) := by
  classical
  have he (e : ι →₀ ℕ) (hc : coeff e p ≠ 0) : 1+e.degree = d := by
    have hx : coeff (Finsupp.single i 1 + e) (X i * p) ≠ 0 := by simpa using hc
    have ht := hom_coeff_degree h _ hx
    simpa only [Finsupp.degree_add, Finsupp.degree_single] using ht
  obtain ⟨e, he'⟩ := exists_coeff_ne_zero hp
  have ht := he e he'
  refine ⟨by omega, hom_of_coeff_degree (fun f hf => ?_)⟩
  have hh := he f hf
  omega

def quad : R := ∑ i : ι, X i ^ 2

theorem quad_nonzero [Nonempty ι] : (quad : R) ≠ 0 := by
  classical
  let j : ι := Classical.choice (inferInstance : Nonempty ι)
  intro he
  have h := congrArg (MvPolynomial.eval (fun i : ι => if i = j then (1 : K) else 0)) he
  have hs : (∑ i : ι, (if i = j then (1 : K) else 0)^2) = 1 := by simp
  have hz : (∑ i : ι, (if i = j then (1 : K) else 0)^2) = 0 := by
    simpa only [quad, map_sum, map_pow, MvPolynomial.eval_X, map_zero] using h
  exact one_ne_zero (hs.symm.trans hz)

theorem quad_hom : (quad : R).IsHomogeneous 2 := by
  classical
  unfold quad
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 2)

theorem pderiv_quad (i : ι) : pderiv i (quad : R) = 2 * X i := by
  classical
  unfold quad
  rw [map_sum]
  have hh (j : ι) : pderiv i ((X j : R)^2) =
      if j = i then 2 * X j else 0 := by
    by_cases h : j = i
    · subst j
      simp [pderiv_pow]
    · simp [pderiv_pow, pderiv_X_of_ne h, h]
  simp_rw [hh]
  simp

/-- An algebraic proof of the odd/even radial-gradient classification.
No connectedness or differential topology is assumed. -/
theorem radial_gradient_classification [Nontrivial ι] (d : ℕ) (f : R)
    (hf : f.IsHomogeneous d)
    (hw : ∀ i j, X i * pderiv j f = X j * pderiv i f) :
    f = 0 ∨ ∃ (k : ℕ) (c : K), d = 2*k ∧ f = C c * quad ^ k := by
  classical
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hd : d = 0
    · right
      refine ⟨0, coeff 0 f, by omega, ?_⟩
      rw [pow_zero, mul_one]
      ext e
      by_cases he : e = 0
      · simp [he]
      · have hdeg : e.degree ≠ d := by
          rw [hd, Finsupp.degree_eq_zero_iff]
          exact he
        rw [hf.coeff_eq_zero hdeg, coeff_C, if_neg (Ne.symm he)]
    · obtain ⟨p, hp⟩ := wedge_radial (fun i => pderiv i f) hw
      have he : (quad : R) * p = d • f := by
        rw [← hf.sum_X_mul_pderiv, quad, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [hp i]
        ring
      by_cases hp0 : p = 0
      · left
        have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
        have hz : (d : K) • f = 0 := by
          simpa [hp0, Nat.cast_smul_eq_nsmul] using he.symm
        exact (smul_eq_zero.mp hz).resolve_left hdK
      · let a : ι := Classical.choice (inferInstance : Nonempty ι)
        have hhom := hf.pderiv (i := a)
        rw [hp a] at hhom
        obtain ⟨hpos, hpHom⟩ := radial_factor_degree a p (d-1) hhom hp0
        have hd2 : 2 ≤ d := by omega
        have hpHom' : p.IsHomogeneous (d-2) := by
          convert hpHom using 1 <;> omega
        have hwP : ∀ i j, X i * pderiv j p = X j * pderiv i p := by
          intro i j
          have hi := congrArg (pderiv i) he
          have hj := congrArg (pderiv j) he
          simp only [pderiv_mul, pderiv_quad, map_nsmul, nsmul_eq_mul] at hi hj
          have hc : (quad : R) * (X i * pderiv j p - X j * pderiv i p) = 0 := by
            linear_combination X i * hj - X j * hi + (d : R) * hw i j
          exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left quad_nonzero)
        rcases ih (d-2) (by omega) p hpHom' hwP with hzero | ⟨k,c,hk,hpc⟩
        · exact (hp0 hzero).elim
        · right
          have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
          have hs : (d : K) • f = (quad : R) * p := by
            simpa only [Nat.cast_smul_eq_nsmul] using he.symm
          have hfs : f = ((d : K)⁻¹) • ((quad : R) * p) := by
            have h := congrArg (fun r : R => ((d : K)⁻¹) • r) hs
            simpa [smul_smul, hdK] using h
          refine ⟨k+1, (d : K)⁻¹*c, by omega, ?_⟩
          rw [hfs, hpc, smul_eq_C_mul, map_mul, pow_succ]
          ring

/-- Odd homogeneous degree forces the radial-gradient form to vanish. -/
theorem radial_gradient_odd [Nontrivial ι] (d : ℕ) (f : R)
    (hf : f.IsHomogeneous d)
    (hw : ∀ i j, X i * pderiv j f = X j * pderiv i f)
    (hodd : d % 2 = 1) : f = 0 := by
  rcases radial_gradient_classification d f hf hw with h | ⟨k,c,hk,_⟩
  · exact h
  · omega

theorem radial_gradient_even [Nontrivial ι] (k : ℕ) (f : R)
    (hf : f.IsHomogeneous (2*k))
    (hw : ∀ i j, X i * pderiv j f = X j * pderiv i f) :
    ∃ c : K, f = C c * quad ^ k := by
  rcases radial_gradient_classification (2*k) f hf hw with h | ⟨l,c,hl,h⟩
  · exact ⟨0, by simp [h]⟩
  · have he : l = k := by omega
    exact ⟨c, by simpa [he] using h⟩

theorem quad_power_radial (k : ℕ) (c : K) (i j : ι) :
    X i * pderiv j (C c * (quad : R)^k) =
    X j * pderiv i (C c * (quad : R)^k) := by
  simp only [pderiv_C_mul, pderiv_pow, pderiv_quad]
  ring

end
end Eigencompatibility

#print axioms Eigencompatibility.wedge_radial
#print axioms Eigencompatibility.radial_gradient_classification
#print axioms Eigencompatibility.radial_gradient_odd
#print axioms Eigencompatibility.radial_gradient_even
#print axioms Eigencompatibility.quad_power_radial
