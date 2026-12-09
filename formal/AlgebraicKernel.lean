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
  change Finsupp.weight (fun _ : ι => (1 : ℕ)) e = d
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
          intro h
          exact he ((Finsupp.degree_eq_zero_iff e).mp (h.trans hd))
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
          simp only [pderiv_mul, pderiv_quad, map_nsmul] at hi hj
          simp only [nsmul_eq_mul] at hi hj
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

/-! Unit-root-grid reconstruction. The coefficient exclusion step is
Alon's combinatorial Nullstellensatz in mathlib, not an assumed
interpolation axiom. -/
namespace Eigencompatibility
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
local notation "R" => MvPolynomial ι K

theorem pure_exponent (e : ι →₀ ℕ) (a : ι) (d : ℕ)
    (hd : e.degree = d) (ha : d ≤ e a) :
    e = Finsupp.single a d := by
  classical
  rw [exp_degree_sum] at hd
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset ι))
    (f := fun i => e i) (Finset.mem_univ a)
  change (∑ i ∈ (Finset.univ : Finset ι).erase a, e i) + e a = ∑ i : ι, e i at hs
  have hv : e a = d := by omega
  have hzero : (∑ i ∈ (Finset.univ : Finset ι).erase a, e i) = 0 := by omega
  ext i
  by_cases hi : i = a
  · simp [hi, hv]
  · have hle : e i ≤ ∑ j ∈ (Finset.univ : Finset ι).erase a, e j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (e j))
        (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    have hz : e i = 0 := by omega
    simp [Finsupp.single_apply, hi, Ne.symm hi, hz]

theorem exp_le_degree (e : ι →₀ ℕ) (i : ι) : e i ≤ e.degree := by
  rw [exp_degree_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)

theorem single_exponent_ne {i j : ι} (hij : i ≠ j) {d : ℕ} (hd : 0 < d) :
    Finsupp.single i d ≠ Finsupp.single j d := by
  classical
  intro he
  have hh := congrArg (fun a : ι →₀ ℕ => a i) he
  simp [Finsupp.single_apply, hij, Ne.symm hij] at hh
  omega

theorem homogeneous_grid_coeff_zero (p : R) (d : ℕ) (hp : p.IsHomogeneous d)
    (S : ι → Finset K) (hval : ∀ x : ι → K, (∀ i, x i ∈ S i) → eval x p = 0)
    (e : ι →₀ ℕ) (he : ∀ i, e i < (S i).card) :
    coeff e p = 0 := by
  by_contra hc
  have hpn : p ≠ 0 := by
    intro hz
    exact hc (by simp [hz])
  have hd := hom_coeff_degree hp e hc
  obtain ⟨x,hx,hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero p e hc
    ((hp.totalDegree hpn).trans hd.symm) S he
  exact hne (hval x hx)

def basisPoint (j : ι) : ι → K := by
  classical
  exact fun i => if i = j then 1 else 0

theorem eval_monomial_basis (e : ι →₀ ℕ) (c : K) (j : ι) (d : ℕ)
    (he : e.degree = d) :
    eval (basisPoint j) (monomial e c) =
      (if e = Finsupp.single j d then c else 0) := by
  classical
  by_cases hs : e = Finsupp.single j d
  · subst e
    simp [eval_monomial, basisPoint, Finsupp.prod_single_index]
  · rw [if_neg hs, eval_monomial]
    have hex : ∃ i, i ≠ j ∧ e i ≠ 0 := by
      by_contra! hh
      have hf : e = Finsupp.single j (e j) := by
        ext i
        by_cases hi : i = j
        · simp [hi]
        · simp [Finsupp.single_apply, hi, Ne.symm hi, hh i hi]
      have hdeg := congrArg Finsupp.degree hf
      simp only [Finsupp.degree_single, he] at hdeg
      exact hs (by rw [hf, ← hdeg])
    obtain ⟨i,hij,hi⟩ := hex
    have hmem : i ∈ e.support := Finsupp.mem_support_iff.mpr hi
    have hp : (e.prod fun a k => (basisPoint j a : K)^k) = 0 := by
      unfold Finsupp.prod
      apply Finset.prod_eq_zero hmem
      simp [basisPoint, hij, zero_pow hi]
    rw [hp, mul_zero]

theorem eval_hom_basis (p : R) (d : ℕ) (hp : p.IsHomogeneous d) (j : ι) :
    eval (basisPoint j) p = coeff (Finsupp.single j d) p := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  calc
    (∑ e ∈ p.support, eval (basisPoint j) (monomial e (coeff e p))) =
      ∑ e ∈ p.support, if e = Finsupp.single j d then coeff e p else 0 := by
        apply Finset.sum_congr rfl
        intro e he
        have hh := eval_monomial_basis (K := K) e (coeff e p) j d
          (hom_coeff_degree hp e (mem_support_iff.mp he))
        by_cases hs : e = Finsupp.single j d
        · simp only [if_pos hs] at hh ⊢
          exact hh
        · simp only [if_neg hs] at hh ⊢
          exact hh
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact (not_mem_support_iff.mp h).symm

def rootGrid (d : ℕ) : Finset K := by
  classical
  exact insert 0 (Polynomial.nthRootsFinset d (1 : K))

theorem rootGrid_card {d : ℕ} {z : K} (hz : IsPrimitiveRoot z d) :
    (rootGrid (K := K) d).card = d+1 := by
  classical
  have h : (0 : K) ∉ Polynomial.nthRootsFinset d (1 : K) :=
    fun hm => Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero hm rfl
  simp [rootGrid, h, hz.card_nthRootsFinset]

theorem rootGrid_zero (d : ℕ) : (0 : K) ∈ rootGrid d := by
  classical simp [rootGrid]

theorem rootGrid_one {d : ℕ} (hd : 0 < d) : (1 : K) ∈ rootGrid d := by
  classical simp [rootGrid, Polynomial.one_mem_nthRootsFinset hd]

/-- First interpolation step: each component is divisible by its own
coordinate if the field is parallel to the point on the split grid. -/
theorem grid_component_divisible (d : ℕ) (hd : 0 < d) (z : K)
    (hz : IsPrimitiveRoot z d) (G : ι → R)
    (hG : ∀ i, (G i).IsHomogeneous (d+1))
    (hgrid : ∀ x : ι → K, (∀ i, x i ∈ rootGrid d) →
      ∀ i j, x i * eval x (G j) = x j * eval x (G i))
    (i : ι) : X i ∣ G i := by
  classical
  rw [variable_dvd_iff]
  intro e hei
  let S : ι → Finset K := fun j => if j = i then {0} else rootGrid d
  have hSval : ∀ x : ι → K, (∀ j, x j ∈ S j) → eval x (G i) = 0 := by
    intro x hx
    have hxi : x i = 0 := by simpa [S] using hx i
    have hxgrid : ∀ j, x j ∈ rootGrid d := by
      intro j
      by_cases hji : j = i
      · subst j
        rw [hxi]
        exact rootGrid_zero d
      · simpa [S, hji] using hx j
    by_cases hzero : x = 0
    · rw [hzero, eval_zero, constantCoeff_eq]
      apply (hG i).coeff_eq_zero
      simp
    · have hex : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hzero (funext h)
      obtain ⟨j,hj⟩ := hex
      have h := hgrid x hxgrid j i
      rw [hxi, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hj
  by_contra hne
  have hedeg := hom_coeff_degree (hG i) e hne
  have hlt : ∀ j, e j < (S j).card := by
    intro j
    by_cases hji : j = i
    · simp [S, hji, hei]
    · simp only [S, if_neg hji, rootGrid_card hz]
      by_contra! hge
      have hpure := pure_exponent e j (d+1) hedeg hge
      have hpt : ∀ a, (basisPoint j a : K) ∈ S a := by
        intro a
        by_cases hai : a = i
        · subst a
          simp [S, basisPoint, Ne.symm hji]
        · simp only [S, if_neg hai, basisPoint]
          split_ifs
          · exact rootGrid_one hd
          · exact rootGrid_zero d
      have hc := hSval (basisPoint j) hpt
      rw [eval_hom_basis (G i) (d+1) (hG i), ← hpure] at hc
      exact hne hc
  exact hne (homogeneous_grid_coeff_zero (G i) (d+1) (hG i) S hSval e hlt)

/-- Second interpolation step: on the grid with two coordinates
nonzero, the only degree-d homogeneous vanishing polynomial is a
multiple of the difference of their d-th powers. -/
theorem grid_pair_difference (d : ℕ) (hd : 0 < d) (z : K)
    (hz : IsPrimitiveRoot z d) (i j : ι) (hij : i ≠ j) (p : R)
    (hp : p.IsHomogeneous d)
    (hval : ∀ x : ι → K, (∀ a, x a ∈ rootGrid d) →
      x i ≠ 0 → x j ≠ 0 → eval x p = 0) :
    ∃ c : K, p = C c * (X i ^ d - X j ^ d) := by
  classical
  let S : ι → Finset K := fun a =>
    if a = i ∨ a = j then Polynomial.nthRootsFinset d 1 else rootGrid d
  have hSval : ∀ x : ι → K, (∀ a, x a ∈ S a) → eval x p = 0 := by
    intro x hx
    apply hval x
    · intro a
      by_cases ha : a = i ∨ a = j
      · have hm : x a ∈ Polynomial.nthRootsFinset d (1 : K) := by simpa [S, ha] using hx a
        exact Finset.mem_insert_of_mem hm
      · simpa [S, ha] using hx a
    · apply Polynomial.ne_zero_of_mem_nthRootsFinset (one_ne_zero : (1:K) ≠ 0)
      simpa [S] using hx i
    · apply Polynomial.ne_zero_of_mem_nthRootsFinset (one_ne_zero : (1:K) ≠ 0)
      simpa [S] using hx j
  have hsupp (e : ι →₀ ℕ) (he : coeff e p ≠ 0) :
      e = Finsupp.single i d ∨ e = Finsupp.single j d := by
    have hed := hom_coeff_degree hp e he
    by_contra! hbad
    have hlt : ∀ a, e a < (S a).card := by
      intro a
      by_cases ha : a = i ∨ a = j
      · simp only [S, if_pos ha, hz.card_nthRootsFinset]
        by_contra! hge
        have hsingle := pure_exponent e a d hed hge
        rcases ha with h | h
        · exact hbad.1 (by simpa [h] using hsingle)
        · exact hbad.2 (by simpa [h] using hsingle)
      · simp only [S, if_neg ha, rootGrid_card hz]
        have hl := exp_le_degree e a
        omega
    exact he (homogeneous_grid_coeff_zero p d hp S hSval e hlt)
  let ci := coeff (Finsupp.single i d) p
  let cj := coeff (Finsupp.single j d) p
  have hne := single_exponent_ne hij hd
  have hform : p = C ci * X i ^ d + C cj * X j ^ d := by
    ext e
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    by_cases hi : e = Finsupp.single i d
    · subst e
      simp [ci, hne.symm]
    · by_cases hj : e = Finsupp.single j d
      · subst e
        simp [cj, hne]
      · have hc : coeff e p = 0 := by
          by_contra h
          exact (hsupp e h).elim hi hj
        simp [hc, Ne.symm hi, Ne.symm hj]
  have hone : eval (fun _ : ι => (1 : K)) p = 0 :=
    hval _ (fun _ => rootGrid_one hd) one_ne_zero one_ne_zero
  rw [hform] at hone
  have hsum : ci + cj = 0 := by simpa using hone
  have hcj : cj = -ci := eq_neg_of_add_eq_zero_right hsum
  refine ⟨ci, ?_⟩
  rw [hform, hcj, map_neg]
  ring

/-- Complete diagonal-grid reconstruction, conditional only on the
existence of a primitive d-th root in the coefficient field. -/
theorem diagonal_grid_reconstruction [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (z : K) (hz : IsPrimitiveRoot z d) (G : ι → R)
    (hG : ∀ i, (G i).IsHomogeneous (d+1))
    (hgrid : ∀ x : ι → K, (∀ i, x i ∈ rootGrid d) →
      ∀ i j, x i * eval x (G j) = x j * eval x (G i)) :
    ∃ (c : K) (p : R), p.IsHomogeneous d ∧
      ∀ i, G i = C c * X i ^ (d+1) + X i * p := by
  classical
  have hdvd (i : ι) : X i ∣ G i :=
    grid_component_divisible d hd z hz G hG hgrid i
  choose P hP using hdvd
  have hPh (i : ι) : (P i).IsHomogeneous d := by
    by_cases hp0 : P i = 0
    · rw [hp0]
      exact isHomogeneous_zero ι K d
    · have hh := hG i
      rw [hP i] at hh
      obtain ⟨_, hh'⟩ := radial_factor_degree i (P i) (d+1) hh hp0
      simpa using hh'
  have hdiff (i j : ι) (hij : i ≠ j) :
      ∃ c : K, P i - P j = C c * (X i ^ d - X j ^ d) := by
    apply grid_pair_difference d hd z hz i j hij _ ((hPh i).sub (hPh j))
    intro x hx hi hj
    have h := hgrid x hx i j
    rw [hP j, hP i] at h
    simp only [map_mul, eval_X] at h
    have hh : (x i * x j) * eval x (P j) = (x i * x j) * eval x (P i) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    have hh' := mul_left_cancel₀ (mul_ne_zero hi hj) hh
    simp [hh']
  let a : ι := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨b,hba⟩ := exists_ne a
  obtain ⟨c,hc⟩ := hdiff b a hba
  have hall (i : ι) : P i - P a = C c * (X i ^ d - X a ^ d) := by
    by_cases hia : i = a
    · simp [hia]
    · by_cases hib : i = b
      · simpa [hib] using hc
      · obtain ⟨ci,hci⟩ := hdiff i a hia
        obtain ⟨cb,hcb⟩ := hdiff i b hib
        have hh : C ci * ((X i : R)^d-X a^d) -
            C c * (X b^d-X a^d) = C cb * (X i^d-X b^d) := by
          rw [← hci, ← hc, ← hcb]
          ring
        have hcoeff := congrArg (coeff (Finsupp.single a d)) hh
        have hni := single_exponent_ne hia hd
        have hnb := single_exponent_ne hba hd
        have hs : -ci + c = 0 := by
          simpa [coeff_sub, coeff_C_mul, coeff_X_pow, hni, hnb,
            mul_neg, sub_eq_add_neg, add_comm] using hcoeff
        have heq : ci = c := by
          exact neg_injective (by simpa using eq_neg_of_add_eq_zero_left hs)
        simpa [heq] using hci
  refine ⟨c, P a - C c * X a^d, (hPh a).sub ((isHomogeneous_X_pow a d).C_mul c), ?_⟩
  intro i
  rw [hP i]
  have hh := hall i
  rw [pow_succ]
  linear_combination X i * hh

end
end Eigencompatibility

#print axioms Eigencompatibility.homogeneous_grid_coeff_zero
#print axioms Eigencompatibility.grid_component_divisible
#print axioms Eigencompatibility.grid_pair_difference
#print axioms Eigencompatibility.diagonal_grid_reconstruction

namespace Eigencompatibility
noncomputable section
open MvPolynomial
open scoped BigOperators Classical
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
local notation "R" => MvPolynomial ι K

/-- The concrete homogeneous radial-gradient kernel, as a submodule. -/
def radialGradientSpace (d : ℕ) : Submodule K R where
  carrier := {p | p.IsHomogeneous d ∧ ∀ i j, X i * pderiv j p = X j * pderiv i p}
  zero_mem' := by
    constructor
    · exact isHomogeneous_zero ι K d
    · intro i j
      simp
  add_mem' := by
    rintro f g ⟨hf,hfw⟩ ⟨hg,hgw⟩
    constructor
    · exact hf.add hg
    · intro i j
      simp only [map_add, mul_add, hfw i j, hgw i j]
  smul_mem' := by
    rintro c f ⟨hf,hfw⟩
    constructor
    · rw [smul_eq_C_mul]
      exact hf.C_mul c
    · intro i j
      rw [(pderiv j).map_smul, (pderiv i).map_smul, mul_smul_comm, mul_smul_comm, hfw i j]

theorem radialGradientSpace_odd [Nontrivial ι] (d : ℕ) (hodd : d % 2 = 1) :
    radialGradientSpace (K := K) (ι := ι) d = ⊥ := by
  ext f
  constructor
  · intro hf
    have h := radial_gradient_odd d f hf.1 hf.2 hodd
    rw [h]
    exact Submodule.zero_mem _
  · intro hf
    have h : f = 0 := by simpa using hf
    rw [h]
    exact Submodule.zero_mem _

theorem radialGradientSpace_even [Nontrivial ι] (k : ℕ) :
    radialGradientSpace (K := K) (ι := ι) (2*k) =
      Submodule.span K ({(quad : R)^k} : Set R) := by
  ext f
  constructor
  · intro hf
    obtain ⟨c,hc⟩ := radial_gradient_even k f hf.1 hf.2
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c,by rw [smul_eq_C_mul, ← hc]⟩
  · intro hf
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hf
    rw [← hc, smul_eq_C_mul]
    constructor
    · exact (quad_hom.pow k).C_mul c
    · exact quad_power_radial k c

theorem radialGradientSpace_finrank_odd [Nontrivial ι] (d : ℕ)
    (hodd : d % 2 = 1) :
    Module.finrank K (radialGradientSpace (K := K) (ι := ι) d) = 0 := by
  rw [radialGradientSpace_odd d hodd]
  simp

theorem radialGradientSpace_finrank_even [Nontrivial ι] (k : ℕ) :
    Module.finrank K (radialGradientSpace (K := K) (ι := ι) (2*k)) = 1 := by
  rw [radialGradientSpace_even k]
  exact finrank_span_singleton (pow_ne_zero k quad_nonzero)

/-- Complex specialization requires no extra primitive-root hypothesis. -/
theorem diagonal_grid_reconstruction_complex [Nontrivial ι] (d : ℕ)
    (hd : 0 < d) (G : ι → MvPolynomial ι ℂ)
    (hG : ∀ i, (G i).IsHomogeneous (d+1))
    (hgrid : ∀ x : ι → ℂ, (∀ i, x i ∈ rootGrid d) →
      ∀ i j, x i * eval x (G j) = x j * eval x (G i)) :
    ∃ (c : ℂ) (p : MvPolynomial ι ℂ), p.IsHomogeneous d ∧
      ∀ i, G i = C c * X i ^ (d+1) + X i * p :=
  diagonal_grid_reconstruction d hd _ (Complex.isPrimitiveRoot_exp d (ne_of_gt hd)) G hG hgrid

end
end Eigencompatibility

#print axioms Eigencompatibility.radialGradientSpace_finrank_odd
#print axioms Eigencompatibility.radialGradientSpace_finrank_even
#print axioms Eigencompatibility.diagonal_grid_reconstruction_complex
