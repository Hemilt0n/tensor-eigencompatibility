import ConcreteFourier

/-! Concrete finite-dimensional coefficient spaces and rank computation.
The parameter d is m-1, not the tensor order. -/

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace Eigencompatibility.Dimensions
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
open Eigencompatibility.Concrete

variable (K ι : Type*) [Field K] [CharZero K] [Fintype ι]

abbrev Hom (d : ℕ) := ↥(homogeneousSubmodule ι K d)
abbrev Fields (d : ℕ) := ι → Hom K ι d
abbrev Equations := ι → ι → MvPolynomial ι K

def expEquiv (d : ℕ) : Sym ι d ≃ {e : ι →₀ ℕ // e.degree = d} :=
  Sym.equivNatSum ι d

def homEquiv (d : ℕ) :
    Hom K ι d ≃ₗ[K] ({e : ι →₀ ℕ // e.degree = d} →₀ K) := by
  unfold Hom
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact Finsupp.supportedEquivFinsupp _

instance homFinite (d : ℕ) : FiniteDimensional K (Hom K ι d) := by
  letI : Fintype {e : ι →₀ ℕ // e.degree = d} :=
    Fintype.ofEquiv (Sym ι d) (expEquiv ι d)
  exact FiniteDimensional.of_injective (homEquiv K ι d).toLinearMap
    (homEquiv K ι d).injective

theorem hom_finrank (d : ℕ) :
    Module.finrank K (Hom K ι d) = (Fintype.card ι + d - 1).choose d := by
  letI : Fintype {e : ι →₀ ℕ // e.degree = d} :=
    Fintype.ofEquiv (Sym ι d) (expEquiv ι d)
  rw [(homEquiv K ι d).finrank_eq, Module.finrank_finsupp_self,
    ← Fintype.card_congr (expEquiv ι d), Sym.card_sym_eq_choose]

theorem fields_finrank (d : ℕ) :
    Module.finrank K (Fields K ι d) =
      Fintype.card ι * (Fintype.card ι + d - 1).choose d := by
  rw [Module.finrank_pi_fintype]
  simp [hom_finrank]

variable {K ι}

local notation "R" => MvPolynomial ι K

def dotMap (d : ℕ) : Fields K ι d →ₗ[K] Hom K ι (d+1) where
  toFun g := ⟨∑ a : ι, X a * (g a : R), by
    apply IsHomogeneous.sum
    intro a _
    have h := (isHomogeneous_X K a).mul (g a).property
    simpa [Nat.add_comm] using h⟩
  map_add' g h := by
    apply Subtype.ext
    change (∑ a : ι, X a * ((g a : R) + (h a : R))) =
      (∑ a : ι, X a * (g a : R)) + ∑ a : ι, X a * (h a : R)
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    apply Subtype.ext
    change (∑ a : ι, X a * (c • (g a : R))) = c • ∑ a : ι, X a * (g a : R)
    simp_rw [mul_smul_comm, Finset.smul_sum]

def meanGrad (d : ℕ) : Hom K ι (d+1) →ₗ[K] Fields K ι d where
  toFun f a := ⟨(((d+1 : ℕ) : K)⁻¹) • pderiv a (f : R), by
    rw [smul_eq_C_mul]
    apply IsHomogeneous.C_mul
    exact (f.property.pderiv (i := a))⟩
  map_add' f g := by
    funext a
    apply Subtype.ext
    change (((d+1 : ℕ) : K)⁻¹) • pderiv a ((f : R) + (g : R)) =
      (((d+1 : ℕ) : K)⁻¹) • pderiv a (f : R) +
      (((d+1 : ℕ) : K)⁻¹) • pderiv a (g : R)
    rw [map_add, smul_add]
  map_smul' c f := by
    funext a
    apply Subtype.ext
    change (((d+1 : ℕ) : K)⁻¹) • pderiv a (c • (f : R)) =
      c • (((d+1 : ℕ) : K)⁻¹) • pderiv a (f : R)
    rw [(pderiv a).map_smul, smul_comm]

@[simp] theorem dot_mean (d : ℕ) (f : Hom K ι (d+1)) :
    dotMap d (meanGrad d f) = f := by
  apply Subtype.ext
  change (∑ a : ι, X a * ((((d+1 : ℕ) : K)⁻¹) • pderiv a (f : R))) = (f : R)
  have hm : ((d+1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  simp_rw [mul_smul_comm]
  rw [← Finset.smul_sum, f.property.sum_X_mul_pderiv,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hm, one_smul]

abbrev Tang (d : ℕ) := ↥(LinearMap.ker (dotMap (K := K) (ι := ι) d))

theorem tang_finrank_add (d : ℕ) :
    Module.finrank K (Tang (K := K) (ι := ι) d) +
      (Fintype.card ι + (d+1) - 1).choose (d+1) =
      Fintype.card ι * (Fintype.card ι + d - 1).choose d := by
  have hr := LinearMap.finrank_range_add_finrank_ker (dotMap (K := K) (ι := ι) d)
  have hs : Function.Surjective (dotMap (K := K) (ι := ι) d) :=
    fun f => ⟨meanGrad d f,dot_mean d f⟩
  rw [LinearMap.range_eq_top.mpr hs, finrank_top,
    hom_finrank, fields_finrank] at hr
  exact (Nat.add_comm _ _).trans hr

def wedgeField (d : ℕ) : Fields K ι d →ₗ[K] Equations K ι where
  toFun g a b := X a * (g b : R) - X b * (g a : R)
  map_add' g h := by
    funext a b
    change X a * ((g b : R) + (h b : R)) - X b * ((g a : R) + (h a : R)) =
      (X a * (g b : R) - X b * (g a : R)) +
        (X a * (h b : R) - X b * (h a : R))
    ring
  map_smul' c g := by
    funext a b
    change X a * (c • (g b : R)) - X b * (c • (g a : R)) =
      c • (X a * (g b : R) - X b * (g a : R))
    simp [mul_smul_comm, smul_sub]

def gradWedge (d : ℕ) : Hom K ι (d+1) →ₗ[K] Equations K ι :=
  (wedgeField d).comp (meanGrad d)

def tangWedge (d : ℕ) : Tang (K := K) (ι := ι) d →ₗ[K] Equations K ι :=
  (wedgeField d).comp (LinearMap.ker (dotMap d)).subtype

theorem tangWedge_zero [Nontrivial ι] (d : ℕ) (g : Tang (K := K) (ι := ι) d)
    (hg : tangWedge d g = 0) : g = 0 := by
  have hw (a b : ι) : X a * ((g.1 b : Hom K ι d) : R) =
      X b * ((g.1 a : Hom K ι d) : R) := by
    have h := congrFun (congrFun hg a) b
    change X a * ((g.1 b : Hom K ι d) : R) -
      X b * ((g.1 a : Hom K ι d) : R) = 0 at h
    exact sub_eq_zero.mp h
  obtain ⟨p,hp⟩ := Eigencompatibility.wedge_radial
    (fun a => (g.1 a : R)) hw
  have ht : (∑ a : ι, X a * (g.1 a : R)) = 0 := by
    exact congrArg Subtype.val (show dotMap d g.1 = 0 from g.2)
  simp_rw [hp] at ht
  have hz := Eigencompatibility.radial_tangential_zero p ht
  apply Subtype.ext
  funext a
  apply Subtype.ext
  change (g.1 a : R) = 0
  rw [hp,hz,mul_zero]

theorem tangWedge_injective [Nontrivial ι] (d : ℕ) :
    Function.Injective (tangWedge (K := K) (ι := ι) d) := by
  intro g h he
  have hz : tangWedge (K := K) (ι := ι) d (g-h) = 0 := by
    funext a b
    have hh := congrFun (congrFun he a) b
    change X a * (g.1 b : R) - X b * (g.1 a : R) =
      X a * (h.1 b : R) - X b * (h.1 a : R) at hh
    change X a * ((g.1 b : R) - (h.1 b : R)) -
      X b * ((g.1 a : R) - (h.1 a : R)) = 0
    linear_combination hh
  have hh := tangWedge_zero d (g-h) hz
  apply Subtype.ext
  funext a
  apply Subtype.ext
  have hc := congrArg (fun v : Tang (K := K) (ι := ι) d => (v.1 a : R)) hh
  change (g.1 a : R) - (h.1 a : R) = 0 at hc
  exact sub_eq_zero.mp hc

theorem gradWedge_zero_iff (d : ℕ) (f : Hom K ι (d+1)) :
    gradWedge d f = 0 ↔
      ∀ a b : ι, X a * pderiv b (f : R) = X b * pderiv a (f : R) := by
  have hm : ((d+1 : ℕ) : K)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (Nat.succ_ne_zero d)
  constructor
  · intro h a b
    have hh := congrFun (congrFun h a) b
    change X a * ((((d+1 : ℕ) : K)⁻¹) • pderiv b (f : R)) -
      X b * ((((d+1 : ℕ) : K)⁻¹) • pderiv a (f : R)) = 0 at hh
    rw [mul_smul_comm, mul_smul_comm, ← smul_sub] at hh
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hm)
  · intro h
    funext a b
    change X a * ((((d+1 : ℕ) : K)⁻¹) • pderiv b (f : R)) -
      X b * ((((d+1 : ℕ) : K)⁻¹) • pderiv a (f : R)) = 0
    rw [mul_smul_comm, mul_smul_comm, h a b, sub_self]

def gradKernelEquiv (d : ℕ) :
    ↥(LinearMap.ker (gradWedge (K := K) (ι := ι) d)) ≃ₗ[K]
      ↥(Eigencompatibility.radialGradientSpace (K := K) (ι := ι) (d+1)) where
  toFun f := ⟨f.1.1, f.1.2, (gradWedge_zero_iff d f.1).mp f.2⟩
  invFun f := ⟨⟨f.1,f.2.1⟩,(gradWedge_zero_iff d _).mpr f.2.2⟩
  left_inv f := rfl
  right_inv f := rfl
  map_add' f g := rfl
  map_smul' c f := rfl

def parity (m : ℕ) : ℕ := if m % 2 = 0 then 1 else 0

theorem gradKernel_finrank [Nontrivial ι] (d : ℕ) :
    Module.finrank K (LinearMap.ker (gradWedge (K := K) (ι := ι) d)) =
      parity (d+1) := by
  rw [(gradKernelEquiv (K := K) (ι := ι) d).finrank_eq]
  by_cases h : (d+1) % 2 = 0
  · have he : d+1 = 2*((d+1)/2) := by omega
    rw [parity, if_pos h]
    exact (congrArg (fun m : ℕ => Module.finrank K
      (Eigencompatibility.radialGradientSpace (K := K) (ι := ι) m)) he).trans
      (Eigencompatibility.radialGradientSpace_finrank_even ((d+1)/2))
  · rw [parity, if_neg h]
    exact Eigencompatibility.radialGradientSpace_finrank_odd (d+1) (by omega)

end
end Eigencompatibility.Dimensions

#print axioms Eigencompatibility.Dimensions.hom_finrank
#print axioms Eigencompatibility.Dimensions.tang_finrank_add
#print axioms Eigencompatibility.Dimensions.tangWedge_injective
#print axioms Eigencompatibility.Dimensions.gradKernel_finrank
