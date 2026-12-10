import CoefficientCoordinateRing
import ConfigurationIncidence

namespace Eigencompatibility.ConfigurationFamily
noncomputable section
open scoped Classical Topology
open MvPolynomial Filter Dimensions ProjectiveCharts FunctionFieldDescent

variable {ι u s : Type} [Fintype ι] [Fintype u] [Fintype s]

def tensorFunctional (d : ℕ) (a b : ι) : (Word d ι → ℂ) →ₗ[ℂ] ℂ :=
  (blockFunctional a b).comp ((LinearMap.proj 0).comp (jointWedge (d+1)))

def tensorCoordinates (d : ℕ) (B : Basis u ℂ (BlockTuple ι (d+1))) : (Word d ι → ℂ) →ₗ[ℂ] (u → ℂ) :=
  B.equivFun.toLinearMap.comp ((toBlockTuple (d+1)).comp (jointWedge (d+1)).rangeRestrict)

theorem normalizedTuples_eq (d : ℕ) (a b : ι) (B : Basis u ℂ (BlockTuple ι (d+1))) :
    normalizedTuples (d+1) a b B = tensorCoordinates d B '' {A | tensorFunctional d a b A = 1} := by
  ext z
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨A,hA⟩ := z.val.property
    have eq : (jointWedge (d+1)).rangeRestrict A = z.val := Subtype.ext hA
    exact ⟨A,show blockFunctional a b (jointWedge (d+1) A 0) = 1 by rw [hA]; exact z.property,
      congrArg (fun w => B.equivFun (toBlockTuple (d+1) w)) eq⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨⟨(jointWedge (d+1)).rangeRestrict A,hA⟩,rfl⟩

theorem tensorFunctional_ne_zero (d : ℕ) (a b : ι) (hab : a ≠ b) :
    linearPolynomial (tensorFunctional d a b) ≠ 0 := by
  obtain ⟨A,hA⟩ := (chartPoint (d+1) a b hab).val.property
  have he : tensorFunctional d a b A = 1 := by
    change blockFunctional a b (jointWedge (d+1) A 0) = 1
    rw [hA]
    exact (chartPoint (d+1) a b hab).property
  intro hz
  have h := congrArg (eval A) hz
  simp [linearPolynomial,eval_linearForm,he] at h

theorem coordinates_projective (d : ℕ) (a b : ι) (basis : Basis u ℂ (BlockTuple ι (d+1)))
    (A B : Word d ι → ℂ) (hA : tensorFunctional d a b A ≠ 0) (hB : tensorFunctional d a b B ≠ 0) :
    (tensorFunctional d a b A)⁻¹ • tensorCoordinates d basis A =
      (tensorFunctional d a b B)⁻¹ • tensorCoordinates d basis B ↔
      ∃ c : ℂˣ, jointWedge (d+1) B = (c : ℂ) • jointWedge (d+1) A := by
  let H := basis.equivFun.toLinearMap.comp (toBlockTuple (d+1))
  let χ := tensorFunctional d a b
  let Z := (jointWedge (K := ℂ) (ι := ι) (d+1)).rangeRestrict
  have hi := basis.equivFun.injective.comp (toBlockTuple_injective (ι := ι) (d+1))
  change (χ A)⁻¹ • H (Z A) = (χ B)⁻¹ • H (Z B) ↔ _
  have hiH : Function.Injective H := hi
  rw [← H.map_smul,← H.map_smul,hiH.eq_iff]
  constructor
  · intro h
    let c := Units.mk0 (χ B * (χ A)⁻¹) (mul_ne_zero hB (inv_ne_zero hA))
    refine ⟨c,?_⟩
    have hz := congrArg ((χ B) • ·) h.symm
    change χ B • ((χ B)⁻¹ • Z B) = χ B • ((χ A)⁻¹ • Z A) at hz
    rw [smul_smul,mul_inv_cancel₀ hB,one_smul,smul_smul] at hz
    exact congrArg Subtype.val hz
  · rintro ⟨c,h⟩
    have hz : Z B = (c : ℂ) • Z A := Subtype.ext h
    let D : (Fin (d+2) → Equations ℂ ι) →ₗ[ℂ] ℂ := (blockFunctional a b).comp (LinearMap.proj 0)
    have hc : χ B = (c : ℂ) * χ A := by
      change D (jointWedge (d+1) B) = (c : ℂ) • D (jointWedge (d+1) A)
      rw [h,D.map_smul]
    rw [hz,hc,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ c.ne_zero,mul_one]

private theorem frequently_nonzero (p : MvPolynomial s ℂ) (hp : p ≠ 0) (a : s → ℂ) :
    ∃ᶠ z in 𝓝 a, eval z p ≠ 0 := by
  by_contra! hn
  simp only [Filter.Frequently,not_not] at hn
  have hz := (AnalyticOnNhd.eval_mvPolynomial p).eq_of_eventuallyEq
    (g := fun _ => (0 : ℂ)) analyticOnNhd_const hn
  exact hp (MvPolynomial.funext fun z => (congrFun hz z).trans (map_zero _).symm)

omit [Fintype u] in
/-- Restricting tensor entries to any nonempty principal open preserves every
polynomial relation on the normalized linear image. -/
theorem normalized_image_ideal (χ : (s → ℂ) →ₗ[ℂ] ℂ) (L : (s → ℂ) →ₗ[ℂ] (u → ℂ))
    (f : MvPolynomial s ℂ) (hf : f ≠ 0) :
    vanishingIdeal ((fun A => (χ A)⁻¹ • L A) '' {A | eval A f ≠ 0 ∧ χ A ≠ 0}) =
      vanishingIdeal (L '' {A | χ A = 1}) := by
  ext p
  constructor
  · rintro h _ ⟨A,hA,rfl⟩
    change χ A = 1 at hA
    have hn := hA.trans_ne one_ne_zero
    have hc : ContinuousAt (fun B => (χ B)⁻¹ • L B) A :=
      (χ.continuous_of_finiteDimensional.continuousAt.inv₀ hn).smul L.continuous_of_finiteDimensional.continuousAt
    by_contra hp
    have hne := (p.continuous_eval.continuousAt.comp hc).eventually_ne
      (show eval ((χ A)⁻¹ • L A) p ≠ 0 by simpa [hA] using hp)
    obtain ⟨B,hf',hn',hp'⟩ := ((frequently_nonzero f hf A).and_eventually
      ((χ.continuous_of_finiteDimensional.continuousAt.eventually_ne hn).and hne)).exists
    exact hp' (h _ ⟨B,⟨hf',hn'⟩,rfl⟩)
  · rintro h _ ⟨A,⟨_,hA⟩,rfl⟩
    exact h _ ⟨(χ A)⁻¹ • A,by simpa using inv_mul_cancel₀ hA,L.map_smul _ _⟩

end
end Eigencompatibility.ConfigurationFamily
