import ConcreteCharts

/-! Polynomial coordinate rings of normalized coefficient tuples. The ambient coordinates
are taken on the space of tuples of single-mode wedge blocks. -/

namespace Eigencompatibility.Dimensions
noncomputable section
open scoped BigOperators Classical
open MvPolynomial ProjectiveCharts
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

variable {s t : Type*} [Fintype s] [Fintype t]

private def affinePull (L : (s → ℂ) →ₗ[ℂ] (t → ℂ)) (v : t → ℂ) :
    MvPolynomial t ℂ →ₐ[ℂ] MvPolynomial s ℂ :=
  aeval fun j => C (v j) + ∑ i, C (L.toMatrix' j i) * X i

omit [Fintype t] in
private theorem eval_affinePull (L : (s → ℂ) →ₗ[ℂ] (t → ℂ)) (v : t → ℂ)
    (p : MvPolynomial t ℂ) (x : s → ℂ) :
    eval x (affinePull L v p) = eval (v + L x) p := by
  change aeval x (aeval _ p) = aeval (v + L x) p
  rw [comp_aeval_apply]
  apply congrArg (fun f : t → ℂ => aeval f p)
  funext j
  change eval x (C (v j) + ∑ i, C (L.toMatrix' j i) * X i) = v j + L x j
  simp only [map_add,map_sum,map_mul,eval_C,eval_X]
  congr 1
  exact congrFun (congrArg (fun f : (s → ℂ) →ₗ[ℂ] (t → ℂ) => f x)
    (Matrix.toLin'_toMatrix' L)) j

/-- The coordinate ring is formed using the vanishing ideal in the *ambient* coordinate
space. A linear left inverse gives a polynomial inverse to the parametrization. -/
private def affineImageRingEquiv (L : (s → ℂ) →ₗ[ℂ] (t → ℂ)) (hL : Function.Injective L)
    (v : t → ℂ) :
    (MvPolynomial t ℂ ⧸ vanishingIdeal (Set.range (fun x => v + L x))) ≃ₐ[ℂ]
      MvPolynomial s ℂ := by
  have hker : vanishingIdeal (Set.range (fun x => v + L x)) =
      RingHom.ker (affinePull L v).toRingHom := by
    ext p
    change (∀ z ∈ Set.range (fun x => v + L x), eval z p = 0) ↔ affinePull L v p = 0
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by rw [eval_affinePull,h _ ⟨x,rfl⟩,map_zero]
    · rintro hp _ ⟨x,rfl⟩
      rw [← eval_affinePull,hp,map_zero]
  rw [hker]
  apply Ideal.quotientKerAlgEquivOfSurjective
  obtain ⟨S,hS⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  intro p
  refine ⟨affinePull S (-(S v)) p,MvPolynomial.funext fun x => ?_⟩
  have h := LinearMap.congr_fun hS x
  change S (L x) = x at h
  rw [eval_affinePull,eval_affinePull,map_add,h,neg_add_cancel_left]

variable {ι : Type} [Fintype ι]

abbrev BlockTuple (ι : Type) [Fintype ι] (d : ℕ) :=
  Fin (d+1) → ↥(LinearMap.range (wedgeField (K := ℂ) (ι := ι) d))

/-- View each block of an actual coefficient tuple in the finite-dimensional
single-mode wedge image. -/
def toBlockTuple (d : ℕ) : CoefficientImage ι d →ₗ[ℂ] BlockTuple ι d :=
  LinearMap.pi fun j => ((LinearMap.proj j).comp (LinearMap.range (jointWedge d)).subtype).codRestrict
    (LinearMap.range (wedgeField d)) fun z => by
      obtain ⟨A,hA⟩ := z.property
      exact ⟨jointHom d A j,congrFun hA j⟩

theorem toBlockTuple_injective (d : ℕ) : Function.Injective (toBlockTuple (ι := ι) d) := by
  intro v w h
  exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))

/-- Ambient basis coordinates of the normalized representatives of the projective
coefficient image. The common functional determines the representative in each block. -/
def normalizedTuples (d : ℕ) (a b : ι) (ambient : Basis t ℂ (BlockTuple ι d)) :
    Set (t → ℂ) :=
  Set.range (fun z : Chart (LinearMap.range (jointWedge (K := ℂ) (ι := ι) d))
    (blockFunctional a b) 0 => ambient.equivFun (toBlockTuple d z.val))

/-- The affine normalized coefficient image has a polynomial coordinate ring in
exactly the manuscript's predicted number of variables. -/
def normalizedCoordinateRingEquiv [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (a b : ι) (hab : a ≠ b) (ambient : Basis t ℂ (BlockTuple ι d)) :
    (MvPolynomial t ℂ ⧸ vanishingIdeal (normalizedTuples d a b ambient)) ≃ₐ[ℂ]
      MvPolynomial (Fin (rankFormula (Fintype.card ι) d - parity (d+1) - 1)) ℂ := by
  let x₀ := chartPoint d a b hab
  let χ := commonFunctional (LinearMap.range (jointWedge (K := ℂ) (ι := ι) d))
    (blockFunctional a b) 0
  letI : Module.Free ℂ ↥(LinearMap.ker χ) := Module.Free.of_divisionRing ℂ ↥(LinearMap.ker χ)
  let basis := Module.finBasisOfFinrankEq ℂ ↥(LinearMap.ker χ) (actual_chart_dimension d hd a b hab)
  let enc := ambient.equivFun.toLinearMap.comp (toBlockTuple d)
  let L := enc.comp ((LinearMap.ker χ).subtype.comp basis.equivFun.symm.toLinearMap)
  let v := enc x₀.val
  have hL : Function.Injective L := ambient.equivFun.injective.comp
    ((toBlockTuple_injective d).comp (Subtype.val_injective.comp basis.equivFun.symm.injective))
  have hr : normalizedTuples d a b ambient = Set.range (fun x => v + L x) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨basis.equivFun (chartKernelEquiv x₀ z),?_⟩
      change enc x₀.val + enc (basis.equivFun.symm (basis.equivFun _)).val = enc z.val
      rw [LinearEquiv.symm_apply_apply,← map_add]
      apply congrArg enc
      exact add_sub_cancel _ _
    · rintro ⟨x,rfl⟩
      refine ⟨(chartKernelEquiv x₀).symm (basis.equivFun.symm x),?_⟩
      change enc ((basis.equivFun.symm x).val + x₀.val) = enc x₀.val + enc (basis.equivFun.symm x).val
      rw [map_add,add_comm]
  rw [hr]
  exact affineImageRingEquiv L hL v

theorem normalizedCoordinateRing_trdeg {t : Type} [Fintype t] [Nontrivial ι]
    (d : ℕ) (hd : 0 < d) (a b : ι) (hab : a ≠ b) (ambient : Basis t ℂ (BlockTuple ι d)) :
    Algebra.trdeg ℂ (MvPolynomial t ℂ ⧸ vanishingIdeal (normalizedTuples d a b ambient)) =
      ↑(rankFormula (Fintype.card ι) d - parity (d+1) - 1) := by
  rw [(normalizedCoordinateRingEquiv d hd a b hab ambient).trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp

end
end Eigencompatibility.Dimensions

#print axioms Eigencompatibility.Dimensions.normalizedCoordinateRingEquiv
#print axioms Eigencompatibility.Dimensions.normalizedCoordinateRing_trdeg
