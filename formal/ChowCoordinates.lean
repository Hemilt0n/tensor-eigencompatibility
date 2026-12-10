import ConfigurationFamily

/-! Affine Chow coordinates of an unordered configuration. Each affine point x
contributes the monic linear factor T + ∑ xᵢ Zᵢ. -/
namespace Eigencompatibility.ChowCoordinates
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
variable {J ι : Type} [Fintype J] [Fintype ι]

def linearFactor {R : Type} [CommRing R] (x : ι → R) : MvPolynomial (Option ι) R :=
  X none + ∑ i, C (x i) * X (some i)

def chow {R : Type} [CommRing R] (x : J × ι → R) : MvPolynomial (Option ι) R :=
  ∏ j, linearFactor (fun i => x (j,i))

def universal (J ι : Type) [Fintype J] [Fintype ι] :
    MvPolynomial (Option ι) (MvPolynomial (J × ι) ℂ) := chow X

abbrev Index (J ι : Type) [Fintype J] [Fintype ι] := ↥(universal J ι).support
def coefficient (i : Index J ι) : MvPolynomial (J × ι) ℂ := coeff i.val (universal J ι)

theorem eval_universal (x : J × ι → ℂ) : map (eval x) (universal J ι) = chow x := by
  simp [universal,chow,linearFactor]

theorem eq_iff_coefficients (x y : J × ι → ℂ) : chow x = chow y ↔
    ∀ i : Index J ι, eval x (coefficient i) = eval y (coefficient i) := by
  rw [← eval_universal x,← eval_universal y]
  constructor
  · intro he i
    simpa [coefficient,coeff_map] using congrArg (coeff i.val) he
  · intro h
    ext i
    rw [coeff_map,coeff_map]
    by_cases hi : i ∈ (universal J ι).support
    · exact h ⟨i,hi⟩
    · rw [not_mem_support_iff.mp hi,map_zero,map_zero]

theorem chow_of_perm {x y : J × ι → ℂ} (e : Equiv.Perm J)
    (he : ∀ j i, x (j,i) = y (e j,i)) : chow x = chow y := by
  unfold chow
  simpa only [he] using (Equiv.prod_comp e fun j => linearFactor (fun i => y (j,i)))

private def eliminate (u : ι → ℂ) : Option ι → MvPolynomial ι ℂ
  | none => -(∑ i, C (u i) * X i)
  | some i => X i

private theorem factor_zero_iff (u y : ι → ℂ) :
    aeval (eliminate u) (linearFactor y) = 0 ↔ u = y := by
  have hv : aeval (eliminate u) (linearFactor y) =
      -(∑ i, C (u i) * X i) + ∑ i, C (y i) * X i := by
    simp [linearFactor,eliminate,algebraMap_eq]
  rw [hv,neg_add_eq_zero]
  constructor
  · intro he
    funext i
    have h := congrArg (eval (Pi.single i (1 : ℂ))) he
    simpa [Pi.single_apply] using h
  · rintro rfl; rfl

/-- Equality of the finite Chow coordinate vectors identifies the unordered
point support. The implication holds even when the input contains repetitions. -/
theorem range_eq_of_chow {x y : J × ι → ℂ} (he : chow x = chow y) :
    Set.range (Function.curry x) = Set.range (Function.curry y) := by
  have incl (v w : J × ι → ℂ) (h : chow v = chow w) :
      Set.range (Function.curry v) ⊆ Set.range (Function.curry w) := by
    rintro _ ⟨j,rfl⟩
    let u := Function.curry v j
    have hz : aeval (eliminate u) (chow v) = 0 := by
      rw [chow,map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) ((factor_zero_iff _ _).mpr rfl)
    rw [h,chow,map_prod,Finset.prod_eq_zero_iff] at hz
    obtain ⟨k,_,hk⟩ := hz
    exact ⟨k,((factor_zero_iff _ _).mp hk).symm⟩
  exact Set.Subset.antisymm (incl _ _ he) (incl _ _ he.symm)

end
end Eigencompatibility.ChowCoordinates
