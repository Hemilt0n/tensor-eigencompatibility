import SymmetricClosure
import HilbertClosure

namespace Eigencompatibility
noncomputable section
open MvPolynomial Dimensions ConfigurationFamily EigenpointScheme

abbrev SymmetricFunctionField (d N : ℕ) {ι : Type} [Fintype ι] (l : ι → ℂ)
    (f : MvPolynomial (Word d ι) ℂ) :=
  FractionRing (invariantRing d (Fin N) ι ⧸ symmetricIdeal d (Fin N) l f)

abbrev HilbertFunctionField (d N : ℕ) {ι : Type} [Fintype ι] (l t : ι → ℂ)
    (f : MvPolynomial (Word d ι) ℂ) :=
  FractionRing (MvPolynomial (Fin (d+2) × HilbertCoordinates.Index ι N) ℂ ⧸
    vanishingIdeal (hilbertImage d N l t f))

set_option maxHeartbeats 2000000 in
/-- Manuscript v0.6, Main Theorem. The symmetric-power and Hilbert coordinates
are taken on affine charts meeting the generic reduced configuration. Dimension
is the transcendence degree of the function field of each irreducible closure. -/
theorem main_theorem (n m : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m) :
    let d := m-2
    let N := ((m-1)^n-1)/d
    let R := (n+m-1).choose m + (m-1)^2 * (n+m-2).choose m
    let D := R - parity m - 1
    Module.finrank ℂ (LinearMap.ker (jointWedge (K := ℂ) (ι := Fin n) (m-1))) = n^m - R + parity m ∧
    ∃ (l t : Fin n → ℂ) (f g : MvPolynomial (Word d (Fin n)) ℂ), f ≠ 0 ∧ g ≠ 0 ∧
      (∀ A, eval A f ≠ 0 ∨ eval A g ≠ 0 → ∀ j,
        IsReduced (ChartRing l (jointHom (d+1) A j)) ∧
        ∃ x : Fin N × Fin n → ℂ, Enumerates (jointHom (d+1) A j) l x ∧
          Function.Injective (HilbertCoordinates.node t x)) ∧
      (symmetricIdeal d (Fin N) l f).IsPrime ∧
      (vanishingIdeal (hilbertImage d N l t g)).IsPrime ∧
      let S := SymmetricFunctionField d N l f
      let H := HilbertFunctionField d N l t g
      Nonempty (S ≃ₐ[ℂ] FractionRing (MvPolynomial (Fin D) ℂ)) ∧
      Nonempty (S ≃ₐ[ℂ] H) ∧ Algebra.trdeg ℂ S = ↑D ∧ Algebra.trdeg ℂ H = ↑D := by
  classical
  obtain ⟨d,rfl⟩ : ∃ d, m = d+2 := ⟨m-2,by omega⟩
  have hd : 0 < d := by omega
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  intro k N R D
  have hR : rankFormula (Fintype.card (Fin n)) (d+1) = R := by
    simp only [rankFormula,Fintype.card_fin,R]
    congr 2
  constructor
  · simpa only [Fintype.card_fin,← hR] using common_kernel_dimension (K := ℂ) (ι := Fin n) (d+1) (by omega)
  · obtain ⟨C⟩ := tensorChart_exists (ι := Fin n) d hd
    obtain ⟨a,b,hab⟩ := exists_pair_ne (Fin n)
    letI : Module.Free ℂ (BlockTuple (Fin n) (d+1)) := Module.Free.of_divisionRing _ _
    let basis := Module.finBasis ℂ (BlockTuple (Fin n) (d+1))
    obtain ⟨f,hf,hfg,hp,⟨es⟩⟩ := symmetric_coefficient_birational C a b hab basis
    obtain ⟨g,hg,hgg,hq,⟨eh⟩⟩ := hilbert_birational C a b hab basis
    have hN : ((d+1)^Fintype.card (Fin n)-1)/d = N := by simp [N,k]
    have hD : rankFormula (Fintype.card (Fin n)) (d+1)-parity (d+2)-1 = D := by rw [hR]
    change ∃ (l t : Fin n → ℂ) (f g : MvPolynomial (Word d (Fin n)) ℂ), _
    rw [← hN,← hD]
    let rat := normalizedFractionEquiv d a b hab basis
    refine ⟨C.l,C.t,f,g,hf,hg,fun A h j => ?_,hp,hq,⟨es.trans rat⟩,⟨es.trans eh.symm⟩,
      (es.trans rat).trdeg_eq.trans (rational_function_trdeg _),
      (eh.trans rat).trdeg_eq.trans (rational_function_trdeg _)⟩
    have hgood := h.elim (hfg A) (hgg A)
    exact ⟨(C.schemes A hgood j).2.2,C.lifts A hgood j⟩

end
end Eigencompatibility

#print axioms Eigencompatibility.main_theorem
