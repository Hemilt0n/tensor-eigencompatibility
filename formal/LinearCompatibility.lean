import ConcreteRank

namespace Eigencompatibility.Dimensions
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [Nontrivial ι]

private def radialField (d : ℕ) (p : Hom ℂ ι d) : Fields ℂ ι (d+1) := fun i =>
  ⟨X i * p.val,by simpa [Nat.add_comm] using (isHomogeneous_X ℂ i).mul p.property⟩

omit [Nontrivial ι] in
private theorem radial_dot (d : ℕ) (p : Hom ℂ ι d) :
    (dotMap (d+1) (radialField d p)).val = quad * p.val := by
  simp only [dotMap,radialField,LinearMap.coe_mk,AddHom.coe_mk,quad,Finset.sum_mul,pow_two,mul_assoc]

/-- The kernel of the dot map modulo the quadratic form consists precisely
of the images of tangential fields in the radial quotient. -/
theorem tangential_iff_quad (d : ℕ) (F : Fields ℂ ι (d+1)) :
    wedgeField (d+1) F ∈ LinearMap.range (tangWedge (d+1)) ↔
      ∃ p : Hom ℂ ι d, (dotMap (d+1) F).val = quad * p.val := by
  constructor
  · rintro ⟨v,hv⟩
    let B := F-v.val
    have hz : wedgeField (d+1) B = 0 := by
      rw [show B = F-v.val from rfl,map_sub]
      exact sub_eq_zero.mpr hv.symm
    obtain ⟨p,hp⟩ := wedge_radial (fun i => (B i).val) (fun i j => sub_eq_zero.mp (congrFun (congrFun hz i) j))
    have hd : p.IsHomogeneous d := by
      by_cases h : p = 0
      · rw [h]; exact isHomogeneous_zero ..
      let i : ι := Classical.choice inferInstance
      exact (radial_factor_degree i p (d+1) ((hp i) ▸ (B i).property) h).2
    let g : Hom ℂ ι d := ⟨p,hd⟩
    have hB : B = radialField d g := funext fun i => Subtype.ext (hp i)
    have hdot : dotMap (d+1) B = dotMap (d+1) F := by
      rw [show B = F-v.val from rfl,map_sub,show dotMap (d+1) v.val = 0 from v.property,sub_zero]
    exact ⟨g,(congrArg Subtype.val hdot.symm).trans (hB ▸ radial_dot d g)⟩
  · rintro ⟨p,hp⟩
    let v := F-radialField d p
    have hdot : dotMap (d+1) v = 0 := by
      rw [show v = _ from rfl,map_sub,sub_eq_zero]
      exact Subtype.ext (hp.trans (radial_dot d p).symm)
    refine ⟨⟨v,hdot⟩,?_⟩
    change wedgeField (d+1) (F-radialField d p) = _
    rw [map_sub,sub_eq_self]
    funext i j
    change X i * (X j * p.val) - X j * (X i * p.val) = 0
    ring

private theorem coupled_range_criterion {V P W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup W] [Module ℂ W] (d : ℕ)
    (G : P →ₗ[ℂ] V) (I : W →ₗ[ℂ] V) (hi : Function.Injective I) (h : Fin (d+1) → V) :
    h ∈ LinearMap.range (coupled d G I) ↔
      (∀ j, h j - h 0 ∈ LinearMap.range I) ∧ (∑ j, h j) ∈ LinearMap.range G := by
  let m : ℂ := ((d+1 : ℕ) : ℂ)
  have hm : m ≠ 0 := by dsimp [m]; exact_mod_cast Nat.succ_ne_zero d
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨fun j => ⟨balance d z.2 j - balance d z.2 0,?_⟩,
      ⟨m • z.1,(G.map_smul _ _).trans (sum_coupled d G I z).symm⟩⟩
    change I _ = (G z.1 + I _) - (G z.1 + I _)
    rw [map_sub]; abel
  · rintro ⟨hdiff,p,hp⟩
    let avg := m⁻¹ • ∑ j, h j
    have hp' : G (m⁻¹ • p) = avg := by rw [map_smul,hp]
    let Q := (LinearMap.range I).mkQ
    have hQ (j : Fin (d+1)) : Q (h j) = Q (h 0) := by
      apply sub_eq_zero.mp
      rw [← Q.map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hdiff j)
    have hQa : Q avg = Q (h 0) := by
      change Q (m⁻¹ • ∑ j, h j) = _
      rw [map_smul,map_sum]
      simp only [hQ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
      change m⁻¹ • m • _ = _
      rw [smul_smul,inv_mul_cancel₀ hm,one_smul]
    have hall (j : Fin (d+1)) : h j-avg ∈ LinearMap.range I := (Submodule.Quotient.mk_eq_zero _).mp
      (show Q (h j-avg) = 0 by rw [map_sub,hQ,hQa,sub_self])
    choose v hv using hall
    have hs : (∑ j, v j) = 0 := by
      apply hi
      rw [map_sum,map_zero]
      simp only [hv,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
      change _ - m • (m⁻¹ • _) = 0
      rw [smul_smul,mul_inv_cancel₀ hm,one_smul,sub_self]
    have hbal := balance_surjective d v hs
    refine ⟨(m⁻¹ • p,fun i => v i.succ),funext fun j => ?_⟩
    change G _ + I (balance d _ j) = h j
    rw [hp',congrFun hbal j,hv,add_sub_cancel]

/-- The manuscript's two linear conditions on arbitrary field representatives:
the dot products agree modulo q₀ and the sum of wedge blocks is a gradient block. -/
theorem linear_compatibility (d : ℕ) (F : Fin (d+2) → Fields ℂ ι (d+1)) :
    (fun j => wedgeField (d+1) (F j)) ∈ LinearMap.range (jointWedge (d+1)) ↔
      (∀ j, ∃ p : Hom ℂ ι d, (dotMap (d+1) (F j)).val - (dotMap (d+1) (F 0)).val = quad * p.val) ∧
      (∑ j, wedgeField (d+1) (F j)) ∈ LinearMap.range (gradWedge (d+1)) := by
  let G := gradWedge (K := ℂ) (ι := ι) (d+1)
  let I := tangWedge (K := ℂ) (ι := ι) (d+1)
  have hr : LinearMap.range (jointWedge (K := ℂ) (ι := ι) (d+1)) =
      LinearMap.range (coupled (K := ℂ) (P := Hom ℂ ι (d+2)) (W := Tang (K := ℂ) (ι := ι) (d+1))
        (H := Equations ℂ ι) (d+1) G I) := projected_range_eq (d+1) (by omega) (wedgeField (K := ℂ) (ι := ι) (d+1))
  have hI : Function.Injective I := tangWedge_injective (K := ℂ) (ι := ι) (d+1)
  rw [hr,coupled_range_criterion (V := Equations ℂ ι) (P := Hom ℂ ι (d+2))
    (W := Tang (K := ℂ) (ι := ι) (d+1)) (d+1) G I hI (fun j => wedgeField (d+1) (F j))]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  change wedgeField (d+1) (F j) - wedgeField (d+1) (F 0) ∈ _ ↔ _
  rw [← map_sub,tangential_iff_quad,map_sub]
  rfl

/-- Decomposition of the joint coefficient image as one gradient block and
independent tangential components. -/
def coefficientDecomposition (d : ℕ) :
    LinearMap.range (jointWedge (K := ℂ) (ι := ι) (d+1)) ≃ₗ[ℂ]
      (LinearMap.range (gradWedge (K := ℂ) (ι := ι) (d+1)) ×
        (Fin (d+1) → Tang (K := ℂ) (ι := ι) (d+1))) := by
  let G := gradWedge (K := ℂ) (ι := ι) (d+1)
  let I := tangWedge (K := ℂ) (ι := ι) (d+1)
  let T := coupled (K := ℂ) (P := ↥(LinearMap.range G)) (W := Tang (K := ℂ) (ι := ι) (d+1))
    (H := Equations ℂ ι) (d+1) (LinearMap.range G).subtype I
  have hI := tangWedge_injective (K := ℂ) (ι := ι) (d+1)
  have inj : Function.Injective T := by
    intro z w he
    apply sub_eq_zero.mp
    have hz : T (z-w) = 0 := (T.map_sub z w).trans (sub_eq_zero.mpr he)
    obtain ⟨h₁,h₂⟩ := (coupled_eq_zero_iff (K := ℂ) (H := Equations ℂ ι)
      (W := Tang (K := ℂ) (ι := ι) (d+1)) (P := ↥(LinearMap.range G))
      (d+1) (LinearMap.range G).subtype I hI (z-w)).mp hz
    exact Prod.ext (Subtype.ext h₁) h₂
  have hR : LinearMap.range (jointWedge (K := ℂ) (ι := ι) (d+1)) =
      LinearMap.range (coupled (K := ℂ) (P := Hom ℂ ι (d+2)) (W := Tang (K := ℂ) (ι := ι) (d+1))
        (H := Equations ℂ ι) (d+1) G I) := projected_range_eq (d+1) (by omega) (wedgeField (K := ℂ) (ι := ι) (d+1))
  have he : LinearMap.range (jointWedge (K := ℂ) (ι := ι) (d+1)) = LinearMap.range T := by
    rw [hR]
    ext h
    constructor
    · rintro ⟨⟨p,t⟩,rfl⟩
      exact ⟨(G.rangeRestrict p,t),rfl⟩
    · rintro ⟨⟨z,t⟩,rfl⟩
      obtain ⟨p,hp⟩ := z.property
      exact ⟨(p,t),funext fun j => congrArg (· + I (balance (d+1) t j)) hp⟩
  exact (LinearEquiv.ofEq _ _ he).trans (LinearEquiv.ofInjective T inj).symm

end
end Eigencompatibility.Dimensions
