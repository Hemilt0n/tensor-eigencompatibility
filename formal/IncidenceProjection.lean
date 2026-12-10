import Mathlib

/-! Transfer of a complex neighborhood of solutions of a finite polynomial incidence
system to a principal Zariski open in parameter space. -/

namespace Eigencompatibility.IncidenceProjection
noncomputable section
open scoped Classical Topology
open MvPolynomial Filter Topology

variable {s r e : Type*} [Fintype s] [Fintype r] [Fintype e]

theorem generically_constant {R : Type*} [CommRing R] [IsDomain R]
    {S : Set (PrimeSpectrum R)} (hS : IsConstructible S) :
    ∃ f : R, f ≠ 0 ∧ ∀ x ∈ PrimeSpectrum.basicOpen f, ∀ y ∈ PrimeSpectrum.basicOpen f,
      (x ∈ S ↔ y ∈ S) := by
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨a,ha⟩
    · exact ⟨1,one_ne_zero,fun _ _ _ _ => Iff.rfl⟩
    obtain ⟨_,⟨f,rfl⟩,hf,hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU a ha
    exact ⟨f,fun h => (PrimeSpectrum.mem_basicOpen f a).mp hf (h ▸ a.asIdeal.zero_mem),
      fun x hx y hy => iff_of_true (hle hx) (hle hy)⟩
  | union U _ V _ hu hv =>
    obtain ⟨f,hf,hU⟩ := hu
    obtain ⟨g,hg,hV⟩ := hv
    exact ⟨f*g,mul_ne_zero hf hg,fun x hx y hy =>
      or_congr (hU x (PrimeSpectrum.basicOpen_mul_le_left f g hx) y
        (PrimeSpectrum.basicOpen_mul_le_left f g hy))
        (hV x (PrimeSpectrum.basicOpen_mul_le_right f g hx) y
        (PrimeSpectrum.basicOpen_mul_le_right f g hy))⟩
  | compl _ _ h =>
    obtain ⟨f,hf,h⟩ := h
    exact ⟨f,hf,fun x hx y hy => not_congr (h x hx y hy)⟩

private theorem parameter_projection_fp :
    ((rename (Sum.inl : s → s ⊕ r) : MvPolynomial s ℂ →ₐ[ℂ] _).toRingHom).FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap ℂ (MvPolynomial s ℂ))
  · have he := (rename (Sum.inl : s → s ⊕ r) : MvPolynomial s ℂ →ₐ[ℂ] _).comp_algebraMap
    exact (congrArg RingHom.FinitePresentation he).mpr (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.mvPolynomial_of_finitePresentation (s ⊕ r)))
  · exact algebraMap_finiteType_iff_algebra_finiteType.mpr (Algebra.FiniteType.mvPolynomial ℂ s)

/-- Chevalley's theorem on complex points for finitely many equations and one inequation. -/
theorem constructible_projection (F : e → MvPolynomial (s ⊕ r) ℂ)
    (p : MvPolynomial (s ⊕ r) ℂ) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial s ℂ)), IsConstructible S ∧ ∀ a,
      pointToPoint a ∈ S ↔ ∃ z : r → ℂ, eval (Sum.elim a z) p ≠ 0 ∧
        ∀ i, eval (Sum.elim a z) (F i) = 0 := by
  let π := (rename (Sum.inl : s → s ⊕ r) : MvPolynomial s ℂ →ₐ[ℂ] _).toRingHom
  let T := PrimeSpectrum.zeroLocus (Set.range F) ∩ (PrimeSpectrum.basicOpen p : Set _)
  have hT : IsConstructible T :=
    ((PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_range F)).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl.inter
      ((PrimeSpectrum.isCompact_basicOpen p).isConstructible PrimeSpectrum.isOpen_basicOpen)
  refine ⟨PrimeSpectrum.comap π '' T,PrimeSpectrum.isConstructible_comap_image parameter_projection_fp hT,
    fun a => ⟨?_,?_⟩⟩
  · rintro ⟨q,⟨hq,hp⟩,he⟩
    have hn : p ∉ MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus q.asIdeal) := by
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
      exact hp
    rw [mem_vanishingIdeal_iff] at hn
    push_neg at hn
    obtain ⟨y,hy,hpy⟩ := hn
    have hparam (i : s) : y (Sum.inl i) = a i := by
      have hh : X i - C (a i) ∈ (pointToPoint a).asIdeal :=
        (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp)
      rw [← he] at hh
      have h := hy (π (X i - C (a i))) hh
      simpa [π,sub_eq_zero] using h
    let z (i : r) := y (.inr i)
    have heq : Sum.elim a z = y := funext fun i => by cases i with
      | inl j => exact (hparam j).symm
      | inr j => rfl
    exact ⟨z,heq ▸ hpy,fun i => heq ▸ hy _ (hq (Set.mem_range_self i))⟩
  · rintro ⟨z,hp,hF⟩
    let y := Sum.elim a z
    refine ⟨pointToPoint y,⟨?_,?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (mem_vanishingIdeal_singleton_iff _ _).mpr (hF i)
    · exact fun h => hp ((mem_vanishingIdeal_singleton_iff _ _).mp h)
    · apply PrimeSpectrum.ext
      ext f
      change π f ∈ vanishingIdeal {y} ↔ f ∈ vanishingIdeal {a}
      rw [mem_vanishingIdeal_singleton_iff,mem_vanishingIdeal_singleton_iff]
      exact (congrArg (· = 0) (eval_rename Sum.inl y f)).to_iff

/-- A Euclidean neighborhood in the projection implies a nonempty principal open
in that same projection. Both sides quantify over actual complex solutions. -/
theorem principal_open_of_neighborhood (F : e → MvPolynomial (s ⊕ r) ℂ)
    (p : MvPolynomial (s ⊕ r) ℂ) (a₀ : s → ℂ)
    (h : ∀ᶠ a in 𝓝 a₀, ∃ z : r → ℂ, eval (Sum.elim a z) p ≠ 0 ∧
      ∀ i, eval (Sum.elim a z) (F i) = 0) :
    ∃ f : MvPolynomial s ℂ, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 →
      ∃ z : r → ℂ, eval (Sum.elim a z) p ≠ 0 ∧ ∀ i, eval (Sum.elim a z) (F i) = 0 := by
  obtain ⟨S,hS,he⟩ := constructible_projection F p
  obtain ⟨f,hf,hconst⟩ := generically_constant hS
  have hfreq : ∃ᶠ a in 𝓝 a₀, eval a f ≠ 0 := by
    by_contra! hn
    simp only [Filter.Frequently,not_not] at hn
    have hz := (AnalyticOnNhd.eval_mvPolynomial f).eq_of_eventuallyEq
      (g := fun _ => (0 : ℂ)) analyticOnNhd_const hn
    exact hf (MvPolynomial.funext fun a => by rw [map_zero]; exact congrFun hz a)
  obtain ⟨a,ha,hasol⟩ := (hfreq.and_eventually h).exists
  have hb (b : s → ℂ) : pointToPoint b ∈ PrimeSpectrum.basicOpen f ↔ eval b f ≠ 0 :=
    not_congr (mem_vanishingIdeal_singleton_iff b f)
  exact ⟨f,hf,fun b hfb => (he b).mp <|
    (hconst _ ((hb a).mpr ha) _ ((hb b).mpr hfb)).mp ((he a).mpr hasol)⟩

end
end Eigencompatibility.IncidenceProjection

#print axioms Eigencompatibility.IncidenceProjection.principal_open_of_neighborhood
