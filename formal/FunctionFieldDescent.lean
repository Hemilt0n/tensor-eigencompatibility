import IncidenceProjection

/-! Descent of a single-valued constructible scalar observation over a field of
characteristic zero. The distinction between geometric and rational points is
essential in the step using separability. -/
namespace Eigencompatibility.FunctionFieldDescent
noncomputable section
open scoped Classical Polynomial
open MvPolynomial Topology

private theorem isolated_scalar {K L I : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] [IsAlgClosed L] (f : Polynomial K) (g : I → Polynomial K) (x : L)
    (hx : Polynomial.aeval x f ≠ 0) (hg : ∀ i, Polynomial.aeval x (g i) = 0)
    (unique : ∀ y : L, Polynomial.aeval y f ≠ 0 → (∀ i, Polynomial.aeval y (g i) = 0) → y = x) :
    x ∈ (algebraMap K L).range := by
  classical
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨i,hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra! hall
    let P := (Polynomial.X - Polynomial.C x) * f.map (algebraMap K L)
    have hP : P ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero x)
      (Polynomial.map_ne_zero (fun he => hx (he ▸ map_zero _)))
    obtain ⟨y,hy⟩ : ∃ y : L, P.eval y ≠ 0 := by
      by_contra! he; exact hP (Polynomial.funext fun y => (he y).trans Polynomial.eval_zero.symm)
    have hy' : (y-x) * Polynomial.aeval y f ≠ 0 := by simpa [P,Polynomial.aeval_def] using hy
    have h := unique y (mul_ne_zero_iff.mp hy').2 (fun i => by rw [hall,map_zero])
    exact (sub_ne_zero.mp (mul_ne_zero_iff.mp hy').1) h
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨g i,hi,hg i⟩).isIntegral
  let B := IntermediateField.adjoin K {x}
  let z : B := ⟨x,IntermediateField.mem_adjoin_simple_self K x⟩
  have hev (p : Polynomial K) : (Polynomial.aeval z p : B).val = Polynomial.aeval x p :=
    Polynomial.aeval_algHom_apply B.val z p |>.symm
  have hu (φ : B →ₐ[K] L) : φ z = x := by
    apply unique
    · have hne : Polynomial.aeval z f ≠ 0 := fun h => hx ((hev f).symm.trans (congrArg Subtype.val h))
      rw [Polynomial.aeval_algHom_apply]
      exact fun h => hne (φ.injective (h.trans φ.map_zero.symm))
    · intro i
      rw [Polynomial.aeval_algHom_apply]
      have hzero : Polynomial.aeval z (g i) = 0 := Subtype.ext ((hev _).trans (hg i))
      rw [hzero,map_zero]
  letI := IntermediateField.fintypeOfAlgHomAdjoinIntegral (K := L) K hint
  haveI : Subsingleton (B →ₐ[K] L) := ⟨fun φ ψ => IntermediateField.adjoin_algHom_ext K (by
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (hu φ).trans (hu ψ).symm)⟩
  haveI : Nonempty (B →ₐ[K] L) := ⟨B.val⟩
  apply minpoly.natDegree_eq_one_iff.mp
  rw [← IntermediateField.card_algHom_adjoin_integral K hint
    (PerfectField.separable_of_irreducible (minpoly.irreducible hint)) (IsAlgClosed.splits_codomain (k := L) _)]
  exact Fintype.card_eq_one_of_forall_eq (i := B.val) (fun _ => Subsingleton.elim _ _)

/-- The kernel of evaluation at a point with coordinates in an extension field. -/
def evalPrime {σ L : Type*} [Field L] [Algebra ℂ L] (x : σ → L) :
    PrimeSpectrum (MvPolynomial σ ℂ) :=
  ⟨RingHom.ker (aeval x).toRingHom, RingHom.ker_isPrime _⟩

private theorem evalPrime_complex {σ : Type*} (x : σ → ℂ) : evalPrime x = pointToPoint x := by
  apply PrimeSpectrum.ext
  ext p
  exact (mem_vanishingIdeal_singleton_iff x p).symm

theorem cell_mem {σ L : Type*} [Field L] [Algebra ℂ L]
    (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ ℂ)) (x : σ → L) :
    evalPrime x ∈ C.toSet ↔ aeval x C.f ≠ 0 ∧ ∀ i, aeval x (C.g i) = 0 := by
  change (Set.range C.g ⊆ (evalPrime x).asIdeal ∧ ¬ ({C.f} : Set _) ⊆ (evalPrime x).asIdeal) ↔ _
  simp only [Set.range_subset_iff,Set.singleton_subset_iff]
  exact and_comm

theorem complex_point_in_cell {σ : Type*} [Fintype σ]
    {S : Set (PrimeSpectrum (MvPolynomial σ ℂ))} (hs : IsConstructible S) {q} (hq : q ∈ S) :
    ∃ x : σ → ℂ, q.asIdeal ≤ (evalPrime x).asIdeal ∧ evalPrime x ∈ S := by
  obtain ⟨T,rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  simp only [PrimeSpectrum.ConstructibleSetData.toSet,Set.mem_iUnion,exists_prop] at hq ⊢
  obtain ⟨C,hC,hq⟩ := hq
  have hp : C.f ∉ vanishingIdeal (zeroLocus q.asIdeal) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact fun h => hq.2 (Set.singleton_subset_iff.mpr h)
  rw [mem_vanishingIdeal_iff] at hp
  push_neg at hp
  obtain ⟨x,hx,hf⟩ := hp
  exact ⟨x,hx,C,hC,(cell_mem C x).mpr ⟨hf,fun i => hx _ (hq.1 (Set.mem_range_self i))⟩⟩

private theorem poly_fp {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) : f.toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap ℂ (MvPolynomial σ ℂ))
  · exact (congrArg RingHom.FinitePresentation f.comp_algebraMap).mpr
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.mvPolynomial_of_finitePresentation τ))
  · exact algebraMap_finiteType_iff_algebra_finiteType.mpr (Algebra.FiniteType.mvPolynomial ℂ σ)

theorem evalPrime_subst {σ τ L : Type*} [Field L] [Algebra ℂ L]
    (f : τ → MvPolynomial σ ℂ) (x : σ → L) :
    PrimeSpectrum.comap (aeval f).toRingHom (evalPrime x) = evalPrime (fun i => aeval x (f i)) := by
  apply PrimeSpectrum.ext
  ext p
  change aeval x (aeval f p) = 0 ↔ aeval _ p = 0
  rw [comp_aeval_apply]

/-- The image of a constructible set under polynomial coordinates, with lifting
of complex points in that image even when its spectral witness is non-closed. -/
theorem image_on_complex_points {σ τ : Type*} [Fintype σ] [Fintype τ] (f : τ → MvPolynomial σ ℂ)
    (S : Set (PrimeSpectrum (MvPolynomial σ ℂ))) (hs : IsConstructible S) :
    let T := PrimeSpectrum.comap (aeval f).toRingHom '' S
    IsConstructible T ∧ ∀ y : τ → ℂ, evalPrime y ∈ T ↔
      ∃ x : σ → ℂ, evalPrime x ∈ S ∧ ∀ i, eval x (f i) = y i := by
  refine ⟨PrimeSpectrum.isConstructible_comap_image (poly_fp _) hs,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨x,hx,hS⟩ := complex_point_in_cell hs hq
    refine ⟨x,hS,fun i => ?_⟩
    have hm : X i - C (y i) ∈ (evalPrime y).asIdeal := by change eval y _ = 0; simp
    rw [← he] at hm
    have hv := hx hm
    change eval x (aeval f (X i - C (y i))) = 0 at hv
    simpa [sub_eq_zero] using hv
  · rintro ⟨x,hx,he⟩
    exact ⟨evalPrime x,hx,(evalPrime_subst f x).trans (congrArg evalPrime (funext he))⟩

theorem preimage_constructible {σ τ : Type*} (f : τ → MvPolynomial σ ℂ)
    {S : Set (PrimeSpectrum (MvPolynomial τ ℂ))} (hs : IsConstructible S) :
    IsConstructible (PrimeSpectrum.comap (aeval f).toRingHom ⁻¹' S) := by
  obtain ⟨T,rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  rw [← PrimeSpectrum.ConstructibleSetData.toSet_map]
  exact PrimeSpectrum.ConstructibleSetData.isConstructible_toSet _

private def pairObs {σ L : Type*} (a : σ → L) (b : L) := Sum.elim a (fun _ : Unit => b)

private def selectVar {σ : Type*} (b : Bool) : σ ⊕ Unit → MvPolynomial (σ ⊕ Bool) ℂ :=
  Sum.elim (fun i => X (.inl i)) (fun _ => X (.inr b))

private theorem select_prime {σ E : Type*} [Field E] [Algebra ℂ E] (v : σ ⊕ Bool → E) (b : Bool) :
    PrimeSpectrum.comap (aeval (selectVar b)).toRingHom (evalPrime v) =
      evalPrime (pairObs (v ∘ Sum.inl) (v (.inr b))) := by
  rw [evalPrime_subst]
  congr 1
  funext i
  cases i <;> simp [selectVar,pairObs,Function.comp_def]

/-- A constructible graph with single-valued complex fibers has single-valued
geometric fibers after any field extension. -/
private theorem geometric_unique {σ : Type*} [Fintype σ]
    {S : Set (PrimeSpectrum (MvPolynomial (σ ⊕ Unit) ℂ))} (hs : IsConstructible S)
    (hu : ∀ (x : σ → ℂ) (y z : ℂ), evalPrime (pairObs x y) ∈ S →
      evalPrime (pairObs x z) ∈ S → y = z)
    {L : Type*} [Field L] [Algebra ℂ L] (x : σ → L) (y z : L)
    (hy : evalPrime (pairObs x y) ∈ S) (hz : evalPrime (pairObs x z) ∈ S) : y = z := by
  classical
  let h := selectVar (σ := σ)
  let Δ : MvPolynomial (σ ⊕ Bool) ℂ := X (.inr true) - X (.inr false)
  let T := (PrimeSpectrum.comap (aeval (h true)).toRingHom ⁻¹' S) ∩
    (PrimeSpectrum.comap (aeval (h false)).toRingHom ⁻¹' S) ∩ (PrimeSpectrum.basicOpen Δ : Set _)
  have ht : IsConstructible T := ((preimage_constructible _ hs).inter
    (preimage_constructible _ hs)).inter ((PrimeSpectrum.isCompact_basicOpen Δ).isConstructible
      PrimeSpectrum.isOpen_basicOpen)
  by_contra hn
  let v := Sum.elim x (fun b : Bool => if b then y else z)
  have hm : evalPrime v ∈ T := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change PrimeSpectrum.comap (aeval (selectVar true)).toRingHom (evalPrime v) ∈ S
      rw [select_prime]
      exact hy
    · change PrimeSpectrum.comap (aeval (selectVar false)).toRingHom (evalPrime v) ∈ S
      rw [select_prime]
      exact hz
    · change aeval v Δ ≠ 0
      simpa [v,Δ,sub_ne_zero] using hn
  obtain ⟨w,_,⟨hl,hr⟩,hne⟩ := complex_point_in_cell ht hm
  have h₁ := (select_prime w true) ▸ (show PrimeSpectrum.comap (aeval (selectVar true)).toRingHom (evalPrime w) ∈ S from hl)
  have h₂ := (select_prime w false) ▸ (show PrimeSpectrum.comap (aeval (selectVar false)).toRingHom (evalPrime w) ∈ S from hr)
  have he := hu _ _ _ h₁ h₂
  apply hne
  change aeval w Δ = 0
  simp [Δ,he]

private def specialize {σ K : Type*} [Field K] [Algebra ℂ K] (a : σ → K) :
    MvPolynomial (σ ⊕ Unit) ℂ →ₐ[ℂ] Polynomial K :=
  aeval (Sum.elim (Polynomial.C ∘ a) (fun _ => Polynomial.X))

private theorem specialize_eval {σ K L : Type*} [Field K] [Field L] [Algebra ℂ K]
    [Algebra K L] [Algebra ℂ L] [IsScalarTower ℂ K L] (a : σ → K) (b : L) (p) :
    Polynomial.aeval b (specialize a p) = aeval (pairObs (algebraMap K L ∘ a) b) p := by
  let φ := (Polynomial.aeval b : Polynomial K →ₐ[K] L).restrictScalars ℂ
  change φ (aeval _ p) = _
  rw [comp_aeval_apply]
  apply congrArg (fun y : σ ⊕ Unit → L => aeval y p)
  funext i
  cases i <;> simp [φ,pairObs,Function.comp_def]

theorem scalar_descent {σ : Type*} [Fintype σ]
    {S : Set (PrimeSpectrum (MvPolynomial (σ ⊕ Unit) ℂ))} (hs : IsConstructible S)
    (hu : ∀ (x : σ → ℂ) (y z : ℂ), evalPrime (pairObs x y) ∈ S →
      evalPrime (pairObs x z) ∈ S → y = z)
    {L : Type*} [Field L] [Algebra ℂ L] (x : σ → L) (y : L)
    (hy : evalPrime (pairObs x y) ∈ S) : y ∈ IntermediateField.adjoin ℂ (Set.range x) := by
  classical
  let K := IntermediateField.adjoin ℂ (Set.range x)
  let Ω := AlgebraicClosure L
  let lift := IsScalarTower.toAlgHom ℂ L Ω
  let a (i : σ) : K := ⟨x i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  let v := pairObs (algebraMap K Ω ∘ a) (lift y)
  have hbase : v = fun i => lift (pairObs x y i) := by
    funext i; cases i <;> rfl
  have he : evalPrime v = evalPrime (pairObs x y) := by
    apply PrimeSpectrum.ext
    ext p
    change aeval v p = 0 ↔ aeval (pairObs x y) p = 0
    rw [hbase,← comp_aeval_apply (pairObs x y) lift]
    exact map_eq_zero_iff _ lift.injective
  obtain ⟨T,hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  have hv : evalPrime v ∈ T.toSet := hT.symm ▸ he.symm ▸ hy
  simp only [PrimeSpectrum.ConstructibleSetData.toSet,Set.mem_iUnion,exists_prop] at hv
  obtain ⟨C,hC,hv⟩ := hv
  have h (z : Ω) : evalPrime (pairObs (algebraMap K Ω ∘ a) z) ∈ C.toSet ↔
      Polynomial.aeval z (specialize a C.f) ≠ 0 ∧ ∀ i, Polynomial.aeval z (specialize a (C.g i)) = 0 := by
    simp only [cell_mem,specialize_eval]
  obtain ⟨w,hw⟩ := isolated_scalar (specialize a C.f) (fun i => specialize a (C.g i)) (lift y)
    ((h _).mp hv).1 ((h _).mp hv).2 (by
      intro z hf hg
      apply geometric_unique hs hu (algebraMap K Ω ∘ a) z (lift y) _ (he.symm ▸ hy)
      rw [← hT]
      simp only [PrimeSpectrum.ConstructibleSetData.toSet,Set.mem_iUnion,exists_prop]
      exact ⟨C,hC,(h z).mpr ⟨hf,hg⟩⟩)
  have eq : (w : L) = y := lift.injective hw
  exact eq ▸ w.property

/-- On a constructible incidence locus, equality of observable fibers on complex
points forces the corresponding inclusion of generated function fields. -/
theorem observation_descent {σ τ : Type*} [Fintype σ] [Fintype τ]
    (A : τ → MvPolynomial σ ℂ) (b : MvPolynomial σ ℂ)
    {W : Set (PrimeSpectrum (MvPolynomial σ ℂ))} (hW : IsConstructible W)
    (hdet : ∀ x z : σ → ℂ, evalPrime x ∈ W → evalPrime z ∈ W →
      (∀ i, eval x (A i) = eval z (A i)) → eval x b = eval z b)
    {L : Type*} [Field L] [Algebra ℂ L] (v : σ → L) (hv : evalPrime v ∈ W) :
    aeval v b ∈ IntermediateField.adjoin ℂ (Set.range fun i => aeval v (A i)) := by
  let obs := pairObs A b
  obtain ⟨hs,hlift⟩ := image_on_complex_points obs W hW
  apply scalar_descent hs
  · intro x y z hy hz
    obtain ⟨u,hu,he⟩ := (hlift _).mp hy
    obtain ⟨w,hw,hf⟩ := (hlift _).mp hz
    exact (he (.inr ())).symm.trans <| (hdet u w hu hw
      (fun i => (he (.inl i)).trans (hf (.inl i)).symm)).trans (hf (.inr ()))
  · refine ⟨evalPrime v,hv,(evalPrime_subst obs v).trans ?_⟩
    apply congrArg evalPrime
    funext i; cases i <;> rfl

end
end Eigencompatibility.FunctionFieldDescent
