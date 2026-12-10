import FunctionFieldDescent

/-! Function fields of closures of polynomial observations of constructible incidences. -/
namespace Eigencompatibility.FunctionFieldDescent
noncomputable section
open scoped Classical
open MvPolynomial Topology

variable {s t : Type} [Fintype s] [Fintype t]

def observed {u : Type*} (A : u → MvPolynomial s ℂ) (x : s → ℂ) := fun i => eval x (A i)

def imageOver {u : Type*} (W : Set (PrimeSpectrum (MvPolynomial s ℂ)))
    (param : t → MvPolynomial s ℂ) (f : MvPolynomial t ℂ) (A : u → MvPolynomial s ℂ) :
    Set (u → ℂ) :=
  observed A '' {x | evalPrime x ∈ W ∧ eval (observed param x) f ≠ 0}

def FiberDetermines {u v : Type*} (W : Set (PrimeSpectrum (MvPolynomial s ℂ)))
    (A : u → MvPolynomial s ℂ) (B : v → MvPolynomial s ℂ) :=
  ∀ x y : s → ℂ, evalPrime x ∈ W → evalPrime y ∈ W → observed A x = observed A y →
    observed B x = observed B y

theorem nonzero_value {σ : Type*} {f : MvPolynomial σ ℂ} (h : f ≠ 0) : ∃ x, eval x f ≠ 0 := by
  by_contra! hn
  exact h (MvPolynomial.funext fun x => (hn x).trans (map_zero _).symm)

private theorem generic_in_image (param : t → MvPolynomial s ℂ)
    {W : Set (PrimeSpectrum (MvPolynomial s ℂ))} (hW : IsConstructible W)
    (hdom : ∃ g : MvPolynomial t ℂ, g ≠ 0 ∧ ∀ a, eval a g ≠ 0 →
      ∃ x, evalPrime x ∈ W ∧ observed param x = a) :
    ∃ q ∈ W, (PrimeSpectrum.comap (aeval (R := ℂ) param).toRingHom q).asIdeal = ⊥ := by
  obtain ⟨hs,he⟩ := image_on_complex_points param W hW
  obtain ⟨g,hg,hdom⟩ := hdom
  obtain ⟨f,hf,hconst⟩ := IncidenceProjection.generically_constant hs
  obtain ⟨a,ha⟩ := nonzero_value (mul_ne_zero hf hg)
  rw [map_mul,mul_ne_zero_iff] at ha
  obtain ⟨x,hx,hobs⟩ := hdom a ha.2
  let η : PrimeSpectrum (MvPolynomial t ℂ) := ⟨⊥,Ideal.bot_prime⟩
  obtain ⟨q,hq,hη⟩ := (hconst (evalPrime a) ha.1 η hf).mp
    ((he a).mpr ⟨x,hx,congrFun hobs⟩)
  exact ⟨q,hq,congrArg PrimeSpectrum.asIdeal hη⟩

private def atPrime (q : PrimeSpectrum (MvPolynomial s ℂ)) :
    MvPolynomial s ℂ →ₐ[ℂ] FractionRing (MvPolynomial s ℂ ⧸ q.asIdeal) :=
  (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ q.asIdeal)

omit [Fintype s] in
private theorem eval_atPrime (q : PrimeSpectrum (MvPolynomial s ℂ)) :
    aeval (fun i => atPrime q (X i)) = atPrime q := by ext; simp

omit [Fintype s] in
private theorem atPrime_mem (q : PrimeSpectrum (MvPolynomial s ℂ)) (b : MvPolynomial s ℂ) :
    atPrime q b = 0 ↔ b ∈ q.asIdeal := by
  change algebraMap (MvPolynomial s ℂ ⧸ q.asIdeal) (FractionRing (MvPolynomial s ℂ ⧸ q.asIdeal))
    (Ideal.Quotient.mk q.asIdeal b) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]

/-- One generic point calculates the *vanishing ideal of the complex image*
for every family of polynomial observations determined by the parameters.
The same principal open works for all those observations. -/
theorem generic_image_ideal (param : t → MvPolynomial s ℂ)
    {W : Set (PrimeSpectrum (MvPolynomial s ℂ))} (hW : IsConstructible W)
    (hdom : ∃ g : MvPolynomial t ℂ, g ≠ 0 ∧ ∀ a, eval a g ≠ 0 →
      ∃ x, evalPrime x ∈ W ∧ observed param x = a) :
    ∃ (q : PrimeSpectrum (MvPolynomial s ℂ)) (v : s → FractionRing (MvPolynomial s ℂ ⧸ q.asIdeal))
      (f : MvPolynomial t ℂ), f ≠ 0 ∧ evalPrime v ∈ W ∧
      AlgebraicIndependent ℂ (fun i => aeval v (param i)) ∧
      (∀ a, eval a f ≠ 0 → ∃ x, evalPrime x ∈ W ∧ observed param x = a) ∧
      ∀ {u : Type} (A : u → MvPolynomial s ℂ), FiberDetermines W param A →
        vanishingIdeal (imageOver W param f A) = (evalPrime (fun i => aeval v (A i))).asIdeal := by
  classical
  obtain ⟨q,hq,hker⟩ := generic_in_image param hW hdom
  let v (i : s) := atPrime q (X i)
  have hev : aeval v = atPrime q := eval_atPrime q
  have hqv : evalPrime v = q := by
    apply PrimeSpectrum.ext
    ext p
    change aeval v p = 0 ↔ _
    rw [hev,atPrime_mem]
  have hi : AlgebraicIndependent ℂ (fun i => aeval v (param i)) := by
    apply algebraicIndependent_iff_ker_eq_bot.mpr
    exact (congrArg PrimeSpectrum.asIdeal (evalPrime_subst param v).symm).trans (by rwa [hqv])
  obtain ⟨T,hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hW
  have hqT : q ∈ T.toSet := hT.symm ▸ hq
  simp only [PrimeSpectrum.ConstructibleSetData.toSet,Set.mem_iUnion,exists_prop] at hqT
  obtain ⟨C,hC,hcell⟩ := hqT
  let U : Set (PrimeSpectrum (MvPolynomial s ℂ)) := PrimeSpectrum.zeroLocus (q.asIdeal : Set (MvPolynomial s ℂ)) ∩
    (PrimeSpectrum.basicOpen C.f : Set (PrimeSpectrum (MvPolynomial s ℂ)))
  have hU : IsConstructible U := by
    obtain ⟨p,hp⟩ := (IsNoetherian.noetherian q.asIdeal)
    have eq : PrimeSpectrum.zeroLocus (q.asIdeal : Set (MvPolynomial s ℂ)) =
        PrimeSpectrum.zeroLocus (p : Set (MvPolynomial s ℂ)) := by
      change Ideal.span (p : Set _) = q.asIdeal at hp
      rw [← hp,PrimeSpectrum.zeroLocus_span]
    dsimp only [U]
    rw [eq]
    exact ((PrimeSpectrum.isRetrocompact_zeroLocus_compl p.finite_toSet).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl.inter
      ((PrimeSpectrum.isCompact_basicOpen C.f).isConstructible PrimeSpectrum.isOpen_basicOpen)
  have hUq : q ∈ U := ⟨Set.Subset.rfl,fun h => hcell.2 (Set.singleton_subset_iff.mpr h)⟩
  have hUW : U ⊆ W := by
    intro b hb
    rw [← hT]
    simp only [PrimeSpectrum.ConstructibleSetData.toSet,Set.mem_iUnion,exists_prop]
    exact ⟨C,hC,fun _ hm => hb.1 (hcell.1 hm),fun h => hb.2 (Set.singleton_subset_iff.mp h)⟩
  obtain ⟨hs,he⟩ := image_on_complex_points param U hU
  obtain ⟨f,hf,hconst⟩ := IncidenceProjection.generically_constant hs
  have hη : PrimeSpectrum.comap (aeval param).toRingHom q ∈ PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.mem_basicOpen,hker,Ideal.mem_bot]
    exact hf
  have cover (a : t → ℂ) (ha : eval a f ≠ 0) : ∃ x, evalPrime x ∈ U ∧ observed param x = a := by
    obtain ⟨x,hx,h⟩ := (he a).mp ((hconst _ hη (evalPrime a) ha).mp ⟨q,hUq,rfl⟩)
    exact ⟨x,hx,funext h⟩
  refine ⟨q,v,f,hf,hqv.symm ▸ hq,hi,fun a ha => ?_,fun A hA => ?_⟩
  · obtain ⟨x,hx,h⟩ := cover a ha
    exact ⟨x,hUW hx,h⟩
  · ext p
    let b := aeval A p
    have ev (x : s → ℂ) : eval (observed A x) p = eval x b :=
      (comp_aeval_apply A (aeval x) p).symm
    have eb : aeval (fun i => aeval v (A i)) p = 0 ↔ b ∈ q.asIdeal := by
      rw [← comp_aeval_apply A (aeval v),hev]
      exact atPrime_mem _ _
    change (∀ z ∈ imageOver W param f A, eval z p = 0) ↔ aeval (fun i => aeval v (A i)) p = 0
    rw [eb]
    constructor
    · intro h
      by_contra hb
      let g := C.f * aeval param f * b
      have hg : g ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim
        (fun h' => (q.isPrime.mem_or_mem h').elim hUq.2 hη) hb
      have hn : g ∉ vanishingIdeal (zeroLocus q.asIdeal) := by
        rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
      rw [mem_vanishingIdeal_iff] at hn
      push_neg at hn
      obtain ⟨x,hx,hg⟩ := hn
      change eval x (C.f * aeval param f * b) ≠ 0 at hg
      rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hg
      have hf' : eval (observed param x) f ≠ 0 := by
        change aeval (fun i => aeval x (param i)) f ≠ 0
        rw [← comp_aeval_apply param (aeval x)]
        exact hg.1.2
      exact hg.2 ((ev x).symm.trans (h _ ⟨x,⟨hUW ⟨hx,hg.1.1⟩,hf'⟩,rfl⟩))
    · rintro hb _ ⟨x,⟨hx,hf'⟩,rfl⟩
      obtain ⟨y,hy,he⟩ := cover _ hf'
      rw [← hA y x (hUW hy) hx he,ev]
      exact hy.1 hb

/-- After restriction to a dense principal open of the parameters, further
nonempty principal-open restrictions give precisely the same image closure.
The output coordinates may satisfy arbitrary algebraic relations. -/
theorem generic_image_stability (P : t → MvPolynomial s ℂ)
    {W : Set (PrimeSpectrum (MvPolynomial s ℂ))} (hW : IsConstructible W)
    (hdom : ∃ g : MvPolynomial t ℂ, g ≠ 0 ∧ ∀ a, eval a g ≠ 0 →
      ∃ x, evalPrime x ∈ W ∧ observed P x = a) :
    ∃ f : MvPolynomial t ℂ, f ≠ 0 ∧
      ∀ {u : Type} (A : u → MvPolynomial s ℂ), FiberDetermines W P A →
      ∀ g : MvPolynomial t ℂ, g ≠ 0 → vanishingIdeal (imageOver W P (f*g) A) = vanishingIdeal (imageOver W P f A) := by
  classical
  obtain ⟨q,v,f,hf,hv,hi,_,ideals⟩ := generic_image_ideal P hW hdom
  refine ⟨f,hf,fun A hA g hg => le_antisymm ?_ ?_⟩
  · rw [ideals A hA]
    intro p hp
    change aeval (fun i => aeval v (A i)) p = 0
    by_contra hn
    let b := aeval P (f*g) * aeval A p
    have hparam : aeval v (aeval P (f*g)) ≠ 0 := by
      rw [comp_aeval_apply]
      exact fun h => (mul_ne_zero hf hg) ((algebraicIndependent_iff.mp hi) _ h)
    have hne : aeval v b ≠ 0 := by
      change aeval v (_ * _) ≠ 0
      rw [map_mul,comp_aeval_apply A (aeval v)]
      exact mul_ne_zero hparam hn
    let U := W ∩ (PrimeSpectrum.basicOpen b : Set _)
    have hU : IsConstructible U := hW.inter ((PrimeSpectrum.isCompact_basicOpen b).isConstructible
      PrimeSpectrum.isOpen_basicOpen)
    obtain ⟨x,_,hx,hb⟩ := complex_point_in_cell hU (q := evalPrime v) ⟨hv,hne⟩
    change aeval x (aeval P (f*g) * aeval A p) ≠ 0 at hb
    rw [map_mul,comp_aeval_apply P (aeval x),comp_aeval_apply A (aeval x),mul_ne_zero_iff] at hb
    exact hb.2 (hp _ ⟨x,⟨hx,hb.1⟩,rfl⟩)
  · apply vanishingIdeal_anti_mono
    rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    rw [map_mul,mul_ne_zero_iff] at h
    exact ⟨x,⟨hx,h.1⟩,rfl⟩

/-- The function field of the kernel of evaluation is the subfield generated
by the observed coordinates, including when those coordinates satisfy relations. -/
def observationFieldEquiv {L u : Type} [Field L] [Algebra ℂ L] (y : u → L) :
    FractionRing (MvPolynomial u ℂ ⧸ (evalPrime y).asIdeal) ≃ₐ[ℂ]
      IntermediateField.adjoin ℂ (Set.range y) := by
  let K := IntermediateField.adjoin ℂ (Set.range y)
  let z (i : u) : K := ⟨y i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have ev (p : MvPolynomial u ℂ) : (aeval z p : K).val = aeval y p :=
    comp_aeval_apply z K.val p
  let R := MvPolynomial u ℂ ⧸ (evalPrime y).asIdeal
  let φ : R →ₐ[ℂ] K := Ideal.Quotient.liftₐ _ (aeval z) (fun p hp => Subtype.ext ((ev p).trans hp))
  have hφ : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ev p).symm.trans (congrArg Subtype.val hu))
  let ψ : FractionRing R →ₐ[ℂ] K := IsFractionRing.liftAlgHom hφ
  have hψ (p : MvPolynomial u ℂ) :
      ψ (algebraMap R _ (Ideal.Quotient.mk _ p)) = aeval z p :=
    IsFractionRing.lift_algebraMap hφ _
  apply AlgEquiv.ofBijective ψ
  refine ⟨ψ.injective,fun w => ?_⟩
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_range_iff ℂ y w).mp w.property
  refine ⟨algebraMap R _ (Ideal.Quotient.mk _ p) / algebraMap R _ (Ideal.Quotient.mk _ q),?_⟩
  rw [map_div₀,hψ,hψ]
  exact Subtype.ext ((congrArg₂ (· / ·) (ev p) (ev q)).trans he.symm)

theorem determined_subfield {u : Type} [Fintype u] {i : Type}
    {W : Set (PrimeSpectrum (MvPolynomial s ℂ))} (hW : IsConstructible W)
    (A : u → MvPolynomial s ℂ) (B : i → MvPolynomial s ℂ) (h : FiberDetermines W A B)
    {L : Type} [Field L] [Algebra ℂ L] (v : s → L) (hv : evalPrime v ∈ W) :
    IntermediateField.adjoin ℂ (Set.range fun j => aeval v (B j)) ≤
      IntermediateField.adjoin ℂ (Set.range fun j => aeval v (A j)) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨j,rfl⟩
  exact observation_descent A (B j) hW
    (fun x y hx hy he => congrFun (h x y hx hy (funext he)) j) v hv

/-- Two polynomial models that identify exactly the same complex fibers have
isomorphic fields of rational functions on the closures of their generic images. -/
theorem generic_image_birational {u i : Type} [Fintype u] [Fintype i]
    {W : Set (PrimeSpectrum (MvPolynomial s ℂ))} (hW : IsConstructible W)
    (P : t → MvPolynomial s ℂ) (A : u → MvPolynomial s ℂ) (B : i → MvPolynomial s ℂ)
    (hdom : ∃ g : MvPolynomial t ℂ, g ≠ 0 ∧ ∀ a, eval a g ≠ 0 →
      ∃ x, evalPrime x ∈ W ∧ observed P x = a)
    (hP : FiberDetermines W P A) (hAB : FiberDetermines W A B) (hBA : FiberDetermines W B A) :
    ∃ f : MvPolynomial t ℂ, f ≠ 0 ∧
      (∀ a, eval a f ≠ 0 → ∃ x, evalPrime x ∈ W ∧ observed P x = a) ∧
      (vanishingIdeal (imageOver W P f A)).IsPrime ∧ (vanishingIdeal (imageOver W P f B)).IsPrime ∧
      Nonempty (FractionRing (MvPolynomial u ℂ ⧸ vanishingIdeal (imageOver W P f A)) ≃ₐ[ℂ]
        FractionRing (MvPolynomial i ℂ ⧸ vanishingIdeal (imageOver W P f B))) := by
  obtain ⟨q,v,f,hf,hv,_,hc,hi⟩ := generic_image_ideal P hW hdom
  refine ⟨f,hf,hc,?_⟩
  rw [hi A hP,hi B (fun x y hx hy he => hAB x y hx hy (hP x y hx hy he))]
  let a j := aeval v (A j)
  let b j := aeval v (B j)
  have eq : IntermediateField.adjoin ℂ (Set.range a) = IntermediateField.adjoin ℂ (Set.range b) :=
    le_antisymm (determined_subfield hW B A hBA v hv) (determined_subfield hW A B hAB v hv)
  exact ⟨(evalPrime a).isPrime,(evalPrime b).isPrime,⟨(observationFieldEquiv a).trans
    ((IntermediateField.equivOfEq eq).trans (observationFieldEquiv b).symm)⟩⟩

end
end Eigencompatibility.FunctionFieldDescent
