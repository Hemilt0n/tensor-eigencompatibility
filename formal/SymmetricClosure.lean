import ConfigurationClosure

/-! The affine symmetric-power quotient of the labeled point coordinates. The
permutation groups in different output modes act independently. -/
namespace Eigencompatibility.ConfigurationFamily
noncomputable section
open scoped Classical BigOperators
open MvPolynomial Dimensions EigenpointRecovery EigenpointScheme ProjectiveFiber FunctionFieldDescent
variable {ι J u : Type} [Fintype ι] [Fintype J] [Fintype u]

abbrev Labels (d : ℕ) (J ι : Type) := Fin (d+2) × (J × ι)

def permute {d : ℕ} (e : Fin (d+2) → Equiv.Perm J) (v : Labels d J ι) :
    Labels d J ι := (v.1,(e v.1 v.2.1,v.2.2))

def invariantRing (d : ℕ) (J ι : Type) : Subalgebra ℂ (MvPolynomial (Labels d J ι) ℂ) where
  carrier := {p | ∀ e : Fin (d+2) → Equiv.Perm J, rename (permute e) p = p}
  algebraMap_mem' a e := by simp [algebraMap_eq]
  add_mem' hp hq e := by rw [map_add,hp e,hq e]
  mul_mem' hp hq e := by rw [map_mul,hp e,hq e]

omit [Fintype ι] in
/-- Every polynomial that is invariant on the chosen point locus is the
restriction of an ambient invariant. This also applies to the hyperplanes
normalizing projective representatives in each mode. -/
theorem lift_invariant_restriction {d : ℕ} (S : Set (Labels d J ι → ℂ))
    (p : MvPolynomial (Labels d J ι) ℂ)
    (hp : ∀ x ∈ S, ∀ e : Fin (d+2) → Equiv.Perm J, eval (x ∘ permute e) p = eval x p) :
    ∃ q : invariantRing d J ι, ∀ x ∈ S, eval x q.val = eval x p := by
  classical
  let G := Fin (d+2) → Equiv.Perm J
  let a (e : G) := rename (permute e) p
  let c : ℂ := Fintype.card G
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let q := C c⁻¹ * ∑ e : G, a e
  refine ⟨⟨q,fun g => ?_⟩,fun x hx => ?_⟩
  · have re (e : G) : rename (permute g) (a e) = a (g*e) := by
      change rename (permute g) (rename (permute e) p) = rename (permute (g*e)) p
      rw [rename_rename]
      rfl
    simp only [q,map_mul,rename_C,map_sum,re]
    exact congrArg (C c⁻¹ * ·) (Equiv.sum_comp (Equiv.mulLeft g) a)
  · change eval x q = eval x p
    simp only [q,map_mul,eval_C,map_sum,a,eval_rename,hp x hx,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    change c⁻¹ * (c * eval x p) = eval x p
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

private def invObs (d : ℕ) (p : invariantRing d J ι) : MvPolynomial (IncVars d ι J) ℂ :=
  rename (fun v => .inr (.inl v)) p.val

omit [Fintype ι] [Fintype J] in
private theorem eval_invObs {d : ℕ} (p : invariantRing d J ι) (v : IncVars d ι J → ℂ) :
    eval v (invObs d p) = eval (fun z => pointsOf v z.1 z.2) p.val := eval_rename _ _ _

omit [Fintype ι] [Fintype J] in
private theorem invariant_perm {d : ℕ} (p : invariantRing d J ι) (x y : Labels d J ι → ℂ)
    (e : Fin (d+2) → Equiv.Perm J) (h : ∀ z, x z = y (permute e z)) : eval x p.val = eval y p.val := by
  have he := eval_rename (permute e) y p.val
  rw [p.property e] at he
  exact (congrArg (fun z => eval z p.val) (funext h)).trans he.symm

private def chowInvariant {d : ℕ} (i : Fin (d+2) × ChowCoordinates.Index J ι) : invariantRing d J ι :=
  ⟨rename (Prod.mk i.1) (ChowCoordinates.coefficient i.2),fun e => MvPolynomial.funext fun x => by
    rw [eval_rename,eval_rename,eval_rename]
    exact (ChowCoordinates.eq_iff_coefficients _ _).mp
      (ChowCoordinates.chow_of_perm (e i.1) (fun _ _ => rfl)) i.2⟩

private theorem chow_in_obs {d : ℕ} (i : Fin (d+2) × ChowCoordinates.Index J ι) :
    invObs d (chowInvariant i) = chowObs d i := by
  change rename _ (rename _ _) = rename _ _
  rw [rename_rename]
  rfl

/-- Ideal of the generic tensor image in the actual ring of invariant polynomials.
Its quotient is the coordinate ring of the image closure in the affine quotient. -/
def symmetricIdeal (d : ℕ) (J : Type) [Fintype J] (l : ι → ℂ) (f : MvPolynomial (Word d ι) ℂ) :
    Ideal (invariantRing d J ι) :=
  Ideal.comap (invariantRing d J ι).val.toRingHom <| vanishingIdeal
    {x : Labels d J ι → ℂ | ∃ A, eval A f ≠ 0 ∧ ∀ j, Enumerates (jointHom (d+1) A j) l (fun r => x (j,r))}

private theorem invariant_determined {d : ℕ} (C : TensorChart d ι J) {χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ}
    {v w : IncVars d ι J → ℂ} (hv : incident C.l C.t χ C.openPoly v) (hw : incident C.l C.t χ C.openPoly w)
    (h : ∀ j, eigenpoints (tensorBlock d (tensorOf v) j) = eigenpoints (tensorBlock d (tensorOf w) j)) :
    observed (invObs (ι := ι) (J := J) d) v = observed (invObs d) w := by
  choose e he using fun j => perm_of_enumerates (incident_enum C χ _ hv j) (incident_enum C χ _ hw j) (h j)
  funext p
  exact (eval_invObs p v).trans ((invariant_perm p _ _ e (fun ⟨j,r,i⟩ => he j r i)).trans (eval_invObs p w).symm)

private def fieldOfGenerators {S L : Type} [CommRing S] [Algebra ℂ S] [Field L] [Algebra ℂ L]
    (φ : S →ₐ[ℂ] L) :
    FractionRing (S ⧸ RingHom.ker φ.toRingHom) ≃ₐ[ℂ] IntermediateField.adjoin ℂ (Set.range φ) := by
  let P := MvPolynomial S ℂ
  let y (i : S) := φ i
  let I := (evalPrime y).asIdeal
  let ψ : P →ₐ[ℂ] (S ⧸ RingHom.ker φ.toRingHom) := (Ideal.Quotient.mkₐ ℂ _).comp (aeval id)
  have hp (p : P) : φ (aeval id p) = aeval y p := comp_aeval_apply id φ p
  have hker : I = RingHom.ker ψ.toRingHom := by
    ext p
    change aeval y p = 0 ↔ Ideal.Quotient.mk _ (aeval id p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,← hp]
    rfl
  have hs : Function.Surjective ψ := by
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨X b,congrArg (Ideal.Quotient.mk (RingHom.ker φ.toRingHom)) (aeval_X id b)⟩
  let E := (Ideal.quotientEquivAlgOfEq ℂ hker).trans (Ideal.quotientKerAlgEquivOfSurjective hs)
  exact (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing (S ⧸ RingHom.ker φ.toRingHom))
    (L := FractionRing (P ⧸ I)) E.symm).trans (observationFieldEquiv y)

set_option maxHeartbeats 2000000 in
theorem symmetric_coefficient_birational {d : ℕ} (C : TensorChart d ι J) (a b : ι) (hab : a ≠ b)
    (basis : Basis u ℂ (BlockTuple ι (d+1))) :
    ∃ f : MvPolynomial (Word d ι) ℂ, f ≠ 0 ∧ (∀ A, eval A f ≠ 0 → eval A C.openPoly ≠ 0) ∧
      (symmetricIdeal d J C.l f).IsPrime ∧
      Nonempty (FractionRing (invariantRing d J ι ⧸ symmetricIdeal d J C.l f) ≃ₐ[ℂ]
        FractionRing (MvPolynomial u ℂ ⧸ vanishingIdeal (normalizedTuples (d+1) a b basis))) := by
  classical
  let χ := tensorFunctional d a b
  let E := tensorCoordinates d basis
  let K := coeffObs (J := J) d basis
  let B := invObs (ι := ι) (J := J) d
  let Z := chowObs (ι := ι) (J := J) d
  obtain ⟨W,hW,he⟩ := constructible_incidence (J := J) d C.l C.t χ C.openPoly
  have dom := incidence_dominates C χ (tensorFunctional_ne_zero d a b hab) W he
  have kc (v : IncVars d ι J → ℂ) (h : evalPrime v ∈ W) :
      observed K v = (χ (tensorOf v))⁻¹ • E (tensorOf v) := by rw [eval_coeffObs,(inv_eq ((he v).mp h)).1]
  have hk : FiberDetermines W (tensorVar d) K := by
    intro x y hx hy h
    rw [observed_tensor,observed_tensor] at h
    rw [kc x hx,kc y hy,h]
  have cmp (v w : IncVars d ι J → ℂ) (hv : evalPrime v ∈ W) (hw : evalPrime w ∈ W) :
      observed K v = observed K w ↔
        ∀ j, eigenpoints (tensorBlock d (tensorOf v) j) = eigenpoints (tensorBlock d (tensorOf w) j) := by
    have hv' := (he v).mp hv
    have hw' := (he w).mp hw
    rw [kc v hv,kc w hw,coordinates_projective d a b basis _ _ (inv_eq hv').2 (inv_eq hw').2,
      C.fibers _ _ hv'.1 hw'.1]
  have hKB : FiberDetermines W K B := fun x y hx hy e => invariant_determined C
    ((he x).mp hx) ((he y).mp hy) ((cmp x y hx hy).mp e)
  have hZK : FiberDetermines W Z K := fun x y hx hy e => (cmp x y hx hy).mpr
    ((chow_fibers C ((he x).mp hx) ((he y).mp hy)).mp e)
  obtain ⟨q,v,f,hf,hv,_,cover,ideals⟩ := generic_image_ideal (tensorVar d) hW dom
  let L := FractionRing (MvPolynomial (IncVars d ι J) ℂ ⧸ q.asIdeal)
  let φ : invariantRing d J ι →ₐ[ℂ] L :=
    (aeval v).comp ((rename (fun z => Sum.inr (Sum.inl z))).comp (invariantRing d J ι).val)
  let y (i : u) := aeval v (K i)
  have hsub : IntermediateField.adjoin ℂ (Set.range φ) = IntermediateField.adjoin ℂ (Set.range y) := by
    apply le_antisymm (determined_subfield hW K B hKB v hv)
    refine le_trans (determined_subfield hW Z K hZK v hv) (IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨chowInvariant i,congrArg (aeval v) (chow_in_obs i)⟩
  have hco : imageOver W (tensorVar d) f K =
      (fun A => (χ A)⁻¹ • E A) '' {A | eval A f ≠ 0 ∧ χ A ≠ 0} := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,ha⟩,rfl⟩
      rw [observed_tensor] at ha
      exact ⟨tensorOf x,⟨ha,(inv_eq ((he x).mp hx)).2⟩,(kc x hx).symm⟩
    · rintro ⟨A,⟨ha,_⟩,rfl⟩
      obtain ⟨x,hx,hA⟩ := cover A ha
      rw [observed_tensor] at hA
      subst A
      exact ⟨x,⟨hx,by rwa [observed_tensor]⟩,kc x hx⟩
  have hci := ideals K hk
  rw [hco,normalized_image_ideal χ E f hf,← normalizedTuples_eq] at hci
  have hbi := ideals B (fun x z hx hz h => hKB x z hx hz (hk x z hx hz h))
  have hφ : symmetricIdeal d J C.l f = RingHom.ker φ.toRingHom := by
    ext p
    have trans := SetLike.ext_iff.mp hbi (X p)
    change (∀ z ∈ imageOver W (tensorVar d) f B, eval z (X p) = 0) ↔ _ at trans
    have rhs : X p ∈ (evalPrime (fun i => aeval v (B i))).asIdeal ↔ φ p = 0 := by
      change aeval _ (X p) = 0 ↔ _
      rw [aeval_X]; rfl
    change (∀ z ∈ _, eval z p.val = 0) ↔ φ p = 0
    rw [← rhs,← trans]
    constructor
    · rintro h _ ⟨x,⟨hx,ha⟩,rfl⟩
      rw [eval_X]
      exact (eval_invObs p x).trans (h _ ⟨tensorOf x,by rwa [observed_tensor] at ha,
        incident_enum C χ _ ((he x).mp hx)⟩)
    · rintro h z ⟨A,ha,hen⟩
      obtain ⟨x,hx,hA⟩ := cover A ha
      rw [observed_tensor] at hA
      subst A
      choose e hp using fun j => perm_of_enumerates (hen j) (incident_enum C χ _ ((he x).mp hx) j) rfl
      have zero := h _ ⟨x,⟨hx,by rwa [observed_tensor]⟩,rfl⟩
      rw [eval_X] at zero
      exact (invariant_perm p z _ e (fun ⟨j,r,i⟩ => hp j r i)).trans ((eval_invObs p x).symm.trans zero)
  refine ⟨f,hf,fun A ha => ?_,?_,?_⟩
  · obtain ⟨x,hx,hA⟩ := cover A ha
    rw [observed_tensor] at hA
    exact hA ▸ ((he x).mp hx).1
  · rw [hφ]; exact RingHom.ker_isPrime _
  · rw [hci,hφ]
    exact ⟨(fieldOfGenerators φ).trans ((IntermediateField.equivOfEq hsub).trans (observationFieldEquiv y).symm)⟩

end
end Eigencompatibility.ConfigurationFamily
