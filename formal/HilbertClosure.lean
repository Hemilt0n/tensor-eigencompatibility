import ConfigurationClosure
import HilbertPowerChart

namespace Eigencompatibility.ConfigurationFamily
noncomputable section
open scoped Classical BigOperators
open MvPolynomial Dimensions EigenpointRecovery EigenpointScheme FunctionFieldDescent HilbertCoordinates Topology
variable {ι u : Type} [Fintype ι] [Fintype u] {d N : ℕ}

abbrev HilbVars (d N : ℕ) (ι : Type) := IncVars d ι (Fin N) ⊕ (Fin (d+2) × Index ι N)

def baseOf (v : HilbVars d N ι → ℂ) : IncVars d ι (Fin N) → ℂ := v ∘ Sum.inl
def matricesOf (v : HilbVars d N ι → ℂ) (j : Fin (d+2)) (i : Index ι N) := v (.inr (j,i))

private theorem lift_chart {W : Set (PrimeSpectrum (MvPolynomial (IncVars d ι (Fin N)) ℂ))}
    (hW : IsConstructible W) (t : ι → ℂ) :
    ∃ U : Set (PrimeSpectrum (MvPolynomial (HilbVars d N ι) ℂ)), IsConstructible U ∧
      ∀ v, evalPrime v ∈ U ↔ evalPrime (baseOf v) ∈ W ∧
        ∀ j, Represents t (pointsOf (baseOf v) j) (matricesOf v j) := by
  let proj (i : IncVars d ι (Fin N)) : MvPolynomial (HilbVars d N ι) ℂ := X (.inl i)
  let A := PrimeSpectrum.comap (aeval proj).toRingHom ⁻¹' W
  have hA := preimage_constructible proj hW
  let row (j : Fin (d+2)) (r : Fin N) (i : ι) : HilbVars d N ι := .inl (.inr (.inl (j,(r,i))))
  let stamp (j r) := rename (row j r) (form t)
  let eqn (a : Fin (d+2) × ι × Fin N × Fin N) : MvPolynomial (HilbVars d N ι) ℂ :=
    let j := a.1
    let i := a.2.1
    let r := a.2.2.1
    let b := a.2.2.2
    (∑ k : Fin N, stamp j r ^ k.val * X (.inr (j,(i,k,b)))) - X (row j r i) * stamp j r ^ b.val
  let Z := PrimeSpectrum.zeroLocus (Set.range eqn)
  refine ⟨A ∩ Z,hA.inter (((PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_range eqn)).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl),fun v => ?_⟩
  have ep : PrimeSpectrum.comap (aeval proj).toRingHom (evalPrime v) = evalPrime (baseOf v) := by
    rw [evalPrime_subst]
    apply congrArg evalPrime
    funext i
    simp [proj,baseOf]
  change (_ ∈ W ∧ Set.range eqn ⊆ (evalPrime v).asIdeal) ↔ _
  rw [ep,Set.range_subset_iff]
  apply and_congr_right
  intro _
  have ev (j r) : eval v (stamp j r) = node t (pointsOf (baseOf v) j) r := eval_rename _ _ _
  have test (j i r b) : eqn (j,i,r,b) ∈ (evalPrime v).asIdeal ↔
      (∑ k : Fin N, node t (pointsOf (baseOf v) j) r ^ k.val * matricesOf v j (i,k,b)) =
      pointsOf (baseOf v) j (r,i) * node t (pointsOf (baseOf v) j) r ^ b.val := by
    change eval v (eqn (j,i,r,b)) = 0 ↔ _
    simp only [eqn,map_sub,map_sum,map_pow,map_mul,eval_X,ev,sub_eq_zero,matricesOf,pointsOf,baseOf,
      Function.comp_def,row]
  constructor
  · intro h j
    exact (represents_iff _ _ _).mpr (fun i r b => (test j i r b).mp (h _))
  · rintro h ⟨j,i,r,b⟩
    exact (test j i r b).mpr ((represents_iff _ _ _).mp (h j) i r b)

private def representedImage (d N : ℕ) (l t : ι → ℂ) (f : MvPolynomial (Word d ι) ℂ) :
    Set (Fin (d+2) × Index ι N → ℂ) :=
  {z | ∃ A, eval A f ≠ 0 ∧ ∃ x : Fin (d+2) → Fin N × ι → ℂ, ∀ j,
    Enumerates (jointHom (d+1) A j) l (x j) ∧ Represents t (x j) (fun i => z (j,i))}

/-- Hilbert-chart image of the actual tensor ideals, using their coordinate
multiplication operators in the basis of powers of t. -/
def hilbertImage (d N : ℕ) (l t : ι → ℂ) (f : MvPolynomial (Word d ι) ℂ) :
    Set (Fin (d+2) × Index ι N → ℂ) :=
  {z | ∃ A, eval A f ≠ 0 ∧ ∀ j, IsHilbertPoint (chartIdeal l (jointHom (d+1) A j)) t (fun i => z (j,i))}

private theorem representedImage_eq (C : TensorChart d ι (Fin N)) (f : MvPolynomial (Word d ι) ℂ)
    (hf : ∀ A, eval A f ≠ 0 → eval A C.openPoly ≠ 0) :
    representedImage d N C.l C.t f = hilbertImage d N C.l C.t f := by
  ext z
  constructor
  · rintro ⟨A,hA,x,hx⟩
    refine ⟨A,hA,fun j => ?_⟩
    obtain ⟨y,hy,hi⟩ := C.lifts A (hf A hA) j
    obtain ⟨e,he⟩ := perm_of_enumerates hy (hx j).1 rfl
    exact (represents_iff_hilbertPoint hy (C.schemes A (hf A hA) j).2.2 hi _).mp
      (represents_of_perm _ e he (hx j).2)
  · rintro ⟨A,hA,h⟩
    choose x hx hi using C.lifts A (hf A hA)
    exact ⟨A,hA,x,fun j => ⟨hx j,
      (represents_iff_hilbertPoint (hx j) (C.schemes A (hf A hA) j).2.2 (hi j) _).mpr (h j)⟩⟩

private theorem hilbert_fibers (C : TensorChart d ι (Fin N)) {χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ}
    {x y : IncVars d ι (Fin N) → ℂ} (hx : incident C.l C.t χ C.openPoly x)
    (hy : incident C.l C.t χ C.openPoly y) {M L : Fin (d+2) × Index ι N → ℂ}
    (hm : ∀ j, Represents C.t (pointsOf x j) (fun i => M (j,i)))
    (hl : ∀ j, Represents C.t (pointsOf y j) (fun i => L (j,i))) :
    M = L ↔ ∀ j, eigenpoints (tensorBlock d (tensorOf x) j) = eigenpoints (tensorBlock d (tensorOf y) j) := by
  constructor
  · rintro rfl j
    have ex := incident_enum C χ x hx j
    have ey := incident_enum C χ y hy j
    have eq := ideal_eq_of_represents (hm j) (hl j) (hx.2.2 j).2 (hy.2.2 j).2
    rw [← ideal_of_enumerates ex (C.schemes _ hx.1 j).2.2,
      ← ideal_of_enumerates ey (C.schemes _ hy.1 j).2.2] at eq
    exact eigenpoints_of_range_eq ex ey (by rw [← zeroLocus_of_enumerates ex,eq,zeroLocus_of_enumerates ey])
  · intro he
    funext ⟨j,i⟩
    obtain ⟨e,h⟩ := perm_of_enumerates (incident_enum C χ x hx j) (incident_enum C χ y hy j) (he j)
    exact congrFun ((exists_unique C.t (pointsOf x j) (hx.2.2 j).2).unique
      (hm j) (represents_of_perm _ e h (hl j))) i

theorem hilbert_birational (C : TensorChart d ι (Fin N))
    (a b : ι) (hab : a ≠ b) (basis : Basis u ℂ (BlockTuple ι (d+1))) :
    ∃ f : MvPolynomial (Word d ι) ℂ, f ≠ 0 ∧
      (∀ A, eval A f ≠ 0 → eval A C.openPoly ≠ 0) ∧
      (vanishingIdeal (hilbertImage d N C.l C.t f)).IsPrime ∧
      Nonempty (FractionRing (MvPolynomial (Fin (d+2) × Index ι N) ℂ ⧸
        vanishingIdeal (hilbertImage d N C.l C.t f)) ≃ₐ[ℂ]
        FractionRing (MvPolynomial u ℂ ⧸ vanishingIdeal (normalizedTuples (d+1) a b basis))) := by
  classical
  let χ := tensorFunctional d a b
  let E := tensorCoordinates d basis
  obtain ⟨W,hW,he⟩ := constructible_incidence (J := Fin N) d C.l C.t χ C.openPoly
  obtain ⟨U,hU,hue⟩ := lift_chart hW C.t
  let P (w : Word d ι) : MvPolynomial (HilbVars d N ι) ℂ := X (.inl (.inl w))
  let K (i : u) : MvPolynomial (HilbVars d N ι) ℂ := rename Sum.inl (coeffObs d basis i)
  let H (i : Fin (d+2) × Index ι N) : MvPolynomial (HilbVars d N ι) ℂ := X (.inr i)
  have ep (v : HilbVars d N ι → ℂ) : observed P v = tensorOf (baseOf v) := funext fun _ => eval_X _
  have eh (v : HilbVars d N ι → ℂ) : observed H v = v ∘ Sum.inr := funext fun _ => eval_X _
  have sound (v : HilbVars d N ι → ℂ) (hv : evalPrime v ∈ U) :=
    (he _).mp ((hue v).mp hv).1
  have ec (v : HilbVars d N ι → ℂ) (hv : evalPrime v ∈ U) :
      observed K v = (χ (observed P v))⁻¹ • E (observed P v) := by
    rw [ep,← (inv_eq (sound v hv)).1,← eval_coeffObs d basis]
    exact funext fun i => eval_rename _ _ _
  obtain ⟨g,hg,hdom⟩ := incidence_dominates C χ (tensorFunctional_ne_zero d a b hab) W he
  have dom (A : Word d ι → ℂ) (ha : eval A g ≠ 0) : ∃ v, evalPrime v ∈ U ∧ observed P v = A := by
    obtain ⟨x,hx,hA⟩ := hdom A ha
    choose M hm using fun j => (exists_unique C.t (pointsOf x j) (((he x).mp hx).2.2 j).2).exists
    let v : HilbVars d N ι → ℂ := Sum.elim x (Function.uncurry M)
    exact ⟨v,(hue v).mpr ⟨hx,hm⟩,(ep v).trans ((observed_tensor d x).symm.trans hA)⟩
  have hk : FiberDetermines U P K := fun x y hx hy e => by rw [ec x hx,ec y hy,e]
  have cmp (x y : HilbVars d N ι → ℂ) (hx : evalPrime x ∈ U) (hy : evalPrime y ∈ U) :
      observed K x = observed K y ↔ observed H x = observed H y := by
    have hs := sound x hx
    have ht := sound y hy
    rw [ec x hx,ec y hy,ep,ep,coordinates_projective d a b basis _ _ (inv_eq hs).2 (inv_eq ht).2,eh,eh,
      hilbert_fibers C hs ht ((hue x).mp hx).2 ((hue y).mp hy).2,C.fibers _ _ hs.1 ht.1]
  obtain ⟨f,hf,cover,_,hprime,⟨iso⟩⟩ := generic_image_birational hU P K H ⟨g,hg,dom⟩ hk
    (fun x y hx hy => (cmp x y hx hy).mp) (fun x y hx hy => (cmp x y hx hy).mpr)
  have hco : imageOver U P f K = (fun A => (χ A)⁻¹ • E A) '' {A | eval A f ≠ 0 ∧ χ A ≠ 0} := by
    ext z
    constructor
    · rintro ⟨v,⟨hv,hf'⟩,rfl⟩
      exact ⟨observed P v,⟨hf',ep v ▸ (inv_eq (sound v hv)).2⟩,(ec v hv).symm⟩
    · rintro ⟨A,⟨ha,_⟩,rfl⟩
      obtain ⟨v,hv,rfl⟩ := cover A ha
      exact ⟨v,⟨hv,ha⟩,ec v hv⟩
  have hci : vanishingIdeal (imageOver U P f K) = vanishingIdeal (normalizedTuples (d+1) a b basis) := by
    rw [hco,normalized_image_ideal χ E f hf,normalizedTuples_eq]
  have good (A : Word d ι → ℂ) (h : eval A f ≠ 0) : eval A C.openPoly ≠ 0 := by
    obtain ⟨v,hv,hA⟩ := cover A h
    rw [← hA,ep]
    exact (sound v hv).1
  have hhi : imageOver U P f H = hilbertImage d N C.l C.t f := by
    rw [← representedImage_eq C f good]
    ext z
    constructor
    · rintro ⟨v,⟨hv,ha⟩,rfl⟩
      rw [ep] at ha
      refine ⟨_,ha,pointsOf (baseOf v),fun j => ⟨incident_enum C χ _ (sound v hv) j,?_⟩⟩
      rw [eh]
      exact ((hue v).mp hv).2 j
    · rintro ⟨A,ha,x,hx⟩
      obtain ⟨v,hv,hparam⟩ := cover A ha
      rw [ep] at hparam
      subst A
      refine ⟨v,⟨hv,by rwa [ep]⟩,?_⟩
      rw [eh]
      funext ⟨j,i⟩
      have hs := sound v hv
      obtain ⟨e,hp⟩ := perm_of_enumerates (incident_enum C χ _ hs j) (hx j).1 rfl
      exact congrFun ((exists_unique C.t _ (hs.2.2 j).2).unique (((hue v).mp hv).2 j)
        (represents_of_perm _ e hp (hx j).2)) i
  rw [hhi] at hprime iso
  rw [hci] at iso
  exact ⟨f,hf,good,hprime,⟨iso.symm⟩⟩

set_option maxHeartbeats 2000000 in
/-- The closure in the multiplication-matrix chart of the Hilbert scheme
of points has the same rational function field as the coefficient model. -/
theorem hilbert_rationality_dimension [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    let N := ((d+1)^Fintype.card ι-1)/d
    let D := rankFormula (Fintype.card ι) (d+1)-parity (d+2)-1
    ∃ (l t : ι → ℂ) (f : MvPolynomial (Word d ι) ℂ), f ≠ 0 ∧
      (∀ A, eval A f ≠ 0 → ∀ j, IsReduced (ChartRing l (jointHom (d+1) A j)) ∧
        ∃ x : Fin N × ι → ℂ, Enumerates (jointHom (d+1) A j) l x ∧ Function.Injective (node t x)) ∧
      (vanishingIdeal (hilbertImage d N l t f)).IsPrime ∧
      let K := FractionRing (MvPolynomial (Fin (d+2) × Index ι N) ℂ ⧸
        vanishingIdeal (hilbertImage d N l t f))
      Nonempty (K ≃ₐ[ℂ] FractionRing (MvPolynomial (Fin D) ℂ)) ∧ Algebra.trdeg ℂ K = ↑D := by
  classical
  intro N D
  obtain ⟨C⟩ := tensorChart_exists (ι := ι) d hd
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  letI : Module.Free ℂ (BlockTuple ι (d+1)) := Module.Free.of_divisionRing _ _
  let basis := Module.finBasis ℂ (BlockTuple ι (d+1))
  obtain ⟨f,hf,hgood,hprime,⟨iso⟩⟩ := hilbert_birational C a b hab basis
  let E := iso.trans (normalizedFractionEquiv d a b hab basis)
  exact ⟨C.l,C.t,f,hf,fun A h j => ⟨(C.schemes A (hgood A h) j).2.2,C.lifts A (hgood A h) j⟩,
    hprime,⟨E⟩,E.trdeg_eq.trans (rational_function_trdeg D)⟩

end
end Eigencompatibility.ConfigurationFamily
