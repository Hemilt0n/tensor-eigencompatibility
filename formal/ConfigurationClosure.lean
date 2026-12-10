import NormalizedImage
import ChowCoordinates

namespace Eigencompatibility.ConfigurationFamily
noncomputable section
open scoped Classical
open MvPolynomial Dimensions EigenpointRecovery ProjectiveFiber EigenpointScheme FunctionFieldDescent Topology
variable {ι J u : Type} [Fintype ι] [Fintype J] [Fintype u]

structure TensorChart (d : ℕ) (ι J : Type) [Fintype ι] [Fintype J] where
  l : ι → ℂ
  t : ι → ℂ
  openPoly : MvPolynomial (Word d ι) ℂ
  nonzero : openPoly ≠ 0
  lifts : ∀ A, eval A openPoly ≠ 0 → ∀ j, ∃ x : J × ι → ℂ, Enumerates (jointHom (d+1) A j) l x ∧
    Function.Injective (fun r => eval (fun i => x (r,i)) (form t))
  schemes : ∀ A, eval A openPoly ≠ 0 → ∀ j, Finite (Points (jointHom (d+1) A j)) ∧
    Fintype.card J = Nat.card (Points (jointHom (d+1) A j)) ∧ IsReduced (ChartRing l (jointHom (d+1) A j))
  fibers : ∀ A B, eval A openPoly ≠ 0 → eval B openPoly ≠ 0 →
    ((∀ j, eigenpoints (tensorBlock d A j) = eigenpoints (tensorBlock d B j)) ↔
    ∃ c : ℂˣ, jointWedge (d+1) B = (c : ℂ) • jointWedge (d+1) A)

theorem tensorChart_exists [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    Nonempty (TensorChart d ι (Fin (((d+1)^Fintype.card ι-1)/d))) := by
  classical
  letI : Module.Free ℂ (Block ι (d+1)) := Module.Free.of_divisionRing _ _
  let b := Module.finBasis ℂ (Block ι (d+1))
  let P := ↥(eigenpoints (diagonalBlock (ι := ι) d))
  letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
  have card : Fintype.card P = ((d+1)^Fintype.card ι-1)/d :=
    Nat.card_eq_fintype_card.symm.trans (diagonal_eigenpoints_card d hd)
  let e := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨l,t,ell,a,T,f,hf,hchart⟩ := generic_tensor_moment_chart d hd b
  obtain ⟨g,hg,hsch⟩ := generic_tensor_eigenschemes (ι := ι) d hd
  obtain ⟨h,hh,hfib⟩ := generic_configuration_fibers (ι := ι) d hd
  refine ⟨⟨l,t,f*g*h,mul_ne_zero (mul_ne_zero hf hg) hh,?_,?_,?_⟩⟩
  · intro A hA j
    simp only [map_mul,mul_ne_zero_iff] at hA
    obtain ⟨x,⟨en,hn⟩,hi,_⟩ := hchart A hA.1.1 j
    exact ⟨fun u => x (e u.1,u.2),⟨e.trans en,fun r => hn (e r)⟩,hi.comp e.injective⟩
  · intro A hA j
    simp only [map_mul,mul_ne_zero_iff] at hA
    obtain ⟨hfin,hc,hr⟩ := hsch A hA.1.2 j
    exact ⟨hfin,(Fintype.card_fin _).trans hc.symm,hr l⟩
  · intro A B ha hb
    simp only [map_mul,mul_ne_zero_iff] at ha hb
    exact hfib A B ha.2 hb.2

def chowOf (x : J × ι → ℂ) (h : ChowCoordinates.Index J ι) :=
  eval x (ChowCoordinates.coefficient h)

/-- The actual complex image in the affine Chow chart. Each mode contributes
the coefficients of the product of the linear factors of *all* its points. -/
def chowImage (d : ℕ) (J : Type) [Fintype J] (l : ι → ℂ) (f : MvPolynomial (Word d ι) ℂ) :
    Set (Fin (d+2) × ChowCoordinates.Index J ι → ℂ) :=
  {z | ∃ A, eval A f ≠ 0 ∧ ∃ x : Fin (d+2) → J × ι → ℂ,
    (∀ j, Enumerates (jointHom (d+1) A j) l (x j)) ∧ ∀ j i, z (j,i) = chowOf (x j) i}

def chowObs (d : ℕ) (i : Fin (d+2) × ChowCoordinates.Index J ι) : MvPolynomial (IncVars d ι J) ℂ :=
  rename (fun u => Sum.inr (Sum.inl (i.1,u))) (ChowCoordinates.coefficient i.2)

private theorem eval_chowObs (d : ℕ) (v : IncVars d ι J → ℂ) (j i) :
    eval v (chowObs d (j,i)) = chowOf (pointsOf v j) i := eval_rename _ _ _

def coeffObs (d : ℕ) (basis : Basis u ℂ (BlockTuple ι (d+1))) (i : u) :
    MvPolynomial (IncVars d ι J) ℂ :=
  invVar d * rename Sum.inl (linearPolynomial ((LinearMap.proj i).comp (tensorCoordinates d basis)))

omit [Fintype J] in
theorem eval_coeffObs (d : ℕ) (basis : Basis u ℂ (BlockTuple ι (d+1))) (v : IncVars d ι J → ℂ) :
    observed (coeffObs d basis) v = v (.inr (.inr ())) • tensorCoordinates d basis (tensorOf v) := by
  funext i
  simp only [observed,coeffObs,invVar,map_mul,eval_X,eval_rename,linearPolynomial,eval_linearForm]
  rfl

theorem incident_enum {d : ℕ} (chart : TensorChart d ι J) (χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ)
    (v : IncVars d ι J → ℂ) (hv : incident chart.l chart.t χ chart.openPoly v) (j : Fin (d+2)) :
    Enumerates (jointHom (d+1) (tensorOf v) j) chart.l (pointsOf v j) := by
  obtain ⟨hfin,hc,_⟩ := chart.schemes _ hv.1 j
  exact enumerates_of_card hc (hv.2.2 j).1 (hv.2.2 j).2

omit [Fintype J] in
theorem inv_eq {d : ℕ} {l t : ι → ℂ} {χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ}
    {f : MvPolynomial (Word d ι) ℂ} {v : IncVars d ι J → ℂ} (hv : incident l t χ f v) :
    v (.inr (.inr ())) = (χ (tensorOf v))⁻¹ ∧ χ (tensorOf v) ≠ 0 :=
  ⟨eq_inv_of_mul_eq_one_left hv.2.1,right_ne_zero_of_mul_eq_one hv.2.1⟩

theorem chow_fibers {d : ℕ} (C : TensorChart d ι J) {χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ}
    {v w : IncVars d ι J → ℂ} (hv : incident C.l C.t χ C.openPoly v) (hw : incident C.l C.t χ C.openPoly w) :
    observed (chowObs d) v = observed (chowObs d) w ↔
      ∀ j, eigenpoints (tensorBlock d (tensorOf v) j) = eigenpoints (tensorBlock d (tensorOf w) j) := by
  constructor
  · intro h j
    apply eigenpoints_of_range_eq (incident_enum C χ v hv j) (incident_enum C χ w hw j)
    apply ChowCoordinates.range_eq_of_chow
    apply (ChowCoordinates.eq_iff_coefficients _ _).mpr
    intro i
    exact (eval_chowObs d v j i).symm.trans ((congrFun h (j,i)).trans (eval_chowObs d w j i))
  · intro h
    funext ⟨j,i⟩
    obtain ⟨e,he⟩ := perm_of_enumerates (incident_enum C χ v hv j) (incident_enum C χ w hw j) (h j)
    exact (eval_chowObs d v j i).trans (((ChowCoordinates.eq_iff_coefficients _ _).mp
      (ChowCoordinates.chow_of_perm e he) i).trans (eval_chowObs d w j i).symm)

theorem incidence_dominates {d : ℕ} (C : TensorChart d ι J)
    (χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ) (hn : linearPolynomial χ ≠ 0)
    (W : Set (PrimeSpectrum (MvPolynomial (IncVars d ι J) ℂ)))
    (hW : ∀ v, evalPrime v ∈ W ↔ incident C.l C.t χ C.openPoly v) :
    ∃ g : MvPolynomial (Word d ι) ℂ, g ≠ 0 ∧ ∀ A, eval A g ≠ 0 →
      ∃ v, evalPrime v ∈ W ∧ observed (tensorVar d) v = A := by
  refine ⟨C.openPoly * linearPolynomial χ,mul_ne_zero C.nonzero hn,fun A hA => ?_⟩
  simp only [map_mul,mul_ne_zero_iff,linearPolynomial,eval_linearForm] at hA
  choose x hen hi using C.lifts A hA.1
  let v : IncVars d ι J → ℂ := Sum.elim A (Sum.elim (Function.uncurry x) (fun _ => (χ A)⁻¹))
  refine ⟨v,(hW v).mpr ⟨hA.1,inv_mul_cancel₀ hA.2,fun j => ⟨fun r => ?_,hi j⟩⟩,?_⟩
  · obtain ⟨e,he⟩ := hen j
    obtain ⟨hn,hm⟩ := (he r).2
    exact ⟨(he r).1,(mk_mem_eigenpoints (tensorBlock d A j) _ hn).mp (hm ▸ (e r).property)⟩
  · funext w
    exact eval_X _

omit [Fintype J] [Fintype ι] in
theorem observed_tensor (d : ℕ) (v : IncVars d ι J → ℂ) :
    observed (tensorVar d) v = tensorOf v := funext fun _ => eval_X _

/-- On a nonempty tensor open, the function field of the closure of the actual
Chow-coordinate image is the fraction field of the normalized coefficient image. -/
theorem chow_coefficient_birational {d : ℕ} (C : TensorChart d ι J)
    (a b : ι) (hab : a ≠ b) (basis : Basis u ℂ (BlockTuple ι (d+1))) :
    ∃ f : MvPolynomial (Word d ι) ℂ, f ≠ 0 ∧
      (∀ A, eval A f ≠ 0 → eval A C.openPoly ≠ 0) ∧
      (vanishingIdeal (chowImage d J C.l f)).IsPrime ∧
      Nonempty (FractionRing (MvPolynomial (Fin (d+2) × ChowCoordinates.Index J ι) ℂ ⧸
        vanishingIdeal (chowImage d J C.l f)) ≃ₐ[ℂ]
        FractionRing (MvPolynomial u ℂ ⧸ vanishingIdeal (normalizedTuples (d+1) a b basis))) := by
  classical
  let χ := tensorFunctional d a b
  let E := tensorCoordinates d basis
  let K := coeffObs (J := J) d basis
  let Z := chowObs (ι := ι) (J := J) d
  obtain ⟨W,hW,he⟩ := constructible_incidence (J := J) d C.l C.t χ C.openPoly
  have dom := incidence_dominates C χ (tensorFunctional_ne_zero d a b hab) W he
  have kc (v : IncVars d ι J → ℂ) (h : evalPrime v ∈ W) :
      observed K v = (χ (tensorOf v))⁻¹ • E (tensorOf v) := by
    rw [eval_coeffObs,(inv_eq ((he v).mp h)).1]
  have hk : FiberDetermines W (tensorVar d) K := by
    intro x y hx hy h
    rw [observed_tensor,observed_tensor] at h
    rw [kc x hx,kc y hy,h]
  have cmp (v w : IncVars d ι J → ℂ) (hv : evalPrime v ∈ W) (hw : evalPrime w ∈ W) :
      observed K v = observed K w ↔ observed Z v = observed Z w := by
    have h₁ := (he v).mp hv
    have h₂ := (he w).mp hw
    rw [kc v hv,kc w hw,coordinates_projective d a b basis _ _ (inv_eq h₁).2 (inv_eq h₂).2,
      chow_fibers C h₁ h₂,C.fibers _ _ h₁.1 h₂.1]
  obtain ⟨f,hf,hcover,_,hprime,⟨iso⟩⟩ := generic_image_birational hW (tensorVar d) K Z dom hk
    (fun x y hx hy => (cmp x y hx hy).mp) (fun x y hx hy => (cmp x y hx hy).mpr)
  have cover (A : Word d ι → ℂ) (h : eval A f ≠ 0) :
      ∃ v, evalPrime v ∈ W ∧ tensorOf v = A := by
    simpa only [observed_tensor] using hcover A h
  have hco : imageOver W (tensorVar d) f K =
      (fun A => (χ A)⁻¹ • E A) '' {A | eval A f ≠ 0 ∧ χ A ≠ 0} := by
    ext y
    constructor
    · rintro ⟨v,⟨hv,hf'⟩,rfl⟩
      rw [observed_tensor] at hf'
      exact ⟨tensorOf v,⟨hf',(inv_eq ((he v).mp hv)).2⟩,(kc v hv).symm⟩
    · rintro ⟨A,⟨hf',_⟩,rfl⟩
      obtain ⟨v,hv,rfl⟩ := cover A hf'
      exact ⟨v,⟨hv,by rwa [observed_tensor]⟩,kc v hv⟩
  have hch : imageOver W (tensorVar d) f Z = chowImage d J C.l f := by
    ext z
    constructor
    · rintro ⟨v,⟨hv,hf'⟩,rfl⟩
      rw [observed_tensor] at hf'
      exact ⟨tensorOf v,hf',pointsOf v,incident_enum C χ v ((he v).mp hv),eval_chowObs d v⟩
    · rintro ⟨A,hf',x,hx,hz⟩
      obtain ⟨v,hv,rfl⟩ := cover A hf'
      refine ⟨v,⟨hv,by rwa [observed_tensor]⟩,funext fun ⟨j,i⟩ => ?_⟩
      obtain ⟨e,hp⟩ := perm_of_enumerates (incident_enum C χ v ((he v).mp hv) j) (hx j) rfl
      exact (eval_chowObs d v j i).trans (((ChowCoordinates.eq_iff_coefficients _ _).mp
        (ChowCoordinates.chow_of_perm e hp) i).trans (hz j i).symm)
  have hci : vanishingIdeal (imageOver W (tensorVar d) f K) =
      vanishingIdeal (normalizedTuples (d+1) a b basis) := by
    rw [hco,normalized_image_ideal χ E f hf,normalizedTuples_eq]
  rw [hch] at hprime iso
  rw [hci] at iso
  refine ⟨f,hf,fun A hA => ?_,hprime,⟨iso.symm⟩⟩
  obtain ⟨v,hv,rfl⟩ := cover A hA
  exact ((he v).mp hv).1

/-- Transcendence degree of the purely transcendental comparison field. -/
theorem rational_function_trdeg (D : ℕ) :
    Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin D) ℂ)) = ↑D := by
  let R := MvPolynomial (Fin D) ℂ
  let L := FractionRing R
  letI : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (nonZeroDivisors R)
  have he := trdeg_add_eq ℂ R (A := L)
  rw [show Algebra.trdeg R L = 0 from trdeg_eq_zero,add_zero] at he
  exact he.symm.trans (by simp [R,MvPolynomial.trdeg_of_isDomain])

def normalizedFractionEquiv [Nontrivial ι] (d : ℕ) (a b : ι) (hab : a ≠ b)
    (B : Basis u ℂ (BlockTuple ι (d+1))) :
    FractionRing (MvPolynomial u ℂ ⧸ vanishingIdeal (normalizedTuples (d+1) a b B)) ≃ₐ[ℂ]
      FractionRing (MvPolynomial (Fin (rankFormula (Fintype.card ι) (d+1)-parity (d+2)-1)) ℂ) :=
  IsFractionRing.algEquivOfAlgEquiv (normalizedCoordinateRingEquiv (d+1) (by omega) a b hab B)

set_option maxHeartbeats 2000000 in
/-- Rationality and dimension of the generic-image closure in Chow coordinates.
The dimension of an irreducible variety is expressed as the transcendence
degree of its function field over ℂ. -/
theorem chow_rationality_dimension [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    let J := Fin (((d+1)^Fintype.card ι-1)/d)
    let D := rankFormula (Fintype.card ι) (d+1) - parity (d+2) - 1
    ∃ (l : ι → ℂ) (f : MvPolynomial (Word d ι) ℂ), f ≠ 0 ∧
      (∀ A, eval A f ≠ 0 → ∀ j, ∃ x : J × ι → ℂ, Enumerates (jointHom (d+1) A j) l x) ∧
      (vanishingIdeal (chowImage d J l f)).IsPrime ∧
      let K := FractionRing (MvPolynomial (Fin (d+2) × ChowCoordinates.Index J ι) ℂ ⧸
        vanishingIdeal (chowImage d J l f))
      Nonempty (K ≃ₐ[ℂ] FractionRing (MvPolynomial (Fin D) ℂ)) ∧ Algebra.trdeg ℂ K = ↑D := by
  classical
  intro J D
  obtain ⟨C⟩ := tensorChart_exists (ι := ι) d hd
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  letI : Module.Free ℂ (BlockTuple ι (d+1)) := Module.Free.of_divisionRing _ _
  let basis := Module.finBasis ℂ (BlockTuple ι (d+1))
  obtain ⟨f,hf,hgood,hprime,⟨iso⟩⟩ := chow_coefficient_birational C a b hab basis
  let E := iso.trans (normalizedFractionEquiv d a b hab basis)
  exact ⟨C.l,f,hf,fun A h j => (C.lifts A (hgood A h) j).imp fun x hx => hx.1,
    hprime,⟨E⟩,E.trdeg_eq.trans (rational_function_trdeg D)⟩

end
end Eigencompatibility.ConfigurationFamily
