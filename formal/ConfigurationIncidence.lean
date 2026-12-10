import ConfigurationFamily
import GenericImage

namespace Eigencompatibility.ConfigurationFamily
noncomputable section
open scoped Classical BigOperators LinearAlgebra.Projectivization
open MvPolynomial Dimensions EigenpointRecovery EigenpointScheme ProjectiveFiber FunctionFieldDescent Topology

variable {ι J : Type} [Fintype ι] [Fintype J]

abbrev Word (d : ℕ) (ι : Type) := Fin (d+2) → ι
abbrev IncVars (d : ℕ) (ι J : Type) := Word d ι ⊕ ((Fin (d+2) × (J × ι)) ⊕ Unit)

def tensorVar (d : ℕ) (w : Word d ι) : MvPolynomial (IncVars d ι J) ℂ := X (.inl w)
def pointVar (d : ℕ) (j : Fin (d+2)) (u : J × ι) : MvPolynomial (IncVars d ι J) ℂ :=
  X (.inr (.inl (j,u)))
def invVar (d : ℕ) : MvPolynomial (IncVars d ι J) ℂ := X (.inr (.inr ()))

def tensorOf {d : ℕ} (v : IncVars d ι J → ℂ) := v ∘ Sum.inl
def pointsOf {d : ℕ} (v : IncVars d ι J → ℂ) (j : Fin (d+2)) (u : J × ι) := v (.inr (.inl (j,u)))

def linearPolynomial {s : Type} [Fintype s] (L : (s → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial s ℂ :=
  form (linearForm L)

theorem linear_expansion {s V : Type} [Fintype s] [AddCommGroup V] [Module ℂ V]
    (L : (s → ℂ) →ₗ[ℂ] V) (A : s → ℂ) :
    ∑ w, A w • L (Pi.single w 1) = L A := by
  classical
  conv_rhs => rw [← Finset.univ_sum_single A,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]

private def wedgePoly (d : ℕ) (j : Fin (d+2)) (r : J) (i k : ι) :
    MvPolynomial (IncVars d ι J) ℂ :=
  letI : DecidableEq (Word d ι) := Classical.decEq _
  ∑ w, tensorVar d w * rename (fun n => Sum.inr (Sum.inl (j,(r,n))))
    ((jointWedge (d+1)) (Pi.single w 1) j i k)

omit [Fintype J] in
private theorem eval_wedgePoly (d : ℕ) (j : Fin (d+2)) (r : J) (i k : ι) (v : IncVars d ι J → ℂ) :
    eval v (wedgePoly d j r i k) =
      eval (fun n => pointsOf v j (r,n)) (jointWedge (d+1) (tensorOf v) j i k) := by
  let L := (jointWedge (K := ℂ) (ι := ι) (d+1))
  change _ = eval _ (L (tensorOf v) j i k)
  rw [← linear_expansion L (tensorOf v)]
  simp only [wedgePoly,map_sum,map_mul,tensorVar,eval_X,Finset.sum_apply,Pi.smul_apply,
    smul_eq_C_mul,eval_C,eval_rename,L,tensorOf,pointsOf,Function.comp_def]

def incident {d : ℕ} (l t : ι → ℂ) (χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ)
    (f : MvPolynomial (Word d ι) ℂ) (v : IncVars d ι J → ℂ) :=
  eval (tensorOf v) f ≠ 0 ∧ v (.inr (.inr ())) * χ (tensorOf v) = 1 ∧
    ∀ j, (∀ r, eval (fun i => pointsOf v j (r,i)) (form l) = 1 ∧
      vanishesAt (tensorBlock d (tensorOf v) j) (fun i => pointsOf v j (r,i))) ∧
      Function.Injective (fun r => eval (fun i => pointsOf v j (r,i)) (form t))

/-- A constructible incidence for actual, unshifted tensors and complete lists of
distinct normalized zeros, with an inverse for the common normalization scalar. -/
theorem constructible_incidence (d : ℕ) (l t : ι → ℂ) (χ : (Word d ι → ℂ) →ₗ[ℂ] ℂ)
    (f : MvPolynomial (Word d ι) ℂ) :
    ∃ W : Set (PrimeSpectrum (MvPolynomial (IncVars d ι J) ℂ)), IsConstructible W ∧
      ∀ v, evalPrime v ∈ W ↔ incident l t χ f v := by
  classical
  let atRow (j : Fin (d+2)) (r : J) (p : MvPolynomial ι ℂ) : MvPolynomial (IncVars d ι J) ℂ :=
    rename (fun i => .inr (.inl (j,(r,i)))) p
  have evRow (v : IncVars d ι J → ℂ) (j r p) :
      eval v (atRow j r p) = eval (fun i => pointsOf v j (r,i)) p := eval_rename _ v p
  let eqn : Unit ⊕ ((Fin (d+2) × J) ⊕ (Fin (d+2) × J × ι × ι)) →
      MvPolynomial (IncVars d ι J) ℂ := Sum.elim
    (fun _ => invVar d * rename Sum.inl (linearPolynomial χ) - 1)
    (Sum.elim (fun u => atRow u.1 u.2 (form l) - 1)
      (fun u => wedgePoly d u.1 u.2.1 u.2.2.1 u.2.2.2))
  let Pair := {u : J × J // u.1 ≠ u.2}
  let p : MvPolynomial (IncVars d ι J) ℂ := rename Sum.inl f *
    ∏ j : Fin (d+2), ∏ u : Pair, (atRow j u.val.1 (form t) - atRow j u.val.2 (form t))
  let W := PrimeSpectrum.zeroLocus (Set.range eqn) ∩ (PrimeSpectrum.basicOpen p : Set _)
  refine ⟨W,((PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_range eqn)).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl.inter
    ((PrimeSpectrum.isCompact_basicOpen p).isConstructible PrimeSpectrum.isOpen_basicOpen),fun v => ?_⟩
  have he : evalPrime v ∈ W ↔ (∀ i, eval v (eqn i) = 0) ∧ eval v p ≠ 0 := by
    change (Set.range eqn ⊆ (evalPrime v).asIdeal ∧ _) ↔ _
    rw [Set.range_subset_iff]
    rfl
  rw [he]
  have ec : eval v (eqn (.inl ())) = v (.inr (.inr ())) * χ (tensorOf v) - 1 := by
    simp only [eqn,Sum.elim_inl,invVar,map_sub,map_one,map_mul,eval_X,eval_rename,
      linearPolynomial,eval_linearForm,tensorOf]
  have en (j : Fin (d+2)) (r : J) : eval v (eqn (.inr (.inl (j,r)))) =
      eval (fun i => pointsOf v j (r,i)) (form l) - 1 := by
    simp only [eqn,Sum.elim_inr,Sum.elim_inl,map_sub,map_one,evRow]
  have ez (j : Fin (d+2)) (r : J) (i k : ι) : eval v (eqn (.inr (.inr (j,r,i,k)))) =
      eval (fun n => pointsOf v j (r,n)) ((tensorBlock d (tensorOf v) j).val i k) :=
    eval_wedgePoly d j r i k v
  have ep : eval v p ≠ 0 ↔ eval (tensorOf v) f ≠ 0 ∧
      ∀ j, Function.Injective (fun r => eval (fun i => pointsOf v j (r,i)) (form t)) := by
    simp only [p,map_mul,mul_ne_zero_iff,eval_rename,map_prod]
    apply and_congr_right
    intro _
    simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left,map_sub,evRow,sub_ne_zero]
    constructor
    · intro h j a b he
      exact Classical.byContradiction (fun hn => h j ⟨(a,b),hn⟩ he)
    · exact fun h j u => (h j).ne u.property
  rw [ep]
  constructor
  · rintro ⟨h,hf,hi⟩
    exact ⟨hf,sub_eq_zero.mp (ec.symm.trans (h _)),fun j => ⟨fun r =>
      ⟨sub_eq_zero.mp ((en j r).symm.trans (h _)),fun i k => (ez j r i k).symm.trans (h _)⟩,hi j⟩⟩
  · rintro ⟨hf,hχ,h⟩
    refine ⟨?_,hf,fun j => (h j).2⟩
    rintro (⟨⟩ | (⟨j,r⟩ | ⟨j,r,i,k⟩))
    · rw [ec,hχ,sub_self]
    · rw [en,((h j).1 r).1,sub_self]
    · exact (ez j r i k).trans (((h j).1 r).2 i k)

end
end Eigencompatibility.ConfigurationFamily
