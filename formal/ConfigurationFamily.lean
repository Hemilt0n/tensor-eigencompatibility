import EigenpointScheme

namespace Eigencompatibility.ConfigurationFamily
noncomputable section
open scoped BigOperators Classical Topology LinearAlgebra.Projectivization
open Filter MvPolynomial Dimensions EigenpointRecovery ProjectiveFiber EigenpointScheme
variable {J ι s c : Type*} [Fintype J] [Fintype ι] [Fintype s] [Fintype c]

def Enumerates {k : ℕ} (F : Fields ℂ ι k) (l : ι → ℂ) (x : J × ι → ℂ) : Prop :=
  ∃ e : J ≃ Points F, ∀ j, eval (fun i => x (j,i)) (form l) = 1 ∧
    ∃ h, Projectivization.mk ℂ (fun i => x (j,i)) h = (e j).val

theorem eval_form_scale (l x : ι → ℂ) (u : ℂ) :
    eval (u • x) (form l) = u * eval x (form l) := by
  simp [form,Finset.mul_sum,mul_left_comm]

/-- Every principal open on normalized ordered point coordinates containing a full
diagonal configuration occurs over a principal open of parameters. The labels
give a bijection with *all* eigenpoints of the perturbed field. -/
theorem generic_full_configuration (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1))
    (l : ι → ℂ) (z : J × ι → ℂ)
    (hN : Fintype.card J = ((d+1)^Fintype.card ι-1)/d)
    (hn : ∀ j, eval (fun i => z (j,i)) (form l) = 1)
    (hi : Function.Injective (Function.curry z))
    (hz : ∀ j, DiagonalGeometry.diagonalEigenvector d (fun i => z (j,i)))
    (p : MvPolynomial (J × ι) ℂ) (hp : eval z p ≠ 0) :
    ∃ f : MvPolynomial s ℂ, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 →
      ∃ x : J × ι → ℂ, Enumerates (fieldFamily d G a) l x ∧ eval x p ≠ 0 := by
  classical
  have hnz (j : J) : (fun i => z (j,i)) ≠ 0 := by
    intro h
    have he := hn j
    rw [h] at he
    simp [form] at he
  choose lam hpow hsimple using fun j => simple_representative d hd _ (hnz j) (hz j)
  let F (u : J × ι) : MvPolynomial (s ⊕ (J × ι)) ℂ :=
    X (.inr u) ^ (d+1) - C (lam u.1) * X (.inr u) +
      ∑ t, X (.inl t) * rename (fun i => Sum.inr (u.1,i)) (G t u.2 : MvPolynomial ι ℂ)
  have hev (a : s → ℂ) (y : J × ι → ℂ) (u : J × ι) :
      eval (Sum.elim a y) (F u) = value (fieldFamily d G a) (fun i => y (u.1,i)) u.2 -
        lam u.1 * y u := by
    simp only [F,value,eval_fieldFamily,map_add,map_sub,map_mul,map_pow,map_sum,eval_X,eval_C,
      eval_rename,Function.comp_def,Sum.elim_inr,Sum.elim_inl]
    ring
  obtain ⟨q,hq,hsep⟩ := FiniteEigenalgebra.distinct_certificate _ hi
  let L (y : J × ι → ℂ) (j : J) := eval (fun i => y (j,i)) (form l)
  let normalize (y : J × ι → ℂ) (u : J × ι) := (L y u.1)⁻¹ * y u
  have hL (j : J) : Continuous fun y => L y j :=
    (form l).continuous_eval.comp (continuous_pi fun i => continuous_apply (j,i))
  have hc : ContinuousAt normalize z := continuousAt_pi.mpr fun u =>
    ((hL u.1).continuousAt.inv₀ ((hn u.1).trans_ne one_ne_zero)).mul (continuous_apply u).continuousAt
  have hnorm : normalize z = z := funext fun u => by simp [normalize,L,hn]
  have hopen : ∀ᶠ y in 𝓝 z, (∀ j, L y j ≠ 0) ∧ eval (normalize y) (p*q) ≠ 0 := by
    apply Filter.Eventually.and
    · exact Filter.eventually_all.mpr (fun j => (hL j).continuousAt.eventually_ne ((hn j).trans_ne one_ne_zero))
    · exact ((p*q).continuous_eval.continuousAt.comp hc).eventually_ne (by
        change eval (normalize z) (p*q) ≠ 0
        rw [hnorm,map_mul]; exact mul_ne_zero hp hq)
  have hom := diagonal_system_persists_in d F z (fun u => lam u.1) (fun w u => by simp [F])
    (fun u => hpow u.1 u.2) (fun u => hsimple u.1 u.2) hopen
  let vars (j : J) (i : ι) : MvPolynomial (s ⊕ (J × ι)) ℂ := X (.inr (j,i))
  let valPoly (j : J) (i : ι) := (vars j i)^(d+1) +
    ∑ t : s, X (Sum.inl t) * rename (fun b => Sum.inr (j,b)) (G t i : MvPolynomial ι ℂ)
  let eqn : J ⊕ (J × ι × ι) → MvPolynomial (s ⊕ (J × ι)) ℂ := Sum.elim
    (fun j => rename (fun i => Sum.inr (j,i)) (form l) - 1)
    (fun u => vars u.1 u.2.1 * valPoly u.1 u.2.2 - vars u.1 u.2.2 * valPoly u.1 u.2.1)
  let P : MvPolynomial (s ⊕ (J × ι)) ℂ := rename Sum.inr (p*q)
  have ep (a : s → ℂ) (y : J × ι → ℂ) : eval (Sum.elim a y) P = eval y (p*q) := eval_rename _ _ _
  have eqns (a : s → ℂ) (y : J × ι → ℂ) :
      (∀ e, eval (Sum.elim a y) (eqn e) = 0) ↔ ∀ j, L y j = 1 ∧
        vanishesAt ((wedgeField (d+1)).rangeRestrict (fieldFamily d G a)) (fun i => y (j,i)) := by
    have left (j : J) : eval (Sum.elim a y) (eqn (.inl j)) = L y j - 1 := by
      simp [eqn,L,eval_rename,Function.comp_def]
    have right (j : J) (i t : ι) : eval (Sum.elim a y) (eqn (.inr (j,i,t))) =
        eval (fun n => y (j,n)) (wedgeField (d+1) (fieldFamily d G a) i t) := by
      simp [eqn,vars,valPoly,eval_rename,Function.comp_def,wedge_apply,eval_fieldFamily]
    constructor
    · intro h j
      exact ⟨sub_eq_zero.mp ((left j).symm.trans (h _)),fun i t => (right j i t).symm.trans (h _)⟩
    · rintro h (j | ⟨j,i,t⟩)
      · rw [left,(h j).1,sub_self]
      · exact (right j i t).trans ((h j).2 i t)
  obtain ⟨g,hg,hgen⟩ := IncidenceProjection.principal_open_of_neighborhood eqn P 0 (by
    filter_upwards [hom] with a ha
    obtain ⟨y,⟨hy,hpy⟩,he⟩ := ha
    refine ⟨normalize y,(ep _ _).trans_ne hpy,(eqns _ _).mpr fun j => ?_⟩
    have hy' : (fun i => y (j,i)) ≠ 0 := by
      intro h
      apply hy j
      change eval (fun i => y (j,i)) (form l) = 0
      rw [h]; simp [form]
    have hval : value (fieldFamily d G a) (fun i => y (j,i)) = lam j • (fun i => y (j,i)) :=
      funext fun i => sub_eq_zero.mp ((hev a y (j,i)).symm.trans (he _))
    change eval ((L y j)⁻¹ • (fun i => y (j,i))) (form l) = 1 ∧ _
    refine ⟨(eval_form_scale _ _ _).trans (inv_mul_cancel₀ (hy j)),?_⟩
    exact (vanishesAt_smul_iff _ _ (inv_ne_zero (hy j)) _).mpr
      ((eigen_iff_proportional _ _ hy').mpr ⟨_,hval⟩))
  obtain ⟨f,hf,hdeg⟩ := generic_projective_degree d hd G
  refine ⟨g*f,mul_ne_zero hg hf,fun a ha => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha
  obtain ⟨x,hpx,he⟩ := hgen a ha.1
  rw [ep,map_mul,mul_ne_zero_iff] at hpx
  have h := (eqns a x).mp he
  have hx (j : J) : (fun i => x (j,i)) ≠ 0 := by
    intro hz
    have h1 := (h j).1
    change eval (fun i => x (j,i)) (form l) = 1 at h1
    rw [hz] at h1
    simp [form] at h1
  let label (j : J) : Points (fieldFamily d G a) :=
    ⟨Projectivization.mk ℂ _ (hx j),(mk_mem_eigenpoints _ _ _).mpr (h j).2⟩
  have hlabel : Function.Injective label := by
    intro j t hlabel
    obtain ⟨u,hu⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Subtype.val hlabel)
    change u • (fun i => x (t,i)) = (fun i => x (j,i)) at hu
    have hscalar := congrArg (fun v => eval v (form l)) hu
    change eval (u • fun i => x (t,i)) (form l) = L x j at hscalar
    rw [eval_form_scale] at hscalar
    change u * L x t = L x j at hscalar
    rw [(h t).1,(h j).1,mul_one] at hscalar
    rw [hscalar,one_smul] at hu
    exact hsep (Function.curry x) hpx.2 hu.symm
  obtain ⟨hfin,hcard⟩ := hdeg a ha.2
  letI := Fintype.ofFinite (Points (fieldFamily d G a))
  have hc' : Fintype.card J = Fintype.card (Points (fieldFamily d G a)) := by
    exact hN.trans (hcard.symm.trans Nat.card_eq_fintype_card)
  have bij := (Fintype.bijective_iff_injective_and_card label).mpr ⟨hlabel,hc'⟩
  exact ⟨x,⟨Equiv.ofBijective label bij,fun j => ⟨(h j).1,hx j,rfl⟩⟩,hpx.1⟩

/-- Polynomial coordinates for a linear functional on affine point representatives. -/
def linearForm (L : (ι → ℂ) →ₗ[ℂ] ℂ) : ι → ℂ := fun i => L (Pi.single i 1)

theorem eval_linearForm (L : (ι → ℂ) →ₗ[ℂ] ℂ) (x : ι → ℂ) :
    eval x (form (linearForm L)) = L x := by
  classical
  simp only [form,linearForm,map_sum,map_mul,eval_C,eval_X]
  conv_rhs => rw [← Finset.univ_sum_single x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Pi.single i (x i) = x i • (Pi.single i (1 : ℂ) : ι → ℂ) by
    rw [← Pi.single_smul',smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]

private def momentDet {k : ℕ} (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ) : MvPolynomial (J × ι) ℂ :=
  Matrix.det (fun l h => C (a l * ell (b h)) +
    ∑ j : J, rename (Prod.mk j) (∑ i, ∑ t, T l i t * (b h).val i t))

private theorem eval_momentDet {k : ℕ} (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ) (x : J × ι → ℂ) :
    eval x (momentDet b ell a T) = (momentMatrix b ell a T (pointMultiset x)).det := by
  rw [momentDet,RingHom.map_det]
  apply congrArg Matrix.det
  ext l h
  change eval x (C _ + ∑ j : J, rename (Prod.mk j) _) = _
  simp only [Matrix.map_apply,map_add,eval_C,map_sum,eval_rename,momentMatrix,pointMultiset,
    Multiset.map_map,Function.comp_def]
  rfl

/-- A single point patch, separating linear coordinate and moment inverse work
for the full unordered eigenconfiguration of every mode on one tensor open. -/
theorem generic_tensor_moment_chart [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (b : Basis c ℂ (Block ι (d+1))) :
    let P := ↥(eigenpoints (diagonalBlock (ι := ι) d))
    letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
    ∃ (l t : ι → ℂ) (ell : Block ι (d+1) →ₗ[ℂ] ℂ) (a : c → ℂ)
      (T : c → ι → ι → MvPolynomial ι ℂ) (f : MvPolynomial (Fin (d+2) → ι) ℂ),
      f ≠ 0 ∧ ∀ A, eval A f ≠ 0 → ∀ j, ∃ x : P × ι → ℂ,
        Enumerates (jointHom (d+1) A j) l x ∧
        Function.Injective (fun p => eval (fun i => x (p,i)) (form t)) ∧
        (momentMatrix b ell a T (pointMultiset x)).det ≠ 0 ∧
        ell (tensorBlock d A j) ≠ 0 ∧
        (momentMatrix b ell a T (pointMultiset x))⁻¹.mulVec a =
          b.equivFun ((ell (tensorBlock d A j))⁻¹ • tensorBlock d A j) := by
  classical
  intro P
  letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
  obtain ⟨L,z,ell,a,T,hz,hell,hm⟩ := unordered_diagonal_chart d hd b
  have hi : Function.Injective (Function.curry z) := by
    intro p q he
    obtain ⟨hp,ep⟩ := (hz p).2
    obtain ⟨hq,eq⟩ := (hz q).2
    apply Subtype.ext
    rw [← ep,← eq]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,(one_smul ℂ _).trans he.symm⟩
  let Pair := {u : P × P // u.1 ≠ u.2}
  obtain ⟨H,hH⟩ := common_point_chart (fun u : Pair => Function.curry z u.val.1 -
    Function.curry z u.val.2) (fun u => sub_ne_zero.mpr (hi.ne u.property))
  let coord (p : P) : MvPolynomial (P × ι) ℂ := rename (Prod.mk p) (form (linearForm H))
  have ec (y : P × ι → ℂ) (r : P) : eval y (coord r) = eval (fun i => y (r,i)) (form (linearForm H)) :=
    eval_rename (Prod.mk r) y _
  let sep : MvPolynomial (P × ι) ℂ := ∏ u : Pair, (coord u.val.1 - coord u.val.2)
  have hs : eval z sep ≠ 0 := by
    simp only [sep,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro u _
    rw [map_sub,ec,ec,eval_linearForm,eval_linearForm]
    exact (map_sub H _ _ ▸ hH u)
  let p := momentDet (J := P) b ell a T * sep
  have hp : eval z p ≠ 0 := by
    simp only [p,map_mul,eval_momentDet,hm,Matrix.det_one]
    exact mul_ne_zero one_ne_zero hs
  let block (F : Fields ℂ ι (d+1)) := (wedgeField (d+1)).rangeRestrict F
  let good (F : Fields ℂ ι (d+1)) := ell (block F) ≠ 0 ∧
    ∃ x : P × ι → ℂ, Enumerates F (linearForm L) x ∧ eval x p ≠ 0
  obtain ⟨f,hf,hA⟩ := generic_tensor_fields d good (by
    intro G
    obtain ⟨g,hg,hx⟩ := generic_full_configuration d hd G (linearForm L) z
      (Nat.card_eq_fintype_card.symm.trans (diagonal_eigenpoints_card d hd))
      (fun j => (eval_linearForm _ _).trans (hz j).1) hi (fun j => by
        obtain ⟨hn,he⟩ := (hz j).2
        exact (diagonal_vanishes_iff _ _).mp ((mk_mem_eigenpoints _ _ hn).mp (he ▸ j.property))) p hp
    let h : MvPolynomial _ ℂ := C (ell (diagonalBlock d)) + ∑ w, X w * C (ell (block (G w)))
    have hh : h ≠ 0 := fun he => hell (by simpa [h] using congrArg (eval (0 : (Fin (d+2) → ι) → ℂ)) he)
    refine ⟨h*g,mul_ne_zero hh hg,fun v hv => ?_⟩
    rw [map_mul,mul_ne_zero_iff] at hv
    refine ⟨?_,hx v hv.2⟩
    simpa [h,fieldFamily,block,map_sum,smul_eq_mul,diagonalBlock] using hv.1)
  refine ⟨linearForm L,linearForm H,ell,a,T,f,hf,fun A h j => ?_⟩
  obtain ⟨hne,x,hen,hp⟩ := hA A h j
  simp only [p,map_mul,mul_ne_zero_iff,eval_momentDet] at hp
  refine ⟨x,hen,?_,hp.1,hne,recover_unordered b ell a T x _
    (by simpa using inv_mul_cancel₀ hne) ?_ hp.1⟩
  · intro r s he
    by_cases hrs : r = s
    · exact hrs
    · exfalso
      have hs := hp.2
      simp only [sep,map_prod] at hs
      have hne' := Finset.prod_ne_zero_iff.mp hs (⟨(r,s),hrs⟩ : Pair) (Finset.mem_univ _)
      exact hne' (by rw [map_sub,ec,ec]; exact sub_eq_zero.mpr he)
  · intro r
    obtain ⟨e,he⟩ := hen
    obtain ⟨hn,hmk⟩ := (he r).2
    have hvan := (mk_mem_eigenpoints (tensorBlock d A j) _ hn).mp (hmk ▸ (e r).property)
    intro i t
    change eval _ ((ell (tensorBlock d A j))⁻¹ • (tensorBlock d A j).val i t) = 0
    rw [smul_eq_C_mul,map_mul,hvan,mul_zero]

private theorem normalized_eq {l x y : ι → ℂ} (hx : eval x (form l) = 1)
    (hy : eval y (form l) = 1) (hnx : x ≠ 0) (hny : y ≠ 0)
    (he : Projectivization.mk ℂ x hnx = Projectivization.mk ℂ y hny) : x = y := by
  obtain ⟨u,hu⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  have h := congrArg (fun z => eval z (form l)) hu
  change eval (u • y) (form l) = eval x (form l) at h
  rw [eval_form_scale,hx,hy,mul_one] at h
  simpa [h] using hu.symm

theorem enumerates_of_card {k : ℕ} {F : Fields ℂ ι k} {l t : ι → ℂ} {x : J × ι → ℂ}
    [Finite (Points F)] (hN : Fintype.card J = Nat.card (Points F))
    (hn : ∀ j, eval (fun i => x (j,i)) (form l) = 1 ∧
      vanishesAt ((wedgeField k).rangeRestrict F) (fun i => x (j,i)))
    (hi : Function.Injective (fun j => eval (fun i => x (j,i)) (form t))) :
    Enumerates F l x := by
  classical
  letI := Fintype.ofFinite (Points F)
  have nz (j : J) : (fun i => x (j,i)) ≠ 0 := by
    intro he
    have hh := (hn j).1
    rw [he] at hh
    simp [form] at hh
  let f (j : J) : Points F := ⟨Projectivization.mk ℂ _ (nz j),(mk_mem_eigenpoints _ _ _).mpr (hn j).2⟩
  have hif : Function.Injective f := fun j r he => hi (congrArg (fun y => eval y (form t))
    (normalized_eq (hn j).1 (hn r).1 (nz j) (nz r) (congrArg Subtype.val he)))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hif,hN.trans Nat.card_eq_fintype_card⟩),fun j => ⟨(hn j).1,nz j,rfl⟩⟩

omit [Fintype J] in
theorem eigenpoints_of_range_eq {k : ℕ} {F G : Fields ℂ ι k} {l : ι → ℂ} {x y : J × ι → ℂ}
    (hx : Enumerates F l x) (hy : Enumerates G l y)
    (he : Set.range (Function.curry x) = Set.range (Function.curry y)) :
    eigenpoints ((wedgeField k).rangeRestrict F) = eigenpoints ((wedgeField k).rangeRestrict G) := by
  have incl {F G : Fields ℂ ι k} {x y : J × ι → ℂ} (hx : Enumerates F l x) (hy : Enumerates G l y)
      (h : Set.range (Function.curry x) ⊆ Set.range (Function.curry y)) :
      eigenpoints ((wedgeField k).rangeRestrict F) ⊆ eigenpoints ((wedgeField k).rangeRestrict G) := by
    obtain ⟨e,hx⟩ := hx
    obtain ⟨g,hy⟩ := hy
    intro p hp
    obtain ⟨j,hj⟩ := e.surjective (⟨p,hp⟩ : Points F)
    obtain ⟨r,hr⟩ := h (Set.mem_range_self j)
    obtain ⟨hn,hm⟩ := (hx j).2
    obtain ⟨hn',hm'⟩ := (hy r).2
    have hmk := (Projectivization.mk_eq_mk_iff' ℂ _ _ hn hn').mpr
      ⟨1,(one_smul ℂ _).trans hr⟩
    rw [← show (e j).val = p from congrArg Subtype.val hj,← hm,hmk,hm']
    exact (g r).property
  exact Set.Subset.antisymm (incl hx hy he.le) (incl hy hx he.ge)

private theorem common_labels {V I : Type*} {A B : Set V} (he : A = B) (f : I ≃ A) (g : I ≃ B) :
    ∃ e : Equiv.Perm I, ∀ j, (f j).val = (g (e j)).val := by
  subst B
  exact ⟨f.trans g.symm,fun j => (congrArg Subtype.val (g.apply_symm_apply (f j))).symm⟩

omit [Fintype J] in
theorem perm_of_enumerates {k : ℕ} {F G : Fields ℂ ι k} {l : ι → ℂ} {x y : J × ι → ℂ}
    (hx : Enumerates F l x) (hy : Enumerates G l y)
    (he : eigenpoints ((wedgeField k).rangeRestrict F) = eigenpoints ((wedgeField k).rangeRestrict G)) :
    ∃ e : Equiv.Perm J, ∀ j i, x (j,i) = y (e j,i) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  obtain ⟨e,ep⟩ := common_labels he f g
  refine ⟨e,fun j => ?_⟩
  obtain ⟨hn,hm⟩ := (hf j).2
  obtain ⟨hn',hm'⟩ := (hg (e j)).2
  exact congrFun (normalized_eq (hf j).1 (hg (e j)).1 hn hn' (hm.trans ((ep j).trans hm'.symm)))

omit [Fintype J] in
/-- The affine representatives enumerated on a point patch are the full complex
zero locus of the dehomogenized wedge ideal. -/
theorem zeroLocus_of_enumerates {k : ℕ} {F : Fields ℂ ι k} {l : ι → ℂ} {x : J × ι → ℂ}
    (hen : Enumerates F l x) :
    zeroLocus (chartIdeal l F) = Set.range (Function.curry x) := by
  classical
  obtain ⟨e,he⟩ := hen
  rw [chartIdeal,zeroLocus_span]
  ext y
  constructor
  · intro hy
    have hn : eval y (form l) = 1 := by simpa [sub_eq_zero] using hy _ (Set.mem_insert _ _)
    have hnz : y ≠ 0 := by rintro rfl; simp [form] at hn
    have hv : vanishesAt ((wedgeField k).rangeRestrict F) y :=
      fun i t => hy _ (Set.mem_insert_of_mem _ (Set.mem_range_self (i,t)))
    let q : Points F := ⟨Projectivization.mk ℂ y hnz,(mk_mem_eigenpoints _ _ _).mpr hv⟩
    obtain ⟨j,hj'⟩ := e.surjective q
    obtain ⟨hj,hp⟩ := (he j).2
    have hmk : Projectivization.mk ℂ _ hj = Projectivization.mk ℂ y hnz :=
      hp.trans (congrArg Subtype.val hj')
    exact ⟨j,normalized_eq (he j).1 hn hj hnz hmk⟩
  · rintro ⟨j,rfl⟩ p (rfl | ⟨⟨i,t⟩,rfl⟩)
    · change eval (fun i => x (j,i)) (form l - 1) = 0
      rw [map_sub,map_one,(he j).1,sub_self]
    · obtain ⟨hj,hp⟩ := (he j).2
      have hm : Projectivization.mk ℂ _ hj ∈ eigenpoints ((wedgeField k).rangeRestrict F) :=
        hp ▸ (e j).property
      exact (mk_mem_eigenpoints ((wedgeField k).rangeRestrict F) _ hj).mp hm i t

omit [Fintype J] in
/-- The Hilbert point on this patch is the vanishing ideal of the entire
unordered configuration, as an equality of ideals. -/
theorem ideal_of_enumerates {k : ℕ} {F : Fields ℂ ι k} {l : ι → ℂ} {x : J × ι → ℂ}
    (hen : Enumerates F l x) (hr : IsReduced (ChartRing l F)) :
    chartIdeal l F = vanishingIdeal (Set.range (Function.curry x)) := by
  rw [← zeroLocus_of_enumerates hen,vanishingIdeal_zeroLocus_eq_radical]
  exact ((Ideal.isRadical_iff_quotient_reduced _).mpr hr).radical.symm

end
end Eigencompatibility.ConfigurationFamily
