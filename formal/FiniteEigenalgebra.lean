import GenericRecovery
import UnorderedRecovery

/-! The affine fixed-vector algebra of a homogeneous field. At the diagonal field the
relations are `X i ^ (d+1) - X i`. Deforming the reductions of bounded monomials
gives a polynomial determinant controlling the entire quotient algebra. -/

namespace Eigencompatibility.FiniteEigenalgebra
noncomputable section
open scoped BigOperators Classical
open MvPolynomial Dimensions EigenpointRecovery
variable {ι s : Type*} [Fintype ι] [Fintype s]
local notation "R" => MvPolynomial ι ℂ

def equation (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) (i : ι) : R :=
  X i ^ (d+1) - X i + ∑ l, C (a l) * (G l i : R)

def fixedIdeal (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) : Ideal R :=
  Ideal.span (Set.range (equation d G a))

abbrev Box (ι : Type*) (d : ℕ) := ι → Fin (d+1)

def boxExp {d : ℕ} (u : Box ι d) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (u i).val)

private theorem degree_box {d : ℕ} (u : Box ι d) :
    (boxExp u).degree ≤ Fintype.card ι * d := by
  calc
    _ ≤ ∑ _i ∈ (boxExp u).support, d := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (u i).isLt
    _ ≤ _ := by simpa using Nat.mul_le_mul_right d (Finset.card_le_univ (boxExp u).support)

private def deformation (e : ι →₀ ℕ) (u : s → R) (a : s → ℂ) : R :=
  monomial e 1 + ∑ l, C (a l) * u l

/-- Reduce one power at a time; each perturbation has the same degree bound as
the original monomial. The coefficients of the resulting column are affine-linear
in all the field parameters. -/
private theorem reduce_monomial (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1))
    (e : ι →₀ ℕ) :
    ∃ (b : Box ι d) (u : s → R), (∀ l, (u l).totalDegree ≤ e.degree) ∧
      ∀ a, deformation e u a - monomial (boxExp b) 1 ∈ fixedIdeal d G a := by
  classical
  by_cases h : ∀ i, e i ≤ d
  · let b : Box ι d := fun i => ⟨e i,Nat.lt_succ_of_le (h i)⟩
    have hb : boxExp b = e := by ext i; rfl
    exact ⟨b,0,by simp,by simp [deformation,hb]⟩
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    let r := e - Finsupp.single i (d+1)
    let t := r + Finsupp.single i 1
    have hre : r + Finsupp.single i (d+1) = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have hdeg : r.degree + (d+1) = e.degree := by
      simpa using congrArg Finsupp.degree hre
    have ht : t.degree = r.degree + 1 := by simp [t]
    have hlt : t.degree < e.degree := by omega
    obtain ⟨b,u,hu,hred⟩ := reduce_monomial d hd G t
    let m : R := monomial r 1
    refine ⟨b,fun l => u l + m * (G l i : R),fun l => ?_,fun a => ?_⟩
    · apply (totalDegree_add _ _).trans (max_le ((hu l).trans hlt.le) ?_)
      apply (totalDegree_mul _ _).trans
      rw [← hdeg]
      exact Nat.add_le_add (totalDegree_monomial_le _ _) (G l i).property.totalDegree_le
    · have hm : m * equation d G a i ∈ fixedIdeal d G a :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
      convert (fixedIdeal d G a).add_mem (hred a) hm using 1
      simp only [deformation,← hre,t,monomial_add_single,pow_one,equation,mul_add,Finset.sum_add_distrib,
        Finset.mul_sum]
      simp_rw [show ∀ l, C (a l) * (m * (G l i : R)) = m * (C (a l) * (G l i : R)) by
        intro l; ring]
      change _ = (m * X i + _ - _) + _
      dsimp only [m]
      ring
termination_by e.degree
decreasing_by exact hlt

abbrev Fiber (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) :=
  R ⧸ fixedIdeal d G a

def residue (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) : R →ₐ[ℂ] Fiber d G a :=
  Ideal.Quotient.mkₐ ℂ _

def boxMonomial {d : ℕ} (j : Box ι d) : R := monomial (boxExp j) 1

/-- A single determinant, equal to one at the diagonal, supplies polynomial
numerators for the normal forms of every polynomial up to the prescribed degree. -/
theorem bounded_normal_forms (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1)) (D : ℕ) :
    ∃ f : MvPolynomial s ℂ, eval 0 f = 1 ∧ ∀ p : R, p.totalDegree ≤ D →
      ∃ num : Box ι d → MvPolynomial s ℂ, ∀ a,
        eval a f • residue d G a p =
          ∑ j, eval a (num j) • residue d G a (boxMonomial j) := by
  classical
  let E := {e : ι →₀ ℕ // e.degree ≤ D}
  letI : Fintype E := (Finsupp.finite_of_degree_le (σ := ι) D).fintype
  choose b u hu hred using fun e : E => reduce_monomial d hd G e.val
  let M : Matrix E E (MvPolynomial s ℂ) := fun i j =>
    C (coeff i.val (monomial j.val (1 : ℂ))) + ∑ l, X l * C (coeff i.val (u j l))
  have hentry (a : s → ℂ) (i j : E) :
      eval a (M i j) = coeff i.val (deformation j.val (u j) a) := by
    simp [M,deformation,coeff_sum,coeff_C_mul]
  have hzero : M.map (eval 0) = 1 := by
    ext i j
    simp [M,Matrix.one_apply,coeff_monomial,eq_comm,Subtype.val_inj]
  refine ⟨M.det,((eval (0 : s → ℂ)).map_det M).trans ((congrArg Matrix.det hzero).trans Matrix.det_one),?_⟩
  intro p hp
  let v : E → MvPolynomial s ℂ := fun i => C (coeff i.val p)
  let t := M.adjugate.mulVec v
  have heq : M.mulVec t = M.det • v := by
    rw [show t = M.adjugate.mulVec v from rfl,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  let num (j : Box ι d) := ∑ e : E, if b e = j then t e else 0
  refine ⟨num,fun a => ?_⟩
  have hpoly : eval a M.det • p = ∑ e : E, eval a (t e) • deformation e.val (u e) a := by
    ext i
    rw [coeff_smul,coeff_sum]
    simp only [coeff_smul,smul_eq_mul]
    by_cases hi : i.degree ≤ D
    · let n : E := ⟨i,hi⟩
      have h := congrArg (eval a) (congrFun heq n)
      change eval a (∑ e, M n e * t e) = eval a (M.det * C (coeff i p)) at h
      rw [map_sum,map_mul,eval_C] at h
      simp only [map_mul,hentry,mul_comm (coeff n.val _) _] at h
      exact h.symm
    · have hz (e : E) : coeff i (deformation e.val (u e) a) = 0 := by
        have hm : coeff i (monomial e.val (1 : ℂ)) = 0 := by
          rw [coeff_monomial,if_neg]; rintro rfl; exact hi e.property
        simp only [deformation,coeff_add,coeff_sum,coeff_C_mul,hm,zero_add]
        exact Finset.sum_eq_zero fun l _ => by
          rw [coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt ((hu e l).trans e.property) (lt_of_not_ge hi)),mul_zero]
      simp only [hz,mul_zero,Finset.sum_const_zero,
        coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hp (lt_of_not_ge hi))]
  have hq (e : E) : residue d G a (deformation e.val (u e) a) =
      residue d G a (boxMonomial (b e)) := Ideal.Quotient.eq.mpr (hred e a)
  have h := congrArg (residue d G a) hpoly
  simp only [map_sum,map_smul,hq] at h
  rw [h]
  simp only [num,map_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [apply_ite (eval a),ite_smul]

def boxMap (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) :
    (Box ι d → ℂ) →ₗ[ℂ] Fiber d G a :=
  Fintype.linearCombination ℂ (fun j => residue d G a (boxMonomial j))

theorem generic_box_spanning (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1)) :
    ∃ f : MvPolynomial s ℂ, eval 0 f = 1 ∧
      ∀ a, eval a f ≠ 0 → Function.Surjective (boxMap d G a) := by
  classical
  let D := Fintype.card ι * d + 1
  obtain ⟨f,hf,hr⟩ := bounded_normal_forms d hd G D
  refine ⟨f,hf,fun a ha => ?_⟩
  let q := residue d G a
  let W := LinearMap.range (boxMap d G a)
  have small (p : R) (h : p.totalDegree ≤ D) : q p ∈ W := by
    obtain ⟨num,hnum⟩ := hr p h
    have hm : eval a f • q p ∈ W := ⟨fun j => eval a (num j),(hnum a).symm⟩
    simpa only [← smul_assoc,smul_eq_mul,inv_mul_cancel₀ ha,one_smul] using W.smul_mem (eval a f)⁻¹ hm
  have closed (i : ι) (v : Fiber d G a) (hv : v ∈ W) : v * q (X i) ∈ W := by
    rw [show W = Submodule.span ℂ (Set.range fun j : Box ι d => q (boxMonomial j)) from
      Fintype.range_linearCombination ..] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j,rfl⟩ := h
      rw [← map_mul]
      apply small
      apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add ((totalDegree_monomial_le _ _).trans (degree_box j))
        (le_of_eq (totalDegree_X i))
    | zero => simp
    | add x y _ _ hx hy => simpa only [add_mul] using W.add_mem hx hy
    | smul c x _ hx => simpa only [smul_mul_assoc] using W.smul_mem c hx
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro v hv
  clear hv
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (fixedIdeal d G a) v
  change q p ∈ W
  induction p using MvPolynomial.induction_on with
  | C c => exact small _ (by simp)
  | add p r hp hr => simpa only [map_add] using W.add_mem hp hr
  | mul_X p i hp => simpa only [map_mul] using closed i _ hp

/-- An evaluation homomorphism on the presented algebra for any labelled set of
actual fixed vectors. Its source is the quotient by the equations themselves. -/
def evaluateFiber {J : Type*} (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ)
    (x : J → ι → ℂ) (hx : ∀ j i, eval (x j) (equation d G a i) = 0) :
    Fiber d G a →ₐ[ℂ] (J → ℂ) := by
  let ev := Pi.algHom ℂ _ (fun j => aeval (x j) : ∀ _ : J, R →ₐ[ℂ] ℂ)
  apply Ideal.Quotient.liftₐ _ ev
  have hI : fixedIdeal d G a ≤ RingHom.ker ev.toRingHom := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact funext fun j => hx j i)
  exact fun _ hp => hI hp

omit [Fintype ι] in
theorem evaluate_residue {J : Type*} (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ)
    (x : J → ι → ℂ) (hx : ∀ j i, eval (x j) (equation d G a i) = 0) (p : R) (j : J) :
    evaluateFiber d G a x hx (residue d G a p) j = eval (x j) p := rfl

def gridLabel (d : ℕ) (hd : 0 < d) : Fin (d+1) ≃ ↥(rootGrid (K := ℂ) d) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,rootGrid_card (Complex.isPrimitiveRoot_exp d hd.ne')])

def gridPoint (d : ℕ) (hd : 0 < d) (j : Box ι d) (i : ι) : ℂ := (gridLabel d hd (j i)).val

omit [Fintype ι] in
theorem gridPoint_injective (d : ℕ) (hd : 0 < d) : Function.Injective (gridPoint (ι := ι) d hd) := by
  intro j k h
  exact funext fun i => (gridLabel d hd).injective (Subtype.ext (congrFun h i))

omit [Fintype ι] in
/-- A polynomial inequation which keeps a finite list of affine points distinct. -/
theorem distinct_certificate {J : Type*} [Fintype J] (x : J → ι → ℂ) (hi : Function.Injective x) :
    ∃ P : MvPolynomial (J × ι) ℂ, eval (Function.uncurry x) P ≠ 0 ∧
      ∀ y : J → ι → ℂ, eval (Function.uncurry y) P ≠ 0 → Function.Injective y := by
  classical
  let pairs := {q : J × J // q.1 ≠ q.2}
  have h (q : pairs) : ∃ i, x q.val.1 i ≠ x q.val.2 i := by
    by_contra! he
    exact q.property (hi (funext he))
  choose i hsep using h
  let P : MvPolynomial (J × ι) ℂ := ∏ q : pairs, (X (q.val.1,i q) - X (q.val.2,i q))
  have hP (y : J → ι → ℂ) : eval (Function.uncurry y) P ≠ 0 ↔
      ∀ q : pairs, y q.val.1 (i q) ≠ y q.val.2 (i q) := by
    simp [P,Finset.prod_ne_zero_iff,Function.uncurry,sub_ne_zero]
  refine ⟨P,(hP x).mpr hsep,fun y hy a b hab => ?_⟩
  by_contra hn
  exact (hP y).mp hy ⟨(a,b),hn⟩ (congrFun hab _)

/-- On a principal open the evaluation homomorphism of the full fixed-vector
algebra is a product-of-fields isomorphism. Any polynomial inequation on the
ordered grid can be retained. Its labels include the origin. -/
theorem generic_split_fixed_algebra (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1))
    (p : MvPolynomial (Box ι d × ι) ℂ) (hp : eval (Function.uncurry (gridPoint d hd)) p ≠ 0) :
    ∃ f : MvPolynomial s ℂ, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 →
      ∃ (x : Box ι d → ι → ℂ) (hx : ∀ j i, eval (x j) (equation d G a i) = 0),
        eval (Function.uncurry x) p ≠ 0 ∧ Function.Injective x ∧
        Function.Bijective (evaluateFiber d G a x hx) ∧ Function.Bijective (boxMap d G a) := by
  classical
  let z := Function.uncurry (gridPoint (ι := ι) d hd)
  have hgrid (u : Box ι d × ι) : z u ∈ rootGrid d := (gridLabel d hd (u.1 u.2)).property
  obtain ⟨q,hq,hsep⟩ := distinct_certificate _ (gridPoint_injective (ι := ι) d hd)
  let F (u : Box ι d × ι) : MvPolynomial (s ⊕ (Box ι d × ι)) ℂ :=
    X (.inr u) ^ (d+1) - X (.inr u) +
      ∑ l : s, X (.inl l) * rename (fun i => Sum.inr (u.1,i)) (G l u.2 : R)
  have he (a : s → ℂ) (y : Box ι d × ι → ℂ) (u : Box ι d × ι) :
      eval (Sum.elim a y) (F u) = eval (fun i => y (u.1,i)) (equation d G a u.2) := by
    simp [F,equation,eval_rename,Function.comp_def]
  have hh := diagonal_system_persists d F z (fun _ => 1)
    (fun w i => by simp [F]) (fun i => by
      rw [one_mul]
      rcases (DiagonalGeometry.grid_coordinate_iff d hd _).mp (hgrid i) with h | h
      · simp [h]
      · rw [pow_succ,h,one_mul])
    (fun i => DiagonalGeometry.simple_diagonal_chart_coordinate d hd _ (hgrid i))
    (p*q) (by rw [map_mul]; exact mul_ne_zero hp hq)
  let P : MvPolynomial (s ⊕ (Box ι d × ι)) ℂ := rename Sum.inr (p*q)
  have hev (a : s → ℂ) (y : Box ι d × ι → ℂ) :
      eval (Sum.elim a y) P = eval y (p*q) := eval_rename _ _ _
  obtain ⟨g,hg,hgen⟩ := IncidenceProjection.principal_open_of_neighborhood F P 0 (by
    filter_upwards [hh] with a ha
    obtain ⟨w,hw,h⟩ := ha
    exact ⟨w,(hev a w).trans_ne hw,h⟩)
  obtain ⟨f,hf,hspan⟩ := generic_box_spanning d hd G
  have hf' : f ≠ 0 := fun h => zero_ne_one ((map_zero (eval (0 : s → ℂ))).symm.trans (h ▸ hf))
  refine ⟨g*f,mul_ne_zero hg hf',fun a ha => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha
  obtain ⟨y,hy,hF⟩ := hgen a ha.1
  rw [hev,map_mul,mul_ne_zero_iff] at hy
  let x := Function.curry y
  have hinj : Function.Injective x := hsep x hy.2
  have hx (j i) : eval (x j) (equation d G a i) = 0 := (he a y (j,i)).symm.trans (hF (j,i))
  let ev := evaluateFiber d G a x hx
  have hs : Function.Surjective ev := by
    intro v
    obtain ⟨h,heval⟩ := interpolate_values x hinj v
    exact ⟨residue d G a h,funext heval⟩
  have hb := hspan a ha.2
  let T := ev.toLinearMap.comp (boxMap d G a)
  have hT : Function.Injective T := (LinearMap.injective_iff_surjective (f := T)).mpr (hs.comp hb)
  refine ⟨x,hx,hy.1,hinj,⟨?_,hs⟩,fun _ _ h => hT (congrArg ev h),hb⟩
  intro v w heq
  obtain ⟨v,rfl⟩ := hb v
  obtain ⟨w,rfl⟩ := hb w
  exact congrArg _ (hT heq)

omit [Fintype ι] in
theorem eval_equation (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) (x : ι → ℂ) (i : ι) :
    eval x (equation d G a i) = eval x (fieldFamily d G a i : R) - x i := by
  rw [eval_fieldFamily]
  simp only [equation,map_add,map_sub,map_mul,map_pow,map_sum,eval_C,eval_X]
  ring

/-- The leading forms have no common projective zero wherever this homogeneous
Macaulay determinant is nonzero. It takes the value one at the diagonal field. -/
theorem generic_basepoint_free (d : ℕ) (G : s → Fields ℂ ι (d+1)) :
    ∃ f : MvPolynomial s ℂ, eval 0 f = 1 ∧ ∀ a, eval a f ≠ 0 → ∀ x : ι → ℂ,
      (∀ i, eval x (fieldFamily d G a i : R) = 0) → x = 0 := by
  classical
  let D := Fintype.card ι * d + 1
  let E := {e : ι →₀ ℕ // e.degree = D}
  letI : Fintype E := Fintype.ofEquiv _ (expEquiv ι D)
  have pivot (e : E) : ∃ i, d+1 ≤ e.val i := by
    by_contra! h
    let b : Box ι d := fun i => ⟨e.val i,h i⟩
    have hb : boxExp b = e.val := by ext; rfl
    have he := degree_box b
    rw [hb,e.property] at he
    exact Nat.not_succ_le_self _ he
  choose i hi using pivot
  let r (e : E) := e.val - Finsupp.single (i e) (d+1)
  have hre (e : E) : r e + Finsupp.single (i e) (d+1) = e.val :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hi e))
  have hrdeg (e : E) : (r e).degree + (d+1) = D := by
    simpa [e.property] using congrArg Finsupp.degree (hre e)
  let col (a : s → ℂ) (e : E) : R := monomial (r e) 1 * (fieldFamily d G a (i e) : R)
  have hcol (a : s → ℂ) (e : E) : (col a e).IsHomogeneous D := by
    rw [← hrdeg e]
    exact (isHomogeneous_monomial _ rfl).mul (fieldFamily d G a (i e)).property
  let M : Matrix E E (MvPolynomial s ℂ) := fun j e =>
    C (coeff j.val (monomial e.val (1 : ℂ))) +
      ∑ l, X l * C (coeff j.val (monomial (r e) 1 * (G l (i e) : R)))
  have h0 : M.map (eval 0) = 1 := by
    ext j e
    simp [M,Matrix.one_apply,coeff_monomial,Subtype.val_inj,eq_comm]
  refine ⟨M.det,((eval (0 : s → ℂ)).map_det M).trans ((congrArg Matrix.det h0).trans Matrix.det_one),
    fun a ha x hx => ?_⟩
  have hpoly (e : E) : col a e = monomial e.val 1 +
      ∑ l, C (a l) * (monomial (r e) 1 * (G l (i e) : R)) := by
    apply MvPolynomial.funext
    intro y
    simp only [col,map_mul,eval_fieldFamily,map_add,map_sum,eval_C,mul_add,Finset.mul_sum]
    rw [← eval_X (f := y) (i e), ← map_pow, ← map_mul, ← monomial_add_single, hre]
    simp only [mul_left_comm]
  have hm (j e : E) : eval a (M j e) = coeff j.val (col a e) := by
    simp [M,hpoly,coeff_sum,coeff_C_mul]
  let v (e : E) := eval x (monomial e.val (1 : ℂ))
  have heval (e : E) : (∑ j : E, eval a (M j e) * v j) = eval x (col a e) := by
    rw [eval_eq]
    simp only [hm,v,eval_monomial,one_mul,Finsupp.prod]
    let term (j : ι →₀ ℕ) := coeff j (col a e) * ∏ i ∈ j.support, x i ^ j i
    have hs (j) (hj : j ∈ (col a e).support) : j.degree = D := by
      rw [Finsupp.degree_eq_weight_one]
      exact hcol a e (mem_support_iff.mp hj)
    change (∑ j : E, term j.val) = ∑ j ∈ (col a e).support, term j
    rw [← Finset.sum_subtype_of_mem term hs]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_subtype] at hj
    simp [term,not_mem_support_iff.mp hj]
  have hv : (M.map (eval a)).transpose.mulVec v = 0 := by
    funext e
    exact (heval e).trans (by simp [col,hx])
  have hdet : (M.map (eval a)).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact ((eval a).map_det M).symm.trans_ne ha
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hv0 : v = 0 := hinj (hv.trans (Matrix.mulVec_zero _).symm)
  funext j
  let e : E := ⟨Finsupp.single j D, Finsupp.degree_single _ _⟩
  have h := congrFun hv0 e
  change eval x (monomial (Finsupp.single j D) 1) = 0 at h
  rw [← X_pow_eq_monomial,map_pow,eval_X] at h
  exact (pow_eq_zero h)

end
end Eigencompatibility.FiniteEigenalgebra
