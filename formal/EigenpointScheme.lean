import ProjectiveFiber
import TensorReconstruction

/-! Coordinate rings of the projective wedge equations on the ordinary affine patches
`l(x) = 1`. Reducedness descends from the fixed-vector algebra by adjoining a unit
which rescales the universal eigenvector into a fixed vector. -/
namespace Eigencompatibility.EigenpointScheme
noncomputable section
open scoped BigOperators Classical
open MvPolynomial Dimensions EigenpointRecovery FiniteEigenalgebra ProjectiveFiber
variable {ι s : Type*} [Fintype ι] [Fintype s]
local notation "R" => MvPolynomial ι ℂ

def form (l : ι → ℂ) : R := ∑ i, C (l i) * X i
def eigenvalue {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k) : R := ∑ i, C (l i) * (F i : R)

def chartIdeal {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k) : Ideal R :=
  Ideal.span (insert (form l - 1) (Set.range fun u : ι × ι => wedgeField k F u.1 u.2))

abbrev ChartRing {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k) := R ⧸ chartIdeal l F
def chartQuot {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k) : R →ₐ[ℂ] ChartRing l F :=
  Ideal.Quotient.mkₐ ℂ _

private theorem chart_normal {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k) :
    chartQuot l F (form l) = 1 := by
  have h : form l - 1 ∈ chartIdeal l F := Ideal.subset_span (Set.mem_insert _ _)
  have he : chartQuot l F (form l - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  simpa only [map_sub,map_one,sub_eq_zero] using he

private theorem chart_field {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k) (i : ι) :
    chartQuot l F (F i : R) = chartQuot l F (eigenvalue l F) * chartQuot l F (X i) := by
  let q := chartQuot l F
  have hw (j : ι) : q (X j) * q (F i : R) = q (F j : R) * q (X i) := by
    have h : wedgeField k F j i ∈ chartIdeal l F :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self (j,i)))
    have he : q (wedgeField k F j i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa only [wedge_apply,map_sub,map_mul,sub_eq_zero,mul_comm (q (X i))] using he
  calc
    _ = q (form l) * q (F i : R) := by rw [chart_normal,one_mul]
    _ = _ := by
      change q (form l) * q (F i : R) = q (eigenvalue l F) * q (X i)
      simp only [form,eigenvalue,map_sum,map_mul,Finset.sum_mul,mul_assoc,hw]

private theorem chart_unit {k : ℕ} (l : ι → ℂ) (F : Fields ℂ ι k)
    (hfree : ∀ y, value F y = 0 → y = 0) : IsUnit (chartQuot l F (eigenvalue l F)) := by
  let I := chartIdeal l F
  let v := eigenvalue l F
  let J : Ideal R := I ⊔ Ideal.span {v}
  have hzero : zeroLocus J = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro y hy
    have hI : I ≤ RingHom.ker (eval y) := fun p hp => hy p (Ideal.mem_sup_left hp)
    let ev := Ideal.Quotient.lift I (eval y) hI
    have hvzero : eval y v = 0 := hy _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have hF : value F y = 0 := funext fun i => by
      have he := congrArg ev (chart_field l F i)
      change eval y (F i : R) = ev (_ * _) at he
      rw [map_mul] at he
      change eval y (F i : R) = eval y v * eval y (X i) at he
      simpa [hvzero,value] using he
    have hn := congrArg ev (chart_normal l F)
    change eval y (form l) = ev 1 at hn
    rw [map_one,hfree y hF] at hn
    simp [form] at hn
  have hJ : J = ⊤ := Ideal.radical_eq_top.mp (by
    rw [← vanishingIdeal_zeroLocus_eq_radical,hzero,vanishingIdeal_empty])
  have h1 : (1 : R) ∈ J := hJ ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hai : chartQuot l F a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h := congrArg (chartQuot l F) he
  rw [map_add,map_mul,map_one,hai,zero_add] at h
  exact isUnit_of_mul_eq_one _ _ h

omit [Fintype ι] in
private theorem homogeneous_scale {A : Type*} [CommRing A] [Algebra ℂ A] {p : R} {k : ℕ}
    (hp : p.IsHomogeneous k) (t : A) (y : ι → A) :
    aeval (fun i => t * y i) p = t^k * aeval y p := by
  simp only [aeval_def,eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e.degree = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp he)
  change (∑ i ∈ e.support, e i) = k at hdeg
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hdeg]
  ring

/-- A homomorphic image of a finite product of fields contains no nonzero
nilpotents, even when the target ring contains nilpotents. -/
private theorem nilpotent_image {J A : Type*} [CommRing A] (φ : (J → ℂ) →+* A)
    (x : J → ℂ) (hx : IsNilpotent (φ x)) : φ x = 0 := by
  obtain ⟨n,hn⟩ := hx
  let y : J → ℂ := fun i => if x i = 0 then 0 else (x i)⁻¹ ^ n
  have hxy : x = x^(n+1) * y := by
    funext i
    change x i = x i ^ (n+1) * (if x i = 0 then 0 else (x i)⁻¹ ^ n)
    by_cases h : x i = 0
    · simp [h]
    · simp [h,pow_succ',← mul_assoc,← mul_pow]
  have h := congrArg φ hxy
  rwa [map_mul,map_pow,pow_succ,hn,zero_mul,zero_mul] at h

private theorem unit_root_extension {B : Type*} [CommRing B] (d : ℕ) (hd : 0 < d) (v : Bˣ) :
    ∃ (g : Polynomial B) (t : (AdjoinRoot g)ˣ),
      Function.Injective (algebraMap B (AdjoinRoot g)) ∧
      (t : AdjoinRoot g)^d * algebraMap B (AdjoinRoot g) v = 1 := by
  classical
  let g := Polynomial.X^d - Polynomial.C (↑v⁻¹ : B)
  have hm : g.Monic := Polynomial.monic_X_pow_sub_C _ hd.ne'
  have ht : (AdjoinRoot.root g)^d = AdjoinRoot.of g (↑v⁻¹ : B) := by
    have h := AdjoinRoot.eval₂_root g
    simpa only [g,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,sub_eq_zero] using h
  have htunit : IsUnit (AdjoinRoot.root g) := by
    apply (isUnit_pow_iff hd.ne').mp
    rw [ht]
    exact v⁻¹.isUnit.map _
  refine ⟨g,htunit.unit,?_,?_⟩
  · nontriviality B
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    by_contra h
    have hc : Polynomial.C b ≠ 0 := Polynomial.C_ne_zero.mpr h
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hm hc
      (by rw [Polynomial.natDegree_C,Polynomial.natDegree_X_pow_sub_C]; exact hd) hb
  · rw [htunit.unit_spec,ht,AdjoinRoot.algebraMap_eq,← map_mul,Units.inv_mul,map_one]

/-- Reducedness of the actual affine chart defined by the wedge generators.
This applies to every chart functional and uses the original ideal. -/
theorem chart_reduced_of_split (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1))
    (a : s → ℂ) (hfree : ∀ y, value (fieldFamily d G a) y = 0 → y = 0)
    (split : Fiber d G a ≃ₐ[ℂ] (Box ι d → ℂ)) (l : ι → ℂ) :
    IsReduced (ChartRing l (fieldFamily d G a)) := by
  classical
  let F := fieldFamily d G a
  let B := ChartRing l F
  let q := chartQuot l F
  let hu := chart_unit l F hfree
  obtain ⟨g,t,hinj,hroot⟩ := unit_root_extension d hd hu.unit
  let E := AdjoinRoot g
  let ιB : B →ₐ[ℂ] E := { AdjoinRoot.of g with commutes' := fun _ => rfl }
  have htroot : (t : E)^d * ιB hu.unit.val = 1 := hroot
  let unscaled := ιB.comp q
  let scaled : R →ₐ[ℂ] E := aeval fun i => (t : E) * unscaled (X i)
  have hom {p : R} {n : ℕ} (hp : p.IsHomogeneous n) : scaled p = (t : E)^n * unscaled p := by
    rw [show scaled p = _ from homogeneous_scale hp (t : E) (fun i => unscaled (X i))]
    exact congrArg ((t : E)^n * ·) (congrArg (fun φ : R →ₐ[ℂ] E => φ p) (aeval_unique unscaled).symm)
  have hz (i : ι) : scaled (equation d G a i) = 0 := by
    have heq : equation d G a i = (F i : R) - X i := MvPolynomial.funext fun x => by
      rw [eval_equation,map_sub,eval_X]
    have hv : unscaled (F i : R) = ιB hu.unit.val * unscaled (X i) := by
      rw [hu.unit_spec]
      exact (congrArg ιB (chart_field l F i)).trans (map_mul ιB _ _)
    rw [heq,map_sub,hom (F i).property,hv,pow_succ]
    change (t : E)^d * t * (ιB hu.unit.val * unscaled (X i)) -
      aeval (fun j => (t : E) * unscaled (X j)) (X i) = 0
    rw [aeval_X]
    linear_combination ((t : E) * unscaled (X i)) * htroot
  have hker : fixedIdeal d G a ≤ RingHom.ker scaled.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  let lift := Ideal.Quotient.liftₐ (fixedIdeal d G a) scaled (fun _ hp => hker hp)
  have ht : (t : E) ∈ scaled.range := by
    refine ⟨form l,?_⟩
    have hhom : (form l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _
      (fun i _ => (isHomogeneous_X ℂ i).C_mul (l i))
    change scaled (form l) = (t : E)
    rw [hom hhom,pow_one]
    change (t : E) * ιB (q (form l)) = _
    rw [chart_normal,map_one,mul_one]
  have clearDenom (b : B) : ∃ n : ℕ, (t : E)^n * ιB b ∈ scaled.range := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (chartIdeal l F) b
    change ∃ n : ℕ, (t : E)^n * unscaled p ∈ scaled.range
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0,?_⟩
      rw [pow_zero,one_mul]
      exact ⟨C c,(scaled.commutes c).trans (unscaled.commutes c).symm⟩
    | add p r hp hr =>
      obtain ⟨n,hn⟩ := hp
      obtain ⟨m,hm⟩ := hr
      refine ⟨n+m,?_⟩
      rw [map_add,pow_add,mul_add]
      convert scaled.range.add_mem (scaled.range.mul_mem (scaled.range.pow_mem ht m) hn)
        (scaled.range.mul_mem (scaled.range.pow_mem ht n) hm) using 1
      ring
    | mul_X p i hp =>
      obtain ⟨n,hn⟩ := hp
      refine ⟨n+1,?_⟩
      rw [map_mul,pow_succ]
      have hm : (t : E) * unscaled (X i) ∈ scaled.range := ⟨X i,aeval_X _ _⟩
      convert scaled.range.mul_mem hn hm using 1
      ring
  constructor
  intro b hb
  obtain ⟨n,p,hp⟩ := clearDenom b
  have hnil : IsNilpotent (scaled p) := hp ▸ (Commute.all _ _).isNilpotent_mul_right (hb.map ιB)
  let φ := lift.comp split.symm.toAlgHom
  have hn := nilpotent_image φ.toRingHom (split (residue d G a p))
  have hval : φ (split (residue d G a p)) = scaled p := by
    change lift (split.symm (split _)) = _
    rw [split.symm_apply_apply]; rfl
  have he : (t : E)^n * ιB b = 0 := hp ▸ (hval ▸ hn (hval.symm ▸ hnil))
  apply hinj
  change ιB b = ιB 0
  rw [map_zero]
  exact (t.isUnit.pow n).mul_left_cancel (he.trans (mul_zero _).symm)

theorem generic_reduced_charts (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1)) :
    ∃ f : MvPolynomial s ℂ, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 → ∀ l : ι → ℂ,
      IsReduced (ChartRing l (fieldFamily d G a)) := by
  obtain ⟨p,hp,hfree⟩ := generic_basepoint_free d G
  obtain ⟨q,hq,hgen⟩ := generic_split_fixed_algebra d hd G 1 (by simp)
  have hp' : p ≠ 0 := by intro h; simp [h] at hp
  refine ⟨p*q,mul_ne_zero hp' hq,fun a ha => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha
  obtain ⟨x,hx,_,_,he,_⟩ := hgen a ha.2
  exact chart_reduced_of_split d hd G a (fun y hy => hfree a ha.1 y (congrFun hy))
    (AlgEquiv.ofBijective _ he)

/-- On one nonempty open of tensor space all mode eigenschemes have the prescribed
number of points, and every affine projective chart has reduced coordinate ring. -/
theorem generic_tensor_eigenschemes (d : ℕ) (hd : 0 < d) :
    ∃ f : MvPolynomial (Fin (d+2) → ι) ℂ, f ≠ 0 ∧
      ∀ A : Concrete.Tensor ℂ (Fin (d+2)) ι, eval A f ≠ 0 → ∀ j,
        Finite (Points (jointHom (d+1) A j)) ∧
        Nat.card (Points (jointHom (d+1) A j)) = ((d+1)^(Fintype.card ι)-1)/d ∧
        ∀ l : ι → ℂ, IsReduced (ChartRing l (jointHom (d+1) A j)) := by
  apply generic_tensor_fields d (fun F : Fields ℂ ι (d+1) => Finite (Points F) ∧
    Nat.card (Points F) = ((d+1)^(Fintype.card ι)-1)/d ∧ ∀ l : ι → ℂ, IsReduced (ChartRing l F))
  intro G
  obtain ⟨p,hp,hdeg⟩ := generic_projective_degree d hd G
  obtain ⟨q,hq,hred⟩ := generic_reduced_charts d hd G
  refine ⟨p*q,mul_ne_zero hp hq,fun a ha => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha
  exact ⟨(hdeg a ha.1).1,(hdeg a ha.1).2,hred a ha.2⟩

end
end Eigencompatibility.EigenpointScheme

#print axioms Eigencompatibility.EigenpointScheme.generic_reduced_charts
#print axioms Eigencompatibility.EigenpointScheme.generic_tensor_eigenschemes
