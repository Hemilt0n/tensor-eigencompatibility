import Dimensions
import DiagonalGeometry
import RecoveryChart

/-! Recovery from evaluations of the actual wedge equations on projective point tuples.
The diagonal fiber supplies both the coefficient line and the full-rank matrix witness. -/

namespace Eigencompatibility.EigenpointRecovery
noncomputable section
open scoped BigOperators Classical LinearAlgebra.Projectivization
open MvPolynomial Dimensions DiagonalGeometry RecoveryChart
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι]

/-- Single-mode coefficients modulo radial fields, represented by their wedge equations. -/
abbrev Block (ι : Type*) [Fintype ι] (k : ℕ) :=
  ↥(LinearMap.range (wedgeField (K := ℂ) (ι := ι) k))

def diagonalBlock (d : ℕ) : Block ι (d+1) :=
  (wedgeField (d+1)).rangeRestrict (fun i => ⟨X i ^ (d+1), isHomogeneous_X_pow i _⟩)

omit [Fintype ι] in
theorem wedge_apply {k : ℕ} (F : Fields ℂ ι k) (i j : ι) :
    wedgeField k F i j = X i * (F j : MvPolynomial ι ℂ) - X j * (F i : MvPolynomial ι ℂ) := rfl

private theorem diagonal_apply (d : ℕ) (i j : ι) :
    (diagonalBlock d).val i j = (X i : MvPolynomial ι ℂ) * X j ^ (d+1) - X j * X i ^ (d+1) := rfl

def vanishesAt {k : ℕ} (w : Block ι k) (x : ι → ℂ) : Prop :=
  ∀ i j, eval x (w.val i j) = 0

omit [Fintype ι] in
theorem eval_smul_of_homogeneous {p : MvPolynomial ι ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) :
    eval (s • x) p = s ^ k * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp he)
  change (∑ i ∈ e.support, e i) = k at hdeg
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem vanishesAt_smul_iff {k : ℕ} (w : Block ι k) (s : ℂ) (hs : s ≠ 0)
    (x : ι → ℂ) : vanishesAt w (s • x) ↔ vanishesAt w x := by
  obtain ⟨F, hF⟩ := w.property
  have scale (i j : ι) : eval (s • x) (w.val i j) =
      s ^ (k+1) * eval x (w.val i j) := by
    rw [← hF, wedge_apply]
    simp only [map_sub, map_mul, eval_X,
      Pi.smul_apply, smul_eq_mul, eval_smul_of_homogeneous (F j).property,
      eval_smul_of_homogeneous (F i).property, pow_succ]
    ring
  unfold vanishesAt
  simp only [scale, mul_eq_zero, pow_ne_zero _ hs, false_or]

/-- The unordered projective zero set of one coefficient block. -/
def eigenpoints {k : ℕ} (w : Block ι k) : Set (ℙ ℂ (ι → ℂ)) :=
  {p | vanishesAt w p.rep}

theorem mk_mem_eigenpoints {k : ℕ} (w : Block ι k) (x : ι → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ eigenpoints w ↔ vanishesAt w x := by
  obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  change vanishesAt w (Projectivization.mk ℂ x hx).rep ↔ _
  rw [← hs]
  exact vanishesAt_smul_iff w (s : ℂ) s.ne_zero x

theorem diagonal_vanishes_iff (d : ℕ) (x : ι → ℂ) :
    vanishesAt (diagonalBlock d) x ↔ diagonalEigenvector d x := by
  unfold vanishesAt diagonalEigenvector
  simp only [diagonal_apply, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]

theorem diagonal_eigenpoints_finite (d : ℕ) (hd : 0 < d) :
    (eigenpoints (diagonalBlock (ι := ι) d)).Finite := by
  let G := {y : ι → ↥(rootGrid (K := ℂ) d) // (fun i => (y i : ℂ)) ≠ 0}
  let proj (y : G) := Projectivization.mk ℂ (fun i => (y.val i : ℂ)) y.property
  apply (Set.finite_range proj).subset
  intro p hp
  obtain ⟨j,hj⟩ : ∃ j, p.rep j ≠ 0 := by
    by_contra! h
    exact p.rep_nonzero (funext h)
  obtain ⟨y,hy,hgrid,hxy⟩ := normalize_to_grid d hd p.rep j hj
    ((diagonal_vanishes_iff d _).mp hp)
  have hne : y ≠ 0 := by
    intro hz
    simp [hz] at hy
  refine ⟨⟨fun i => ⟨y i,hgrid i⟩,hne⟩,?_⟩
  rw [← p.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,hxy.symm⟩).symm

/-- Each diagonal projective point has exactly `d` nonzero grid representatives.
Thus the count uses distinct projective points, even in charts with zero coordinates. -/
theorem diagonal_eigenpoints_card (d : ℕ) (hd : 0 < d) :
    Nat.card ↥(eigenpoints (diagonalBlock (ι := ι) d)) =
      ((d+1)^(Fintype.card ι) - 1) / d := by
  classical
  let P := ↥(eigenpoints (diagonalBlock (ι := ι) d))
  letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
  let grid := rootGrid (K := ℂ) d
  let zeroVec : ι → ↥grid := fun _ => ⟨0,rootGrid_zero d⟩
  let G := {v : ι → ↥grid // v ≠ zeroVec}
  let roots := Polynomial.nthRootsFinset d (1 : ℂ)
  have hpivot (p : P) : ∃ i, p.val.rep i ≠ 0 := by
    by_contra! h
    exact p.val.rep_nonzero (funext h)
  choose pivot hne using hpivot
  choose y hy hgrid hrep using fun p : P => normalize_to_grid d hd p.val.rep (pivot p) (hne p)
    ((diagonal_vanishes_iff d _).mp p.property)
  have hroot (c : ↥roots) : (c : ℂ)^d = 1 := (Polynomial.mem_nthRootsFinset hd 1).mp c.property
  have hunit (c : ↥roots) : (c : ℂ) ≠ 0 :=
    Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero c.property
  let vec (q : P × ↥roots) (i : ι) : ↥grid := ⟨q.2.val * y q.1 i, by
    apply (grid_coordinate_iff d hd _).mpr
    rcases (grid_coordinate_iff d hd _).mp (hgrid q.1 i) with h | h
    · exact Or.inl (by rw [h,mul_zero])
    · exact Or.inr (by rw [mul_pow,hroot,h,mul_one])⟩
  have atPivot (q : P × ↥roots) : ((vec q (pivot q.1)) : ℂ) = q.2.val :=
    by change q.2.val * y q.1 (pivot q.1) = _; rw [hy,mul_one]
  let toGrid (q : P × ↥roots) : G := ⟨vec q,fun h => hunit q.2 <|
    (atPivot q).symm.trans (congrArg Subtype.val (congrFun h (pivot q.1)))⟩
  have vec_ne (v : G) : (fun i => (v.val i : ℂ)) ≠ 0 := by
    intro h
    exact v.property (funext fun i => Subtype.ext (congrFun h i))
  let proj (v : G) : P := ⟨Projectivization.mk ℂ _ (vec_ne v),
    (mk_mem_eigenpoints _ _ _).mpr ((diagonal_vanishes_iff d _).mpr
      (grid_is_eigenvector d hd _ (fun i => (v.val i).property)))⟩
  have chosen (p : P) : y p ≠ 0 := fun h => zero_ne_one <| (congrFun h (pivot p)).symm.trans (hy p)
  have mk_y (p : P) : Projectivization.mk ℂ (y p) (chosen p) = p.val := by
    rw [← p.val.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,(hrep p).symm⟩).symm
  have proj_vec (q : P × ↥roots) : proj (toGrid q) = q.1 := by
    apply Subtype.ext
    rw [← mk_y q.1]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨q.2.val,rfl⟩
  have bij : Function.Bijective toGrid := by
    constructor
    · rintro ⟨p,c⟩ ⟨q,b⟩ h
      have he := (proj_vec (p,c)).symm.trans ((congrArg proj h).trans (proj_vec (q,b)))
      change p = q at he
      subst q
      have hv := congrArg (fun v : G => ((v.val (pivot p)) : ℂ)) h
      exact Prod.ext rfl (Subtype.ext ((atPivot (p,c)).symm.trans (hv.trans (atPivot (p,b)))))
    · intro v
      let p := proj v
      obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ (vec_ne v) (chosen p)).mp (mk_y p).symm
      have hcval : (c : ℂ) = (v.val (pivot p) : ℂ) := by
        simpa only [Units.smul_def,Pi.smul_apply,smul_eq_mul,hy,mul_one] using congrFun hc (pivot p)
      have hcgrid := (grid_coordinate_iff d hd _).mp (v.val (pivot p)).property
      rw [← hcval] at hcgrid
      let b : ↥roots := ⟨c.val,(Polynomial.mem_nthRootsFinset hd 1).mpr (hcgrid.resolve_left c.ne_zero)⟩
      exact ⟨(p,b),Subtype.ext (funext fun i => Subtype.ext (congrFun hc i))⟩
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have hc := Fintype.card_congr (Equiv.ofBijective toGrid bij)
  have hG : Fintype.card G = (d+1)^Fintype.card ι - 1 := by
    simp [G, Fintype.card_fun,grid,rootGrid_card hz]
  rw [Fintype.card_prod,hG,Fintype.card_coe,hz.card_nthRootsFinset] at hc
  change Nat.card P = _
  rw [Nat.card_eq_fintype_card,← hc,Nat.mul_div_cancel _ hd]

/-- The full kernel of evaluation at the distinct diagonal projective points is a single
coefficient line. Grid vectors representing the same point impose the same condition. -/
theorem diagonal_kernel_iff [Nontrivial ι] (d : ℕ) (hd : 0 < d) (w : Block ι (d+1)) :
    eigenpoints (diagonalBlock d) ⊆ eigenpoints w ↔ ∃ c : ℂ, w = c • diagonalBlock d := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := w.property
    have hv (x : ι → ℂ) (hx : ∀ i, x i ∈ rootGrid d) (i j : ι) :
        x i * eval x (F j : MvPolynomial ι ℂ) = x j * eval x (F i : MvPolynomial ι ℂ) := by
      by_cases hz : x = 0
      · simp [hz]
      have hg := (mk_mem_eigenpoints w x hz).mp <| h <|
        (mk_mem_eigenpoints _ x hz).mpr <| (diagonal_vanishes_iff d x).mpr <|
          grid_is_eigenvector d hd x hx
      have he := hg i j
      rw [← hF,wedge_apply] at he
      simpa only [map_sub,map_mul,eval_X,sub_eq_zero] using he
    obtain ⟨c,p,_,hc⟩ := diagonal_grid_reconstruction_complex d hd
      (fun i => (F i : MvPolynomial ι ℂ)) (fun i => (F i).property) hv
    refine ⟨c,Subtype.ext ?_⟩
    rw [← hF]
    funext i j
    simp only [wedge_apply,Submodule.coe_smul,Pi.smul_apply,diagonal_apply,
      hc i,hc j,smul_eq_C_mul]
    ring
  · rintro ⟨c,rfl⟩ p hp i j
    change eval p.rep (c • ((diagonalBlock d : Block ι (d+1)).val i j)) = 0
    rw [smul_eq_C_mul,map_mul,eval_C,hp i j,mul_zero]

theorem diagonalBlock_ne_zero [Nontrivial ι] (d : ℕ) (hd : 0 < d) :
    diagonalBlock (ι := ι) d ≠ 0 := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let x (i : ι) : ℂ := if i = a then 1 else 2
  intro h
  have he := congrArg (fun w : Block ι (d+1) => eval x (w.val a b)) h
  simp only [diagonal_apply,Submodule.coe_zero,Pi.zero_apply,map_zero,map_sub,map_mul,
    map_pow,eval_X,x,ite_true,if_neg hab.symm,one_pow,one_mul,mul_one,sub_eq_zero,pow_succ] at he
  have hgt : 1 < (2 : ℕ)^d := Nat.one_lt_pow (by omega) (by decide)
  have hne : (2 : ℂ)^d ≠ 1 := by exact_mod_cast hgt.ne'
  apply hne
  linear_combination he / 2

variable {J c : Type*} [Fintype J] [Fintype c] {k : ℕ}

/-- A normalization row followed by all pairwise wedge evaluations. Variables index
coordinates of the point representatives, so the entries are actual polynomials. -/
def pointMatrix (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ) :
    Matrix (Option (J × ι × ι)) c (MvPolynomial (J × ι) ℂ)
  | none, l => C (ell (b l))
  | some (j,i,t), l => rename (Prod.mk j) ((b l).val i t)

def observe (ell : Block ι k →ₗ[ℂ] ℂ) (x : J × ι → ℂ) :
    Block ι k →ₗ[ℂ] (Option (J × ι × ι) → ℂ) :=
  LinearMap.pi fun
    | none => ell
    | some (j,i,t) =>
      ((aeval (fun a => x (j,a)) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toLinearMap).comp
        (((LinearMap.proj t).comp (LinearMap.proj i)).comp (LinearMap.range (wedgeField k)).subtype)

omit [Fintype J] in
theorem pointMatrix_apply (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (x : J × ι → ℂ) (w : Block ι k) :
    (evalMatrix (pointMatrix b ell) x).mulVec (b.equivFun w) = observe ell x w := by
  have entry (r : Option (J × ι × ι)) (l : c) :
      eval x (pointMatrix b ell r l) = observe ell x (b l) r := by
    rcases r with _ | ⟨j,i,t⟩
    · exact eval_C _
    · exact eval_rename (Prod.mk j) x _
  funext r
  have hsum := congrArg (fun z => observe ell x z r) (b.sum_equivFun w)
  simpa only [evalMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, entry,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hsum

private theorem compression_of_injective {r : Type*} [Fintype r] (A : Matrix r c ℂ)
    (hA : Function.Injective A.mulVec) : ∃ B : Matrix c r ℂ, B * A = 1 := by
  classical
  obtain ⟨g,hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨LinearMap.toMatrix' g,?_⟩
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
    using congrArg LinearMap.toMatrix' hg

/-- A left inverse at any collection of representatives covering the diagonal fiber. -/
theorem diagonal_left_inverse [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (b : Basis c ℂ (Block ι (d+1))) (x : J × ι → ℂ)
    (hcover : ∀ p ∈ eigenpoints (diagonalBlock (ι := ι) d), ∃ j : J,
      ∃ u : ℂˣ, p.rep = (u : ℂ) • (fun i => x (j,i))) :
    ∃ (ell : Block ι (d+1) →ₗ[ℂ] ℂ) (B : Matrix c (Option (J × ι × ι)) ℂ),
      ell (diagonalBlock d) ≠ 0 ∧ B * evalMatrix (pointMatrix b ell) x = 1 := by
  classical
  obtain ⟨ell,hell⟩ : ∃ ell : Module.Dual ℂ (Block ι (d+1)), ell (diagonalBlock d) ≠ 0 := by
    by_contra! hall
    apply diagonalBlock_ne_zero (ι := ι) d hd
    apply b.equivFun.injective
    rw [b.equivFun.map_zero]
    funext l
    exact hall (b.coord l)
  have hinj : Function.Injective (observe ell x) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hsub : eigenpoints (diagonalBlock d) ⊆ eigenpoints w := by
      intro p hp
      obtain ⟨j,u,hu⟩ := hcover p hp
      change vanishesAt w p.rep
      rw [hu,vanishesAt_smul_iff _ _ u.ne_zero]
      exact fun i t => congrFun hw (some (j,i,t))
    obtain ⟨a,rfl⟩ := (diagonal_kernel_iff d hd w).mp hsub
    have hz : ell (a • diagonalBlock d) = 0 := congrFun hw none
    rw [map_smul,smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hell, zero_smul]
  have hi : Function.Injective (evalMatrix (pointMatrix b ell) x).mulVec := by
    intro u v h
    obtain ⟨w,rfl⟩ := b.equivFun.surjective u
    obtain ⟨z,rfl⟩ := b.equivFun.surjective v
    rw [pointMatrix_apply,pointMatrix_apply] at h
    exact congrArg b.equivFun (hinj h)
  obtain ⟨B,hB⟩ := compression_of_injective _ hi
  exact ⟨ell,B,hell,hB⟩

/-- The diagonal projective fiber supplies a nonvanishing polynomial denominator. -/
theorem diagonal_certificate [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (b : Basis c ℂ (Block ι (d+1))) :
    let P := ↥(eigenpoints (diagonalBlock (ι := ι) d))
    letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
    let x : P × ι → ℂ := fun u => u.1.val.rep u.2
    ∃ (ell : Block ι (d+1) →ₗ[ℂ] ℂ) (B : Matrix c (Option (P × ι × ι)) ℂ),
      ell (diagonalBlock d) ≠ 0 ∧
      eval x (recoveryDet B (pointMatrix b ell)) = 1 := by
  classical
  intro P x
  letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
  obtain ⟨ell,B,hell,hB⟩ := diagonal_left_inverse d hd b x (fun p hp =>
    ⟨⟨p,hp⟩,1,(one_smul ℂ p.rep).symm⟩)
  exact ⟨ell,B,hell,by rw [eval_recoveryDet,hB,Matrix.det_one]⟩

/-- For a normalized block, every ordering and every choice of point representatives
on which the determinant is nonzero gives its exact coordinates by the same inverse. -/
theorem recover_from_eigenpoints (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (B : Matrix c (Option (J × ι × ι)) ℂ) (x : J × ι → ℂ)
    (hx : eval x (recoveryDet B (pointMatrix b ell)) ≠ 0)
    (w : Block ι k) (hn : ell w = 1) (hw : ∀ j, vanishesAt w (fun i => x (j,i))) :
    recover B (pointMatrix b ell) x (fun r => if r.isNone then 1 else 0) = b.equivFun w := by
  apply recover_exact _ _ _ hx
  rw [pointMatrix_apply]
  funext r
  rcases r with _ | ⟨j,i,t⟩
  · exact hn
  · exact hw j i t

end
end Eigencompatibility.EigenpointRecovery

#print axioms Eigencompatibility.EigenpointRecovery.diagonal_eigenpoints_finite
#print axioms Eigencompatibility.EigenpointRecovery.diagonal_eigenpoints_card
#print axioms Eigencompatibility.EigenpointRecovery.diagonal_kernel_iff
#print axioms Eigencompatibility.EigenpointRecovery.diagonal_certificate
#print axioms Eigencompatibility.EigenpointRecovery.recover_from_eigenpoints
