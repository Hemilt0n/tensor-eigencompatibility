import ConfigurationFamily

/-! Multiplication-matrix coordinates on the open Hilbert chart with basis
1,t,…,t^(N−1), where t is a separating linear form. -/
namespace Eigencompatibility.HilbertCoordinates
noncomputable section
open scoped Classical BigOperators
open MvPolynomial ConfigurationFamily EigenpointScheme ProjectiveFiber Dimensions
variable {ι : Type} [Fintype ι] {N : ℕ}

abbrev Index (ι : Type) (N : ℕ) := ι × Fin N × Fin N
def node (t : ι → ℂ) (x : Fin N × ι → ℂ) (j : Fin N) := eval (fun i => x (j,i)) (form t)
def V (t : ι → ℂ) (x : Fin N × ι → ℂ) := Matrix.vandermonde (node t x)
def matrix (h : Index ι N → ℂ) (i : ι) : Matrix (Fin N) (Fin N) ℂ := fun a b => h (i,a,b)

/-- Evaluation in the power basis intertwines multiplication by each Xᵢ
with the diagonal action of that coordinate at the points. -/
def Represents (t : ι → ℂ) (x : Fin N × ι → ℂ) (h : Index ι N → ℂ) :=
  ∀ i, V t x * matrix h i = Matrix.diagonal (fun j => x (j,i)) * V t x

theorem exists_unique (t : ι → ℂ) (x : Fin N × ι → ℂ) (hi : Function.Injective (node t x)) :
    ∃! h, Represents t x h := by
  let M := V t x
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  let h (u : Index ι N) := (M⁻¹ * (Matrix.diagonal (fun j => x (j,u.1)) * M)) u.2.1 u.2.2
  have hm (i : ι) : matrix h i = M⁻¹ * (Matrix.diagonal (fun j => x (j,i)) * M) := rfl
  refine ⟨h,fun i => ?_,fun g hg => ?_⟩
  · change M * matrix h i = _
    rw [hm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  · funext ⟨i,a,b⟩
    have he := congrArg (M⁻¹ * ·) (hg i)
    change M⁻¹ * (M * matrix g i) = M⁻¹ * (Matrix.diagonal _ * M) at he
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul,← hm] at he
    exact congrFun (congrFun he a) b

theorem represents_iff (t : ι → ℂ) (x : Fin N × ι → ℂ) (h : Index ι N → ℂ) :
    Represents t x h ↔ ∀ i j b,
      (∑ a : Fin N, node t x j ^ a.val * h (i,a,b)) = x (j,i) * node t x j ^ b.val := by
  constructor
  · intro hr i j b
    simpa [Matrix.mul_apply,Matrix.diagonal_apply,V,matrix,Matrix.vandermonde_apply,ite_mul]
      using congrFun (congrFun (hr i) j) b
  · intro hr i
    ext j b
    simpa [Matrix.mul_apply,Matrix.diagonal_apply,V,matrix,Matrix.vandermonde_apply,ite_mul]
      using hr i j b

theorem represents_of_perm (t : ι → ℂ) {x y : Fin N × ι → ℂ} {h : Index ι N → ℂ}
    (e : Equiv.Perm (Fin N)) (he : ∀ j i, x (j,i) = y (e j,i)) (hy : Represents t y h) :
    Represents t x h := by
  rw [represents_iff] at hy ⊢
  intro i j b
  simpa only [node,he] using hy i (e j) b

private theorem mul_coord {t : ι → ℂ} {x : Fin N × ι → ℂ} {h : Index ι N → ℂ}
    (hr : Represents t x h) (c : Fin N → ℂ) (i : ι) (j : Fin N) :
    (V t x).mulVec ((matrix h i).mulVec c) j = x (j,i) * (V t x).mulVec c j := by
  rw [Matrix.mulVec_mulVec,hr,← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]

/-- The multiplication matrices determine the entire vanishing ideal. -/
theorem ideal_eq_of_represents {t : ι → ℂ} {x y : Fin N × ι → ℂ} {h : Index ι N → ℂ}
    (hx : Represents t x h) (hy : Represents t y h)
    (hi : Function.Injective (node t x)) (hj : Function.Injective (node t y)) :
    vanishingIdeal (Set.range (Function.curry x)) = vanishingIdeal (Set.range (Function.curry y)) := by
  have common (p : MvPolynomial ι ℂ) : ∃ c : Fin N → ℂ,
      (∀ j, (V t x).mulVec c j = eval (fun i => x (j,i)) p) ∧
      (∀ j, (V t y).mulVec c j = eval (fun i => y (j,i)) p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      let c (k : Fin N) := if k.val = 0 then a else 0
      have he (z : Fin N × ι → ℂ) (j : Fin N) : (V t z).mulVec c j = a := by
        letI : NeZero N := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
        have hc : c = Pi.single 0 a := by
          funext k
          by_cases h : k = 0
          · subst k; simp [c]
          · have hn : k.val ≠ 0 := fun he => h (Fin.ext he)
            simp [c,hn,Pi.single_apply,h]
        rw [hc,Matrix.mulVec_single]
        simp [V,Matrix.vandermonde_apply]
      exact ⟨c,fun j => (he x j).trans (eval_C ..).symm,fun j => (he y j).trans (eval_C ..).symm⟩
    | add p q hp hq =>
      obtain ⟨c,hc,hc'⟩ := hp
      obtain ⟨b,hb,hb'⟩ := hq
      exact ⟨c+b,fun j => by simp [Matrix.mulVec_add,hc,hb],fun j => by simp [Matrix.mulVec_add,hc',hb']⟩
    | mul_X p i hp =>
      obtain ⟨c,hc,hc'⟩ := hp
      exact ⟨(matrix h i).mulVec c,fun j => by rw [mul_coord hx,hc,map_mul,eval_X,mul_comm],
        fun j => by rw [mul_coord hy,hc',map_mul,eval_X,mul_comm]⟩
  have hz (z : Fin N × ι → ℂ) (hinj : Function.Injective (node t z)) (p : MvPolynomial ι ℂ)
      (c : Fin N → ℂ) (he : ∀ j, (V t z).mulVec c j = eval (fun i => z (j,i)) p) :
      p ∈ vanishingIdeal (Set.range (Function.curry z)) ↔ c = 0 := by
    constructor
    · intro h
      apply Matrix.mulVec_injective_of_isUnit ((V t z).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)))
      rw [Matrix.mulVec_zero]
      exact funext fun j => (he j).trans (h _ (Set.mem_range_self j))
    · rintro rfl _ ⟨j,rfl⟩
      rw [Matrix.mulVec_zero] at he
      exact (he j).symm
  ext p
  obtain ⟨c,h₁,h₂⟩ := common p
  exact (hz x hi p c h₁).trans (hz y hj p c h₂).symm

/-- Evaluation identifies the actual quotient by the wedge ideal with functions
on the full configuration. Under this isomorphism the powers of t are the
columns of the invertible Vandermonde matrix. -/
theorem power_basis_chart {k : ℕ} {F : Fields ℂ ι k} {l t : ι → ℂ} {x : Fin N × ι → ℂ}
    (hen : Enumerates F l x) (hr : IsReduced (ChartRing l F)) (hi : Function.Injective (node t x)) :
    ∃ E : ChartRing l F ≃ₐ[ℂ] (Fin N → ℂ),
      (∀ p j, E (chartQuot l F p) j = eval (fun i => x (j,i)) p) ∧
      (∀ b : Fin N, E (chartQuot l F (form t ^ b.val)) = fun j => (V t x) j b) ∧
      (V t x).det ≠ 0 := by
  let ev : MvPolynomial ι ℂ →ₐ[ℂ] (Fin N → ℂ) := Pi.algHom ℂ _ (fun j => aeval (fun i => x (j,i)))
  have hk : chartIdeal l F = RingHom.ker ev.toRingHom := by
    rw [ideal_of_enumerates hen hr]
    ext p
    change (∀ y ∈ Set.range (Function.curry x), eval y p = 0) ↔ ev p = 0
    constructor
    · intro h
      exact funext fun j => h _ (Set.mem_range_self j)
    · rintro h _ ⟨j,rfl⟩
      exact congrFun h j
  have hs : Function.Surjective ev := by
    intro z
    obtain ⟨p,hp⟩ := EigenpointRecovery.interpolate_values (Function.curry x)
      (fun j r he => hi (congrArg (fun y => eval y (form t)) he)) z
    exact ⟨p,funext hp⟩
  let E := (Ideal.quotientEquivAlgOfEq ℂ hk).trans (Ideal.quotientKerAlgEquivOfSurjective hs)
  refine ⟨E,fun p j => rfl,fun b => funext fun j => ?_,Matrix.det_vandermonde_ne_zero_iff.mpr hi⟩
  exact map_pow (eval (fun i => x (j,i))) (form t) b.val

/-- The standard coordinates of a finite quotient in a monomial-basis chart
are the matrices of its coordinate multiplication operators in that basis. -/
def IsHilbertPoint (I : Ideal (MvPolynomial ι ℂ)) (t : ι → ℂ) (h : Index ι N → ℂ) :=
  ∃ b : Basis (Fin N) ℂ (MvPolynomial ι ℂ ⧸ I),
    (∀ k, b k = Ideal.Quotient.mk I (form t ^ k.val)) ∧
    (∀ i, Algebra.leftMulMatrix b (Ideal.Quotient.mk I (X i)) = matrix h i)

/-- Eliminate the point labels from the incidence equations: the matrix tuple
is exactly the Hilbert-chart coordinate vector of the actual wedge ideal. -/
theorem represents_iff_hilbertPoint {k : ℕ} {F : Fields ℂ ι k} {l t : ι → ℂ} {x : Fin N × ι → ℂ}
    (hen : Enumerates F l x) (hr : IsReduced (ChartRing l F)) (hi : Function.Injective (node t x))
    (h : Index ι N → ℂ) : Represents t x h ↔ IsHilbertPoint (chartIdeal l F) t h := by
  classical
  obtain ⟨E,hev,hpow,hd⟩ := power_basis_chart hen hr hi
  let M := V t x
  let q := chartQuot l F
  have hqp (b : Fin N) : E (q (form t ^ b.val)) = fun j => M j b := hpow b
  have oneBasis : ∃ b : Basis (Fin N) ℂ (ChartRing l F), ∀ k : Fin N, b k = q (form t ^ k.val) := by
    have hu := isUnit_iff_ne_zero.mpr hd
    let V' := LinearEquiv.ofBijective M.mulVecLin
      ⟨Matrix.mulVec_injective_of_isUnit (M.isUnit_iff_isUnit_det.mpr hu),
       fun z => ⟨M⁻¹.mulVec z,by
         change M.mulVec (M⁻¹.mulVec z) = z
         rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]⟩⟩
    let b := (Pi.basisFun ℂ (Fin N)).map (V'.trans E.toLinearEquiv.symm)
    refine ⟨b,fun k => E.injective ?_⟩
    change E (E.symm (M.mulVec (Pi.basisFun ℂ (Fin N) k))) = _
    rw [E.apply_symm_apply,Pi.basisFun_apply,Matrix.mulVec_single_one,hpow]
    rfl
  have coordinates (b : Basis (Fin N) ℂ (ChartRing l F)) (hb : ∀ k : Fin N, b k = q (form t ^ k.val))
      (p : ChartRing l F) : M.mulVec (b.equivFun p) = E p := by
    funext j
    calc
      _ = E (∑ k, b.equivFun p k • b k) j := by
        simp only [Matrix.mulVec,dotProduct,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hb,hqp]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = E p j := by rw [b.sum_equivFun]
  let data (b : Basis (Fin N) ℂ (ChartRing l F)) (u : Index ι N) :=
    Algebra.leftMulMatrix b (q (X u.1)) u.2.1 u.2.2
  have actual (b : Basis (Fin N) ℂ (ChartRing l F)) (hb : ∀ k : Fin N, b k = q (form t ^ k.val)) :
      Represents t x (data b) := by
    rw [represents_iff]
    intro i j k
    have he := congrFun (coordinates b hb (q (X i) * b k)) j
    simp only [data,Algebra.leftMulMatrix_eq_repr_mul]
    change M.mulVec (b.equivFun (q (X i) * b k)) j = _
    rw [he,map_mul,Pi.mul_apply,hb,hqp,show E (q (X i)) j = _ from hev (X i) j,eval_X]
    rfl
  constructor
  · intro hh
    obtain ⟨b,hb⟩ := oneBasis
    have he := (exists_unique t x hi).unique (actual b hb) hh
    refine ⟨b,hb,fun i => ?_⟩
    ext j k
    exact congrFun he (i,j,k)
  · rintro ⟨b,hb,hm⟩
    have he : data b = h := funext fun ⟨i,j,k⟩ => congrFun (congrFun (hm i) j) k
    exact he ▸ actual b hb

end
end Eigencompatibility.HilbertCoordinates
