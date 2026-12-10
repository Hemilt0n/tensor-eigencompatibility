import EigenpointRecovery
import IncidenceProjection

namespace Eigencompatibility.EigenpointRecovery
noncomputable section
open scoped BigOperators Classical Topology LinearAlgebra.Projectivization
open Filter MvPolynomial Dimensions DiagonalGeometry RecoveryChart
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {s r : Type*} [Fintype s] [Fintype r]

/-- Projection of a nonsingular square system onto its parameters, retaining any
prescribed neighborhood of the witness (in particular a nonvanishing minor). -/
private theorem persist (F : (s → ℂ) × (r → ℂ) → (r → ℂ)) (z : r → ℂ)
    (hF : ContDiffAt ℂ 1 F (0,z)) (hz : F (0,z) = 0)
    (D : (r → ℂ) →L[ℂ] (r → ℂ))
    (hD : HasFDerivAt (fun w => F (0,w)) D z) (hsur : Function.Surjective D)
    {U : Set (r → ℂ)} (hU : U ∈ 𝓝 z) :
    ∀ᶠ a in 𝓝 (0 : s → ℂ), ∃ w ∈ U, F (a,w) = 0 := by
  let L := fderiv ℂ F (0,z)
  have hL : HasStrictFDerivAt F L (0,z) := hF.hasStrictFDerivAt le_rfl
  let inc := ContinuousLinearMap.inr ℂ (s → ℂ) (r → ℂ)
  have hpart : L.comp inc = D := (hL.hasFDerivAt.comp z inc.hasFDerivAt).unique hD
  let G (q : (s → ℂ) × (r → ℂ)) := (q.1,F q)
  have hG : HasStrictFDerivAt G ((ContinuousLinearMap.fst ℂ _ _).prod L) (0,z) :=
    hasStrictFDerivAt_fst.prodMk hL
  have hon : Function.Surjective ((ContinuousLinearMap.fst ℂ _ _).prod L) := by
    rintro ⟨a,y⟩
    obtain ⟨w,hw⟩ := hsur (y - L (a,0))
    refine ⟨(a,w),Prod.ext rfl ?_⟩
    change L (a,w) = y
    have hadd : (a,w) = (a,0) + (0,w) := by simp
    have h := DFunLike.congr_fun hpart w
    change L (0,w) = D w at h
    rw [hadd,map_add,h,hw,add_sub_cancel]
  have hmap := hG.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hon)
  have hgood : G '' {q | q.2 ∈ U} ∈ 𝓝 (G (0,z)) := by
    rw [← hmap]
    exact image_mem_map (continuous_snd.continuousAt hU)
  have hzero : G (0,z) = (0,0) := Prod.ext rfl hz
  rw [hzero] at hgood
  have ht : Tendsto (fun a : s → ℂ => (a,(0 : r → ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht hgood] with a ha
  obtain ⟨⟨b,w⟩,hw,he⟩ := ha
  have hb : b = a := congrArg Prod.fst he
  subst b
  exact ⟨w,hw,congrArg Prod.snd he⟩

/-- If the diagonal fiber of a polynomial system has coordinate equations
`zᵢ^(d+1) - lamᵢ zᵢ`, its simple solutions persist under arbitrary polynomial changes
in finitely many parameters, inside any prescribed neighborhood. -/
theorem diagonal_system_persists_in (d : ℕ) (F : r → MvPolynomial (s ⊕ r) ℂ)
    (z lam : r → ℂ) (hdiag : ∀ w i, eval (Sum.elim (0 : s → ℂ) w) (F i) =
      w i ^ (d+1) - lam i * w i)
    (hz : ∀ i, z i ^ (d+1) = lam i * z i)
    (hJ : ∀ i, ((d+1 : ℕ) : ℂ) * z i ^ d - lam i ≠ 0)
    {U : Set (r → ℂ)} (hU : U ∈ 𝓝 z) :
    ∀ᶠ a in 𝓝 (0 : s → ℂ), ∃ w : r → ℂ, w ∈ U ∧
      ∀ i, eval (Sum.elim a w) (F i) = 0 := by
  let Φ (q : (s → ℂ) × (r → ℂ)) (i : r) := eval (Sum.elim q.1 q.2) (F i)
  let k (i : r) := ((d+1 : ℕ) : ℂ) * z i ^ d - lam i
  let D := ContinuousLinearMap.pi fun i : r => k i • (ContinuousLinearMap.proj i :
    (r → ℂ) →L[ℂ] ℂ)
  have hΦ : ContDiffAt ℂ 1 Φ (0,z) := by
    apply contDiffAt_pi.mpr
    intro i
    have h : AnalyticAt ℂ (fun q : (s → ℂ) × (r → ℂ) => eval (Sum.elim q.1 q.2) (F i)) (0,z) := by
      apply AnalyticAt.aeval_mvPolynomial (p := F i)
      rintro (j | j)
      · exact ((ContinuousLinearMap.proj j : (s → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ (s → ℂ) (r → ℂ))).analyticAt _
      · exact ((ContinuousLinearMap.proj j : (r → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ (s → ℂ) (r → ℂ))).analyticAt _
    exact h.contDiffAt
  have hD : HasFDerivAt (fun w => Φ (0,w)) D z := by
    have he : (fun w => Φ (0,w)) = (fun (w : r → ℂ) i => w i ^ (d+1) - lam i * w i) :=
      funext fun w => funext (hdiag w)
    rw [he]
    apply hasFDerivAt_pi.mpr
    intro i
    have h := ((hasStrictDerivAt_pow (d+1) (z i)).sub
      ((hasStrictDerivAt_id (z i)).const_mul (lam i))).comp_hasStrictFDerivAt z
      (hasStrictFDerivAt_apply i z (𝕜 := ℂ))
    simpa only [id_eq,Nat.add_sub_cancel,mul_one,Function.comp_def,k] using h.hasFDerivAt
  have hs : Function.Surjective D := by
    intro y
    refine ⟨fun i => y i / k i,funext fun i => ?_⟩
    change k i * (y i / k i) = y i
    field_simp [show k i ≠ 0 from hJ i]
  have h0 : Φ (0,z) = 0 := funext fun i => (hdiag z i).trans (sub_eq_zero.mpr (hz i))
  filter_upwards [persist Φ z hΦ h0 D hD hs hU] with a ha
  obtain ⟨w,hw,he⟩ := ha
  exact ⟨w,hw,fun i => congrFun he i⟩

theorem diagonal_system_persists (d : ℕ) (F : r → MvPolynomial (s ⊕ r) ℂ)
    (z lam : r → ℂ) (hdiag : ∀ w i, eval (Sum.elim (0 : s → ℂ) w) (F i) =
      w i ^ (d+1) - lam i * w i)
    (hz : ∀ i, z i ^ (d+1) = lam i * z i)
    (hJ : ∀ i, ((d+1 : ℕ) : ℂ) * z i ^ d - lam i ≠ 0)
    (p : MvPolynomial r ℂ) (hp : eval z p ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : s → ℂ), ∃ w : r → ℂ, eval w p ≠ 0 ∧
      ∀ i, eval (Sum.elim a w) (F i) = 0 :=
  diagonal_system_persists_in d F z lam hdiag hz hJ (p.continuous_eval.continuousAt.eventually_ne hp)

variable {ι : Type*} [Fintype ι]

theorem simple_representative (d : ℕ) (hd : 0 < d) (x : ι → ℂ) (hx : x ≠ 0)
    (heigen : diagonalEigenvector d x) :
    ∃ lam : ℂ, (∀ i, x i ^ (d+1) = lam * x i) ∧
      ∀ i, ((d+1 : ℕ) : ℂ) * x i ^ d - lam ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨y,_,hy,he⟩ := normalize_to_grid d hd x j hj heigen
  let u := x j
  have hcoord (i : ι) : x i = u * y i := congrFun he i
  refine ⟨u^d,fun i => ?_,fun i => ?_⟩
  · have hpow : y i ^ (d+1) = y i := by
      rcases (grid_coordinate_iff d hd _).mp (hy i) with h | h
      · simp [h]
      · rw [pow_succ,h,one_mul]
    rw [hcoord,mul_pow,hpow,pow_succ]
    ring
  · rw [hcoord,mul_pow]
    have hn := mul_ne_zero (pow_ne_zero d hj) (simple_diagonal_chart_coordinate d hd _ (hy i))
    convert hn using 1
    ring

/-- The span condition uses the unordered projective zero set, including every
representative. A nonzero block is determined up to a single scalar. -/
def Recoverable {k : ℕ} (w : Block ι k) : Prop :=
  w ≠ 0 ∧ ∀ v : Block ι k, eigenpoints w ⊆ eigenpoints v → ∃ c : ℂ, v = c • w

private def diagonalField (d : ℕ) : Fields ℂ ι (d+1) :=
  fun i => ⟨X i ^ (d+1), isHomogeneous_X_pow i _⟩

/-- An affine family of actual homogeneous fields centered at the diagonal example. -/
def fieldFamily (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ) : Fields ℂ ι (d+1) :=
  diagonalField d + ∑ l, a l • G l

omit [Fintype ι] in
theorem eval_fieldFamily (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ)
    (y : ι → ℂ) (i : ι) :
    eval y ((fieldFamily d G a i : Hom ℂ ι (d+1)) : MvPolynomial ι ℂ) =
      y i^(d+1) + ∑ l, a l * eval y (G l i : MvPolynomial ι ℂ) := by
  let obs : Fields ℂ ι (d+1) →ₗ[ℂ] ℂ := ((aeval y : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toLinearMap.comp
    (homogeneousSubmodule ι ℂ (d+1)).subtype).comp (LinearMap.proj i)
  change obs (diagonalField d + ∑ l, a l • G l) = _
  rw [map_add,map_sum]
  have hobs (H : Fields ℂ ι (d+1)) : obs H = eval y (H i : MvPolynomial ι ℂ) := rfl
  simp only [hobs,diagonalField,map_pow,eval_X,Pi.smul_apply,Submodule.coe_smul,
    smul_eq_C_mul,map_mul,eval_C]

private theorem vanishesAt_of_proportional {k : ℕ} (F : Fields ℂ ι k) (x : ι → ℂ) (u : ℂ)
    (h : ∀ i, eval x (F i : MvPolynomial ι ℂ) = u * x i) :
    vanishesAt ((wedgeField k).rangeRestrict F) x := by
  intro i j
  change eval x (wedgeField k F i j) = 0
  rw [wedge_apply,map_sub,map_mul,map_mul,eval_X,eval_X,h,h]
  ring

private theorem inherits_vanishing {k : ℕ} {w v : Block ι k}
    (hs : eigenpoints w ⊆ eigenpoints v) (x : ι → ℂ) (hx : vanishesAt w x) :
    vanishesAt v x := by
  by_cases hz : x = 0
  · obtain ⟨F,hF⟩ := v.property
    subst x
    intro i j
    rw [← hF,wedge_apply]
    simp
  · exact (mk_mem_eigenpoints v x hz).mp (hs ((mk_mem_eigenpoints w x hz).mpr hx))

/-- Generic single-mode reconstruction, uniformly in every affine family through
the diagonal field, with a nonzero polynomial in the *coefficient parameters*. -/
theorem generic_field_recovery [Nontrivial ι] (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1)) :
    ∃ f : MvPolynomial s ℂ, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 →
      Recoverable ((wedgeField (d+1)).rangeRestrict (fieldFamily d G a)) := by
  classical
  let P := ↥(eigenpoints (diagonalBlock (ι := ι) d))
  letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
  let z : P × ι → ℂ := fun u => u.1.val.rep u.2
  choose lam hpow hsimple using fun p : P => simple_representative d hd p.val.rep
    p.val.rep_nonzero ((diagonal_vanishes_iff d _).mp p.property)
  letI : Module.Free ℂ (Block ι (d+1)) := Module.Free.of_divisionRing ℂ (Block ι (d+1))
  let b := Module.finBasis ℂ (Block ι (d+1))
  obtain ⟨ell,B,hell,hB⟩ := diagonal_certificate d hd b
  let p := recoveryDet B (pointMatrix (J := P) b ell)
  have hp : eval z p ≠ 0 := hB.trans_ne one_ne_zero
  let eqn (u : P × ι) : MvPolynomial (s ⊕ (P × ι)) ℂ :=
    X (.inr u) ^ (d+1) - C (lam u.1) * X (.inr u) +
      ∑ l : s, X (.inl l) * rename (fun i => Sum.inr (u.1,i)) (G l u.2 : MvPolynomial ι ℂ)
  have heval (a : s → ℂ) (w : P × ι → ℂ) (u : P × ι) :
      eval (Sum.elim a w) (eqn u) = w u ^ (d+1) - lam u.1 * w u +
        ∑ l, a l * eval (fun i => w (u.1,i)) (G l u.2 : MvPolynomial ι ℂ) := by
    simp only [eqn,map_add,map_sub,map_sum,map_mul,map_pow,eval_X,eval_C,eval_rename,
      Sum.elim_inr,Sum.elim_inl,Function.comp_def]
  have hlocal := diagonal_system_persists d eqn z (fun u => lam u.1)
    (fun w i => by rw [heval]; simp) (fun i => hpow i.1 i.2) (fun i => hsimple i.1 i.2) p hp
  let p' : MvPolynomial (s ⊕ (P × ι)) ℂ := rename Sum.inr p
  have heval' (a : s → ℂ) (w : P × ι → ℂ) : eval (Sum.elim a w) p' = eval w p :=
    eval_rename Sum.inr _ _
  obtain ⟨f,hf,hgen⟩ := IncidenceProjection.principal_open_of_neighborhood eqn p' 0 (by
    filter_upwards [hlocal] with a ha
    obtain ⟨w,hw,h⟩ := ha
    exact ⟨w,(heval' a w).trans_ne hw,h⟩)
  let Q := (wedgeField (K := ℂ) (ι := ι) (d+1)).rangeRestrict
  let g : MvPolynomial s ℂ := C (ell (diagonalBlock d)) + ∑ l, C (ell (Q (G l))) * X l
  have hg (a : s → ℂ) : eval a g = ell (Q (fieldFamily d G a)) := by
    simp only [g,fieldFamily,map_add,map_sum,map_mul,eval_C,eval_X,map_smul,smul_eq_mul,
      mul_comm]
    rfl
  have hg0 : g ≠ 0 := by
    intro h
    have hz := hg 0
    rw [h,map_zero] at hz
    exact hell (by simpa [fieldFamily, Q, diagonalField, diagonalBlock] using hz.symm)
  refine ⟨f*g,mul_ne_zero hf hg0,fun a ha => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha
  obtain ⟨w,hw,he⟩ := hgen a ha.1
  rw [heval'] at hw
  let W := Q (fieldFamily d G a)
  have hnorm : ell W ≠ 0 := (hg a).symm.trans_ne ha.2
  have hvan (j : P) : vanishesAt W (fun i => w (j,i)) := by
    apply vanishesAt_of_proportional _ _ (lam j)
    intro i
    have h := he (j,i)
    rw [heval] at h
    rw [eval_fieldFamily]
    linear_combination h
  change Recoverable W
  refine ⟨fun h => hnorm ((congrArg ell h).trans ell.map_zero),fun v hsub => ?_⟩
  let c := ell v / ell W
  refine ⟨c,?_⟩
  apply b.equivFun.injective
  apply evaluation_injective B (pointMatrix b ell) w hw
  rw [pointMatrix_apply,pointMatrix_apply]
  funext row
  rcases row with _ | ⟨j,i,t⟩
  · change ell v = ell (c • W)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hnorm]
  · change eval _ (v.val i t) = eval (fun i => w (j,i)) (c • W.val i t)
    rw [smul_eq_C_mul,map_mul,eval_C,hvan j i t,mul_zero]
    exact inherits_vanishing hsub _ (hvan j) i t

end
end Eigencompatibility.EigenpointRecovery

#print axioms Eigencompatibility.EigenpointRecovery.generic_field_recovery
