import FiniteEigenalgebra

namespace Eigencompatibility.ProjectiveFiber
noncomputable section
open scoped BigOperators Classical LinearAlgebra.Projectivization
open MvPolynomial Dimensions EigenpointRecovery FiniteEigenalgebra
variable {ι s : Type*} [Fintype ι] [Fintype s]
local notation "R" => MvPolynomial ι ℂ

def value {k : ℕ} (F : Fields ℂ ι k) (x : ι → ℂ) (i : ι) := eval x (F i : R)

omit [Fintype ι] in
theorem value_smul {k : ℕ} (F : Fields ℂ ι k) (c : ℂ) (x : ι → ℂ) :
    value F (c • x) = c^k • value F x :=
  funext fun i => eval_smul_of_homogeneous (F i).property c x

def Fixed {k : ℕ} (F : Fields ℂ ι k) := {x : ι → ℂ // value F x = x}

def origin (d : ℕ) (F : Fields ℂ ι (d+1)) : Fixed F :=
  ⟨0,by simpa using value_smul F 0 (0 : ι → ℂ)⟩

def Points {k : ℕ} (F : Fields ℂ ι k) := ↥(eigenpoints ((wedgeField k).rangeRestrict F))

theorem fixed_equiv (d : ℕ) (G : s → Fields ℂ ι (d+1)) (a : s → ℂ)
    (x : Box ι d → ι → ℂ) (hx : ∀ j i, eval (x j) (equation d G a i) = 0)
    (hi : Function.Injective x) (he : Function.Bijective (evaluateFiber d G a x hx)) :
    ∃ e : Box ι d ≃ Fixed (fieldFamily d G a), ∀ j, (e j).val = x j := by
  let f (j : Box ι d) : Fixed (fieldFamily d G a) := ⟨x j,funext fun i =>
    sub_eq_zero.mp ((eval_equation d G a _ i).symm.trans (hx j i))⟩
  refine ⟨Equiv.ofBijective f ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩,fun _ => rfl⟩
  intro y
  have hy (_ : Unit) (i : ι) : eval y.val (equation d G a i) = 0 := by
    rw [eval_equation]
    exact sub_eq_zero.mpr (congrFun y.property i)
  let φ := (Pi.evalAlgHom ℂ (fun _ : Unit => ℂ) ()).comp (evaluateFiber d G a (fun _ => y.val) hy)
  let E := AlgEquiv.ofBijective (evaluateFiber d G a x hx) he
  obtain ⟨j,hj⟩ := (φ.comp E.symm.toAlgHom).eq_piEvalAlgHom
  refine ⟨j,Subtype.ext (funext fun i => ?_)⟩
  have h := DFunLike.congr_fun hj (E (residue d G a (X i)))
  change φ (E.symm (E (residue d G a (X i)))) = _ at h
  rw [E.symm_apply_apply] at h
  change eval y.val (X i) = eval (x j) (X i) at h
  simpa only [eval_X] using h.symm

theorem eigen_iff_proportional {k : ℕ} (F : Fields ℂ ι k) (x : ι → ℂ) (hx : x ≠ 0) :
    vanishesAt ((wedgeField k).rangeRestrict F) x ↔ ∃ c : ℂ, value F x = c • x := by
  have hw (i j : ι) : eval x (((wedgeField k).rangeRestrict F).val i j) =
      x i * value F x j - x j * value F x i := by
    change eval x (wedgeField k F i j) = _
    rw [wedge_apply,map_sub,map_mul,map_mul,eval_X,eval_X]; rfl
  constructor
  · intro h
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by by_contra! hh; exact hx (funext hh)
    refine ⟨value F x j / x j,funext fun i => ?_⟩
    have hh := sub_eq_zero.mp ((hw j i).symm.trans (h j i))
    change value F x i = _ * x i
    field_simp
    linear_combination hh
  · rintro ⟨c,he⟩ i j
    rw [hw,he]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

abbrev NonzeroFixed (d : ℕ) (F : Fields ℂ ι (d+1)) := {x : Fixed F // x ≠ origin d F}

omit [Fintype ι] in
private theorem val_ne {d : ℕ} {F : Fields ℂ ι (d+1)} (x : NonzeroFixed d F) : x.val.val ≠ 0 :=
  fun h => x.property (Subtype.ext h)

def toPoint {d : ℕ} {F : Fields ℂ ι (d+1)} (x : NonzeroFixed d F) : Points F :=
  ⟨Projectivization.mk ℂ x.val.val (val_ne x), (mk_mem_eigenpoints _ _ _).mpr <|
    (eigen_iff_proportional F _ (val_ne x)).mpr ⟨1,(x.val.property).trans (one_smul ℂ _).symm⟩⟩

theorem toPoint_surjective {d : ℕ} (hd : 0 < d) (F : Fields ℂ ι (d+1))
    (hb : ∀ x, value F x = 0 → x = 0) : Function.Surjective (toPoint (F := F)) := by
  intro p
  obtain ⟨c,hc⟩ := (eigen_iff_proportional F p.val.rep p.val.rep_nonzero).mp p.property
  have hc0 : c ≠ 0 := fun h => p.val.rep_nonzero (hb _ (hc.trans (by simp [h])))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hd
  have ht0 : t ≠ 0 := by
    intro h
    exact (inv_ne_zero hc0) (ht.symm.trans (by simp [h,hd.ne']))
  let y := t • p.val.rep
  have hy : value F y = y := by
    rw [value_smul,hc,smul_smul,pow_succ,ht]
    rw [show c⁻¹ * t * c = t by field_simp]
  have hne : y ≠ 0 := smul_ne_zero ht0 p.val.rep_nonzero
  refine ⟨⟨⟨y,hy⟩,fun h => hne (congrArg Subtype.val h)⟩,Subtype.ext ?_⟩
  rw [← p.val.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨t,rfl⟩

/-- Fixed-vector lifts of a projective point form one free orbit of the `d`-th
roots of unity. Basepoint-freeness ensures that every projective point lifts. -/
def orbitEquiv {d : ℕ} (hd : 0 < d) (F : Fields ℂ ι (d+1))
    (hb : ∀ x, value F x = 0 → x = 0) :
    Points F × ↥(Polynomial.nthRootsFinset d (1 : ℂ)) ≃ NonzeroFixed d F := by
  choose lift hl using toPoint_surjective hd F hb
  let μ := ↥(Polynomial.nthRootsFinset d (1 : ℂ))
  have hn (u : μ) : (u : ℂ) ≠ 0 := Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero u.property
  have hu (u : μ) : (u : ℂ)^d = 1 := (Polynomial.mem_nthRootsFinset hd 1).mp u.property
  let f (v : Points F × μ) : NonzeroFixed d F :=
    ⟨⟨v.2.val • (lift v.1).val.val,by rw [value_smul,(lift v.1).val.property,pow_succ,hu,one_mul]⟩,
      fun h => smul_ne_zero (hn v.2) (val_ne (lift v.1)) (congrArg Subtype.val h)⟩
  have proj (v : Points F × μ) : toPoint (f v) = v.1 := by
    rw [← hl v.1]
    apply Subtype.ext
    change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    have he : p = q := (proj _).symm.trans ((congrArg toPoint h).trans (proj _))
    subst q
    have hh := congrArg (fun z : NonzeroFixed d F => z.val.val) h
    exact Prod.ext rfl (Subtype.ext ((smul_left_injective ℂ (val_ne (lift p))) hh))
  · intro z
    let p := toPoint z
    have he := congrArg Subtype.val (hl p)
    obtain ⟨t,ht⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp he.symm
    change (t : ℂ) • (lift p).val.val = z.val.val at ht
    have hpow : (t : ℂ)^(d+1) = t := by
      apply smul_left_injective ℂ (val_ne (lift p))
      calc
        _ = value F ((t : ℂ) • (lift p).val.val) := by rw [value_smul,(lift p).val.property]
        _ = z.val.val := (congrArg (value F) ht).trans z.val.property
        _ = _ := ht.symm
    have hμ : (t : ℂ)^d = 1 := by
      apply mul_right_cancel₀ t.ne_zero
      simpa only [← pow_succ,one_mul] using hpow
    exact ⟨(p,⟨t.val,(Polynomial.mem_nthRootsFinset hd 1).mpr hμ⟩),
      Subtype.ext (Subtype.ext ht)⟩

theorem generic_projective_degree (d : ℕ) (hd : 0 < d) (G : s → Fields ℂ ι (d+1)) :
    ∃ f : MvPolynomial s ℂ, f ≠ 0 ∧ ∀ a, eval a f ≠ 0 →
      Finite (Points (fieldFamily d G a)) ∧
      Nat.card (Points (fieldFamily d G a)) = ((d+1)^(Fintype.card ι)-1)/d := by
  classical
  obtain ⟨p,hp,hb⟩ := generic_basepoint_free d G
  obtain ⟨q,hq,hs⟩ := generic_split_fixed_algebra d hd G 1 (by simp)
  have hp' : p ≠ 0 := by intro h; simp [h] at hp
  refine ⟨p*q,mul_ne_zero hp' hq,fun a ha => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at ha
  obtain ⟨x,hx,_,hi,he,_⟩ := hs a ha.2
  obtain ⟨e,_⟩ := fixed_equiv d G a x hx hi he
  let F := fieldFamily d G a
  letI : Fintype (Fixed F) := Fintype.ofEquiv _ e
  have free (y) (hy : value F y = 0) : y = 0 := hb a ha.1 y (congrFun hy)
  letI : Finite (Points F) := Finite.of_surjective _ (toPoint_surjective hd F free)
  letI : Fintype (Points F) := Fintype.ofFinite _
  have hc := Fintype.card_congr (orbitEquiv hd F free)
  have hfix : Fintype.card (Fixed F) = (d+1)^Fintype.card ι := by
    rw [← Fintype.card_congr e]; simp [Box]
  have hn : Fintype.card (NonzeroFixed d F) = (d+1)^Fintype.card ι - 1 := by
    simp [NonzeroFixed,hfix]
  rw [Fintype.card_prod,Fintype.card_coe,(Complex.isPrimitiveRoot_exp d hd.ne').card_nthRootsFinset,hn] at hc
  exact ⟨inferInstance,by change Nat.card (Points F) = _; rw [Nat.card_eq_fintype_card,← hc,Nat.mul_div_cancel _ hd]⟩

end
end Eigencompatibility.ProjectiveFiber

#print axioms Eigencompatibility.ProjectiveFiber.generic_projective_degree
