import HilbertCoordinates

/-! Equations for the power-basis affine chart of the Hilbert functor of points,
over an arbitrary commutative base ring. -/
namespace Eigencompatibility.HilbertCoordinates
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
variable {A ι : Type} [CommRing A] [Fintype ι] {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) A
local notation "Poly" => MvPolynomial ι A

def tau (t : ι → A) : Poly := ∑ i, t i • X i
def unitVector (j : Fin N) : Fin N → A := Pi.single j 1

/-- A finite free quotient with the specified power basis and multiplication
matrices. This describes ideals over arbitrary commutative base algebras. -/
def powerChartIdeal (I : Ideal Poly) (t : ι → A) (M : ι → Mat) :=
  ∃ b : Basis (Fin N) A (Poly ⧸ I), (∀ k, b k = Ideal.Quotient.mk I (tau t ^ k.val)) ∧
    ∀ i, Algebra.leftMulMatrix b (Ideal.Quotient.mk I (X i)) = M i

omit [Fintype ι] [NeZero N] in
private theorem matrixHom_ext (f g : Poly →ₐ[A] Mat) (h : ∀ i, f (X i) = g (X i)) : f = g := by
  apply AlgHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact (f.commutes a).trans (g.commutes a).symm
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,h]

omit [Fintype ι] [NeZero N] in
private theorem matrixHom_exists (M : ι → Mat) (hm : ∀ i j, M i * M j = M j * M i) :
    ∃ φ : Poly →ₐ[A] Mat, ∀ i, φ (X i) = M i := by
  let S := Algebra.adjoin A (Set.range M)
  letI : CommRing S := Algebra.adjoinCommRingOfComm A (fun _ ⟨i,hi⟩ _ ⟨j,hj⟩ =>
    hi ▸ hj ▸ hm i j)
  let m (i : ι) : S := ⟨M i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  exact ⟨S.val.comp (aeval m),fun i => congrArg Subtype.val (aeval_X m i)⟩

omit [NeZero N] in
private theorem power_image (φ : Poly →ₐ[A] Mat) (M : ι → Mat) (hX : ∀ i, φ (X i) = M i)
    (t : ι → A) (k : ℕ) : φ (tau t ^ k) = (∑ i, t i • M i)^k := by
  simp [tau,hX]

omit [Fintype ι] [NeZero N] in
private theorem basis_vector (I : Ideal Poly) (b : Basis (Fin N) A (Poly ⧸ I)) (k : Fin N) :
    b.equivFun (b k) = unitVector k := by
  funext i
  simp [Basis.equivFun_self,unitVector,Pi.single_apply,eq_comm]

private theorem quotient_chart (φ : Poly →ₐ[A] Mat) (M : ι → Mat) (hx : ∀ i, φ (X i) = M i)
    (t : ι → A) (hc : ∀ k : Fin N, ((∑ i, t i • M i)^k.val).mulVec (unitVector 0) = unitVector k) :
    powerChartIdeal (RingHom.ker φ.toRingHom) t M := by
  let I := RingHom.ker φ.toRingHom
  let q := Ideal.Quotient.mkₐ A I
  let ρ := Ideal.kerLiftAlg φ
  let e : (Poly ⧸ I) →ₗ[A] (Fin N → A) :=
    { toFun := fun z => (ρ z).mulVec (unitVector 0)
      map_add' := fun z w => by rw [map_add,Matrix.add_mulVec]
      map_smul' := fun a z => by rw [map_smul,Matrix.smul_mulVec_assoc]; rfl }
  have ep (j : Fin N) : e (q (tau t ^ j.val)) = unitVector j := by
    change (φ (tau t ^ j.val)).mulVec _ = _
    rw [power_image φ M hx,hc]
  have inj : Function.Injective e := by
    intro z w he
    apply Ideal.kerLiftAlg_injective φ
    ext i j
    have col (y : Poly ⧸ I) : (ρ y).mulVec (unitVector j) =
        (ρ (q (tau t ^ j.val))).mulVec (e y) := by
      rw [← ep j]
      change (ρ y).mulVec ((ρ (q _)).mulVec _) = (ρ (q _)).mulVec ((ρ y).mulVec _)
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← map_mul,← map_mul,mul_comm]
    have hh := congrFun ((col z).trans ((congrArg (fun v => (ρ (q (tau t ^ j.val))).mulVec v) he).trans (col w).symm)) i
    simpa only [unitVector,Matrix.mulVec_single_one,Matrix.transpose_apply] using hh
  have surj : Function.Surjective e := by
    intro z
    refine ⟨∑ k, z k • q (tau t ^ k.val),?_⟩
    simp only [map_sum,map_smul,ep,unitVector,← Pi.single_smul',smul_eq_mul,mul_one]
    exact Finset.univ_sum_single z
  let E := LinearEquiv.ofBijective e ⟨inj,surj⟩
  let b := (Pi.basisFun A (Fin N)).map E.symm
  have hb (k : Fin N) : b k = q (tau t ^ k.val) := by
    apply E.injective
    change E (E.symm (Pi.basisFun A (Fin N) k)) = _
    rw [E.apply_symm_apply,Pi.basisFun_apply]
    exact (ep k).symm
  have eb (z : Poly ⧸ I) : b.equivFun z = e z := by
    rw [show b = (Pi.basisFun A (Fin N)).map E.symm from rfl,Basis.map_equivFun,Pi.basisFun_equivFun]
    rfl
  refine ⟨b,hb,fun i => ?_⟩
  ext j k
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  change b.equivFun (q (X i) * b k) j = M i j k
  rw [eb,hb]
  change (ρ (q (X i) * q (tau t ^ k.val))).mulVec (unitVector 0) j = _
  rw [map_mul,← Matrix.mulVec_mulVec]
  change (φ (X i)).mulVec (e (q (tau t ^ k.val))) j = _
  rw [hx,ep,unitVector,Matrix.mulVec_single_one,Matrix.transpose_apply]

/-- Polynomial matrix equations present the power-basis Hilbert chart. For
each base ring, every solution is the coordinate tuple of a unique ideal. -/
theorem power_chart_equations (t : ι → A) (M : ι → Mat) :
    ((∀ i j, M i * M j = M j * M i) ∧
      ∀ k : Fin N, ((∑ i, t i • M i)^k.val).mulVec (unitVector 0) = unitVector k) ↔
      ∃! I : Ideal Poly, powerChartIdeal I t M := by
  constructor
  · rintro ⟨hm,hc⟩
    obtain ⟨φ,hX⟩ := matrixHom_exists M hm
    refine ⟨RingHom.ker φ.toRingHom,quotient_chart φ M hX t hc,?_⟩
    rintro I ⟨b,hb,hM⟩
    let ψ := (Algebra.leftMulMatrix b).comp (Ideal.Quotient.mkₐ A I)
    have eq := matrixHom_ext ψ φ (fun i => (hM i).trans (hX i).symm)
    ext p
    change p ∈ I ↔ φ p = 0
    rw [← eq]
    change p ∈ I ↔ Algebra.leftMulMatrix b (Ideal.Quotient.mk I p) = 0
    rw [map_eq_zero_iff _ (Algebra.leftMulMatrix_injective b),Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨I,⟨b,hb,hM⟩,_⟩
    let q := Ideal.Quotient.mkₐ A I
    let φ := (Algebra.leftMulMatrix b).comp q
    have hx (i : ι) : φ (X i) = M i := hM i
    have hb₀ : b 0 = 1 := by simpa using hb 0
    refine ⟨fun i j => ?_,fun k => ?_⟩
    · rw [← hx,← hx,← map_mul,← map_mul,mul_comm]
    · rw [← power_image φ M hx,← basis_vector I b 0,hb₀]
      change (Algebra.leftMulMatrix b (q (tau t ^ k.val))).mulVec (b.repr 1) = _
      rw [Algebra.leftMulMatrix_mulVec_repr,mul_one,← show b k = q (tau t ^ k.val) from hb k]
      exact basis_vector I b k

omit [NeZero N] in
/-- Over ℂ the coordinates in the tensor-image definition use this chart. -/
theorem complex_power_chart {I : Ideal (MvPolynomial ι ℂ)} (t : ι → ℂ) (h : Index ι N → ℂ) :
    IsHilbertPoint I t h ↔ powerChartIdeal I t (matrix h) := by
  have he : tau t = EigenpointScheme.form t := by simp [tau,EigenpointScheme.form,smul_eq_C_mul]
  simp only [powerChartIdeal,IsHilbertPoint,he]

end
end Eigencompatibility.HilbertCoordinates
