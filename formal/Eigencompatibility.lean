import Mathlib

/-! Algebraic proof obligations for the dimension manuscript v0.6.
The general model below does not assert that the geometric configuration
variety has already been formalized. -/

open scoped BigOperators
namespace Eigencompatibility
noncomputable section

section Balanced

variable {K P W H : Type*} [Field K] [CharZero K]
variable [AddCommGroup P] [Module K P]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup H] [Module K H]

/-- The tail parametrizes all zero-sum families with d+1 modes. -/
def balance (d : ℕ) (g : Fin d → W) : Fin (d+1) → W :=
  Fin.cases (-∑ i, g i) g

@[simp] theorem balance_zero (d : ℕ) (g : Fin d → W) :
    balance d g 0 = -∑ i, g i := by
  rfl

@[simp] theorem balance_succ (d : ℕ) (g : Fin d → W) (i : Fin d) :
    balance d g i.succ = g i := by
  rfl

theorem sum_balance (d : ℕ) (g : Fin d → W) :
    (∑ j, balance d g j) = 0 := by
  rw [Fin.sum_univ_succ]
  simp

theorem balance_add (d : ℕ) (g h : Fin d → W) (i : Fin (d+1)) :
    balance d (g+h) i = balance d g i + balance d h i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Finset.sum_add_distrib, add_comm]
  · simp

theorem balance_smul (d : ℕ) (c : K) (g : Fin d → W) (i : Fin (d+1)) :
    balance d (c • g) i = c • balance d g i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Finset.smul_sum]
  · simp

theorem balance_surjective (d : ℕ) (g : Fin (d+1) → W)
    (hg : ∑ j, g j = 0) :
    balance d (fun i => g i.succ) = g := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Fin.sum_univ_succ] at hg
    simp only [balance_zero]
    exact (eq_neg_of_add_eq_zero_left hg).symm
  · simp

/-- Model for the wedge-equation image:
U is the gradient followed by the radial quotient; I is the injection
of tangential fields into that quotient. -/
def coupled (d : ℕ) (U : P →ₗ[K] H) (I : W →ₗ[K] H) :
    (P × (Fin d → W)) →ₗ[K] (Fin (d+1) → H) where
  toFun z j := U z.1 + I (balance d z.2 j)
  map_add' a b := by
    funext j
    change U (a.1 + b.1) + I (balance d (a.2 + b.2) j) =
      (U a.1 + I (balance d a.2 j)) + (U b.1 + I (balance d b.2 j))
    rw [map_add, balance_add, map_add]
    abel
  map_smul' c a := by
    funext j
    change U (c • a.1) + I (balance d (c • a.2) j) =
      c • (U a.1 + I (balance d a.2 j))
    rw [map_smul, balance_smul, map_smul, smul_add]

theorem sum_coupled (d : ℕ) (U : P →ₗ[K] H) (I : W →ₗ[K] H)
    (z : P × (Fin d → W)) :
    (∑ j, coupled d U I z j) = ((d+1 : ℕ) : K) • U z.1 := by
  change (∑ j : Fin (d+1), (U z.1 + I (balance d z.2 j))) = _
  have hzero : (∑ j : Fin (d+1), I (balance d z.2 j)) = 0 := by
    rw [← map_sum, sum_balance, map_zero]
  rw [Finset.sum_add_distrib, hzero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- The kernel of the parametrization is exactly the radial-gradient
kernel in the mean component. No directness assumption on the two
images inside H is needed. -/
theorem coupled_eq_zero_iff (d : ℕ) (U : P →ₗ[K] H) (I : W →ₗ[K] H)
    (hI : Function.Injective I) (z : P × (Fin d → W)) :
    coupled d U I z = 0 ↔ U z.1 = 0 ∧ z.2 = 0 := by
  constructor
  · intro hz
    have hs := sum_coupled d U I z
    rw [hz] at hs
    have hm : ((d+1 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    have hs' : ((d+1 : ℕ) : K) • U z.1 = 0 := by
      simpa only [Pi.zero_apply, Finset.sum_const_zero] using hs.symm
    have hU : U z.1 = 0 := (smul_eq_zero.mp hs').resolve_left hm
    refine ⟨hU, ?_⟩
    funext i
    have hi := congrFun hz i.succ
    change U z.1 + I (balance d z.2 i.succ) = 0 at hi
    have hi' : I (z.2 i) = I 0 := by simpa [hU] using hi
    exact hI hi'
  · rintro ⟨hU,hg⟩
    funext j
    change U z.1 + I (balance d z.2 j) = 0
    rw [hU,hg]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp

def coupledKerEquiv (d : ℕ) (U : P →ₗ[K] H) (I : W →ₗ[K] H)
    (hI : Function.Injective I) :
    ↥(LinearMap.ker (coupled d U I)) ≃ₗ[K] ↥(LinearMap.ker U) where
  toFun z := ⟨z.1.1, ((coupled_eq_zero_iff d U I hI z.1).mp z.2).1⟩
  invFun p := ⟨(p.1,0), (coupled_eq_zero_iff d U I hI (p.1,0)).mpr ⟨p.2,rfl⟩⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (((coupled_eq_zero_iff d U I hI z.1).mp z.2).2).symm
  right_inv p := by rfl
  map_add' a b := by rfl
  map_smul' c a := by rfl

/-- The dimension identity in the radial quotient, with the actual
gradient-kernel dimension left explicit. -/
theorem coupled_rank_add_kernel (d : ℕ) (U : P →ₗ[K] H)
    (I : W →ₗ[K] H) (hI : Function.Injective I)
    [FiniteDimensional K P] [FiniteDimensional K W] :
    Module.finrank K (LinearMap.range (coupled d U I)) +
      Module.finrank K (LinearMap.ker U) =
      Module.finrank K P + d * Module.finrank K W := by
  have he := (coupledKerEquiv d U I hI).finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker (coupled d U I)
  rw [he, Module.finrank_prod, Module.finrank_pi_fintype] at hr
  simpa using hr

/-- Explicit synthesis from normalized partially symmetric column lifts.
The hypotheses are the polynomial/tensor identification obligations:
each lift contributes a delta column minus its mean. -/
theorem realize_balanced
    {A : Type*} [AddCommGroup A] [Module K A]
    (d : ℕ) (U : P →ₗ[K] H) (I : W →ₗ[K] H)
    (L : A →ₗ[K] (Fin (d+1) → H))
    (S : P → A) (B : Fin (d+1) → W → A)
    (hS : ∀ p j, L (S p) j = U p)
    (hB : ∀ i g j, L (B i g) j =
      (if i = j then I g else 0) - (((d+1 : ℕ) : K)⁻¹) • I g)
    (z : P × (Fin d → W)) :
    L (S z.1 + ∑ i : Fin (d+1), B i (balance d z.2 i)) =
      coupled d U I z := by
  classical
  funext j
  rw [map_add, map_sum]
  simp only [Pi.add_apply, Finset.sum_apply, hS, hB, Finset.sum_sub_distrib]
  have hs : (∑ i : Fin (d+1), (((d+1 : ℕ) : K)⁻¹) • I (balance d z.2 i)) = 0 := by
    rw [← Finset.smul_sum, ← map_sum, sum_balance, map_zero, smul_zero]
  rw [hs, sub_zero]
  simp [coupled]

/-- The common-kernel dimension formula follows by rank-nullity once
the actual joint map is identified with the image above. -/
theorem common_kernel_reduction
    {A : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [FiniteDimensional K P] [FiniteDimensional K W]
    (d : ℕ) (U : P →ₗ[K] H) (I : W →ₗ[K] H)
    (hI : Function.Injective I)
    (L : A →ₗ[K] (Fin (d+1) → H))
    (hRange : LinearMap.range L = LinearMap.range (coupled d U I)) :
    Module.finrank K (LinearMap.ker L) +
        Module.finrank K P + d * Module.finrank K W =
      Module.finrank K A + Module.finrank K (LinearMap.ker U) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := coupled_rank_add_kernel d U I hI
  rw [hRange] at h1
  omega

end Balanced

section ProjectiveScale

variable {K H Q : Type*} [Field K]
variable [AddCommGroup H] [Module K H]
variable [AddCommGroup Q] [Module K Q]

/-- If each block has the same nonzero common form class, independent
projective scalings are necessarily a single common scaling. -/
theorem scale_unique
    {ι : Type*} (L : H →ₗ[K] Q) (h : ι → H) (w w' : Q)
    (hw : w ≠ 0) (a : ι → K)
    (hbase : ∀ j, L (h j) = w)
    (hscaled : ∀ j, L (a j • h j) = w') :
    ∀ i j, a i = a j := by
  intro i j
  have hi := hscaled i
  have hj := hscaled j
  rw [map_smul, hbase] at hi hj
  have h := sub_eq_zero.mpr (hi.trans hj.symm)
  rw [← sub_smul] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hw)

end ProjectiveScale

section PolynomialKernel

open MvPolynomial
variable {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι]
local notation "R" => MvPolynomial ι K

/-- A radial polynomial vector field cannot be tangential unless zero.
This checks the injectivity into the radial quotient used in v0.6. -/
theorem radial_tangential_zero (p : R)
    (h : ∑ i : ι, X i * (X i * p) = 0) : p = 0 := by
  classical
  let j : ι := Classical.choice ‹Nonempty ι›
  have hq : (∑ i : ι, (X i : R) ^ 2) ≠ 0 := by
    intro he
    have hv := congrArg (MvPolynomial.eval (fun i : ι => if i = j then (1 : K) else 0)) he
    have h1 : (∑ i : ι, (if i = j then (1 : K) else 0)^2) = 0 := by
      simpa only [map_sum, map_pow, MvPolynomial.eval_X, map_zero] using hv
    have h2 : (∑ i : ι, (if i = j then (1 : K) else 0)^2) = 1 := by
      simp
    exact one_ne_zero (h2.symm.trans h1)
  have hmul : (∑ i : ι, (X i : R)^2) * p = 0 := by
    rw [Finset.sum_mul]
    simpa only [pow_two, mul_assoc] using h
  exact (mul_eq_zero.mp hmul).resolve_left hq

end PolynomialKernel

/-- The nontrivial geometric character sum, without assuming Fourier
orthogonality as an axiom. -/
theorem root_sum_zero {K : Type*} [Field K] (z : K) (m : ℕ)
    (hz : z ≠ 1) (hm : z^m = 1) :
    (∑ j ∈ Finset.range m, z^j) = 0 := by
  have h := geom_sum_mul z m
  rw [hm, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)

end
end Eigencompatibility

#print axioms Eigencompatibility.root_sum_zero
#print axioms Eigencompatibility.realize_balanced
#print axioms Eigencompatibility.coupled_rank_add_kernel
#print axioms Eigencompatibility.common_kernel_reduction
#print axioms Eigencompatibility.scale_unique
#print axioms Eigencompatibility.radial_tangential_zero
