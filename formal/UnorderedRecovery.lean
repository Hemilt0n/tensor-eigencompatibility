import EigenpointRecovery

/-! An interpolation matrix in symmetric functions of affine point representatives.
The entries are sums of fixed polynomial functions over the configuration, so both
the determinant and the inverse can be evaluated on a multiset. -/

namespace Eigencompatibility.EigenpointRecovery
noncomputable section
open scoped BigOperators Classical LinearAlgebra.Projectivization
open MvPolynomial RecoveryChart
variable {J ι c : Type*} [Fintype J] [Fintype ι] [Fintype c] {k : ℕ}

omit [Fintype ι] in
theorem interpolate_values (x : J → ι → ℂ) (hx : Function.Injective x) (v : J → ℂ) :
    ∃ p : MvPolynomial ι ℂ, ∀ j, eval (x j) p = v j := by
  classical
  have sep (a b : J) : ∃ q : MvPolynomial ι ℂ, eval (x a) q = 1 ∧
      (a ≠ b → eval (x b) q = 0) := by
    by_cases h : a = b
    · exact ⟨1,map_one _,fun hn => (hn h).elim⟩
    obtain ⟨i,hi⟩ : ∃ i, x a i ≠ x b i := by
      by_contra! he
      exact h (hx (funext he))
    refine ⟨C (x a i - x b i)⁻¹ * (X i - C (x b i)),?_,fun _ => ?_⟩
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
    · simp
  choose q h1 h0 using sep
  let delta (a : J) := ∏ b : J, q a b
  have hdelta (a j : J) : eval (x j) (delta a) = if a = j then 1 else 0 := by
    simp only [delta,map_prod]
    split_ifs with h
    · subst j; simp [h1]
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (h0 a j h)
  refine ⟨∑ j, C (v j) * delta j,fun j => ?_⟩
  simp [hdelta]

def pointMultiset (x : J × ι → ℂ) : Multiset (ι → ℂ) :=
  (Finset.univ : Finset J).val.map (fun j i => x (j,i))

/-- Each entry is a constant plus one symmetric polynomial moment of the points. -/
def momentMatrix (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ) (Z : Multiset (ι → ℂ)) :
    Matrix c c ℂ := fun l h => a l * ell (b h) +
      (Z.map (fun y => eval y (∑ i, ∑ j, T l i j * (b h).val i j))).sum

private def momentWeights (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ)
    (x : J × ι → ℂ) : Matrix c (Option (J × ι × ι)) ℂ
  | l, none => a l
  | l, some (j,i,t) => eval (fun n => x (j,n)) (T l i t)

omit [Fintype c] in
private theorem moment_factor (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ) (x : J × ι → ℂ) :
    momentMatrix b ell a T (pointMultiset x) =
      momentWeights a T x * evalMatrix (pointMatrix b ell) x := by
  ext l h
  rw [Matrix.mul_apply,Fintype.sum_option]
  simp only [momentMatrix,pointMultiset,Multiset.map_map,Function.comp_def,map_sum,map_mul,
    Fintype.sum_prod_type,momentWeights,evalMatrix,Matrix.map_apply,pointMatrix,eval_C,
    eval_rename,Function.comp_def]
  rfl

/-- The common affine patch is specified by a linear functional on the point
coordinates. Each prescribed finite collection of nonzero vectors admits such a patch. -/
theorem common_point_chart (x : J → ι → ℂ) (hx : ∀ j, x j ≠ 0) :
    ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ j, L (x j) ≠ 0 := by
  classical
  let p (j : J) : MvPolynomial ι ℂ := ∑ i, C (x j i) * X i
  have hn (j : J) : p j ≠ 0 := by
    intro h
    apply hx j
    funext i
    have he := congrArg (eval (Pi.single i (1 : ℂ))) h
    simpa [p,Pi.single_apply] using he
  have hp : (∏ j, p j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)
  obtain ⟨z,hz⟩ : ∃ z : ι → ℂ, eval z (∏ j, p j) ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun z => by rw [map_zero,h])
  rw [map_prod] at hz
  refine ⟨∑ i, z i • (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ),fun j => ?_⟩
  simpa [p,LinearMap.sum_apply,mul_comm] using Finset.prod_ne_zero_iff.mp hz j (Finset.mem_univ j)

/-- At any list of distinct representatives covering the diagonal points, polynomial
weights give an unordered moment matrix equal to the identity at the witness. -/
theorem diagonal_moment_certificate [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (b : Basis c ℂ (Block ι (d+1))) (x : J × ι → ℂ)
    (hinj : Function.Injective (fun j i => x (j,i)))
    (hcover : ∀ p ∈ eigenpoints (diagonalBlock (ι := ι) d), ∃ j : J,
      ∃ u : ℂˣ, p.rep = (u : ℂ) • (fun i => x (j,i))) :
    ∃ (ell : Block ι (d+1) →ₗ[ℂ] ℂ) (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ),
      ell (diagonalBlock d) ≠ 0 ∧ momentMatrix b ell a T (pointMultiset x) = 1 := by
  obtain ⟨ell,B,hell,hB⟩ := diagonal_left_inverse d hd b x hcover
  choose T hT using fun (l : c) (i t : ι) => interpolate_values (fun j n => x (j,n)) hinj
    (fun j => B l (some (j,i,t)))
  let a (l : c) := B l none
  refine ⟨ell,a,T,hell,?_⟩
  rw [moment_factor]
  have he : momentWeights a T x = B := by
    ext l r
    rcases r with _ | ⟨j,i,t⟩
    · rfl
    · exact hT l i t j
  rwa [he]

/-- The determinant chart contains the entire configuration of distinct diagonal
points in one common affine projective chart. All points in the multiset are
normalized by the same linear form on point coordinates. -/
theorem unordered_diagonal_chart [Nontrivial ι] (d : ℕ) (hd : 0 < d)
    (b : Basis c ℂ (Block ι (d+1))) :
    let P := ↥(eigenpoints (diagonalBlock (ι := ι) d))
    letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
    ∃ (L : (ι → ℂ) →ₗ[ℂ] ℂ) (x : P × ι → ℂ)
      (ell : Block ι (d+1) →ₗ[ℂ] ℂ) (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ),
      (∀ p : P, L (fun i => x (p,i)) = 1 ∧
        ∃ h, Projectivization.mk ℂ (fun i => x (p,i)) h = p.val) ∧
      ell (diagonalBlock d) ≠ 0 ∧ momentMatrix b ell a T (pointMultiset x) = 1 := by
  classical
  intro P
  letI : Fintype P := (diagonal_eigenpoints_finite d hd).fintype
  obtain ⟨L,hL⟩ := common_point_chart (fun p : P => p.val.rep) (fun p => p.val.rep_nonzero)
  let y (p : P) := (L p.val.rep)⁻¹ • p.val.rep
  let x (u : P × ι) := y u.1 u.2
  have hnorm (p : P) : L (y p) = 1 := by simp [y,hL]
  have hne (p : P) : y p ≠ 0 := fun h => zero_ne_one ((L.map_zero.symm.trans
    (congrArg L h.symm)).trans (hnorm p))
  have hmk (p : P) : Projectivization.mk ℂ (y p) (hne p) = p.val := by
    rw [← p.val.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,rfl⟩
  have hi : Function.Injective y := by
    intro p q h
    apply Subtype.ext
    rw [← hmk p,← hmk q]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,(one_smul ℂ _).trans h.symm⟩
  obtain ⟨ell,a,T,he,hm⟩ := diagonal_moment_certificate d hd b x hi (by
    intro p hp
    let j : P := ⟨p,hp⟩
    refine ⟨j,Units.mk0 _ (hL j),?_⟩
    change p.rep = L p.rep • ((L p.rep)⁻¹ • p.rep)
    rw [smul_smul,mul_inv_cancel₀ (hL j),one_smul])
  exact ⟨L,x,ell,a,T,fun p => ⟨hnorm p,hne p,hmk p⟩,he,hm⟩

/-- A single inverse matrix whose input consists of symmetric moments of the given
points recovers the normalized coefficient vector on its determinant chart. -/
theorem recover_unordered (b : Basis c ℂ (Block ι k)) (ell : Block ι k →ₗ[ℂ] ℂ)
    (a : c → ℂ) (T : c → ι → ι → MvPolynomial ι ℂ) (x : J × ι → ℂ)
    (w : Block ι k) (hn : ell w = 1) (hv : ∀ j, vanishesAt w (fun i => x (j,i)))
    (hd : (momentMatrix b ell a T (pointMultiset x)).det ≠ 0) :
    (momentMatrix b ell a T (pointMultiset x))⁻¹.mulVec a = b.equivFun w := by
  let M := momentMatrix b ell a T (pointMultiset x)
  have he : M.mulVec (b.equivFun w) = a := by
    rw [show M = _ from moment_factor b ell a T x,← Matrix.mulVec_mulVec,pointMatrix_apply]
    funext l
    rw [Matrix.mulVec,dotProduct,Fintype.sum_option]
    have hz (u : J × ι × ι) : observe ell x w (some u) = 0 := hv u.1 u.2.1 u.2.2
    simp only [hz,mul_zero,Finset.sum_const_zero,add_zero]
    change a l * ell w = a l
    rw [hn,mul_one]
  change M⁻¹.mulVec a = _
  rw [← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

end
end Eigencompatibility.EigenpointRecovery

#print axioms Eigencompatibility.EigenpointRecovery.common_point_chart
#print axioms Eigencompatibility.EigenpointRecovery.diagonal_moment_certificate
#print axioms Eigencompatibility.EigenpointRecovery.unordered_diagonal_chart
#print axioms Eigencompatibility.EigenpointRecovery.recover_unordered
