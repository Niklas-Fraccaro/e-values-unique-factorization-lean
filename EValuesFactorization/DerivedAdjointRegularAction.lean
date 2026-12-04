import EValuesFactorization.DerivedAdjointHopfTransition

/-! The literal derived adjoint matrices supply the regular simple-ideal
action on the derived Lie algebra. -/

namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix

universe u v

variable {k H : Type u} {ι : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

/-- Every linear coefficient of the derived adjoint action is a scalar
linear combination of the entries of its literal matrix. -/
def linearCoefficient (M : DerivedAdjointMatrixImage k H ι) (ℓ : Module.Dual k 𝔰) (x : 𝔰) : H :=
  ∑ i, algebraMap k H (ℓ (M.basis i)) *
    ∑ j, algebraMap k H (M.basis.repr x j) * M.matrix i j

/-- The linear coefficient belongs to the actual adjoint coordinate ring. -/
theorem linearCoefficient_mem (M : DerivedAdjointMatrixImage k H ι)
    (ℓ : Module.Dual k 𝔰) (x : 𝔰) : M.linearCoefficient ℓ x ∈ M.base := by
  have h (i j : ι) : M.matrix i j ∈ M.base :=
    Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  exact M.base.sum_mem fun i _ =>
    M.base.mul_mem (M.base.algebraMap_mem _) (M.base.sum_mem fun j _ =>
      M.base.mul_mem (M.base.algebraMap_mem _) (h i j))

/-- On points the same coefficient evaluates to the chosen linear
functional on the prescribed adjoint orbit. -/
theorem linearCoefficient_apply (M : DerivedAdjointMatrixImage k H ι)
    (ℓ : Module.Dual k 𝔰) (x : 𝔰) (p : H →ₐ[k] k) :
    p (M.linearCoefficient ℓ x) = ℓ (derivedLieRestriction (M.adjoint p) x) := by
  let F := derivedLieRestriction (M.adjoint p)
  let b := M.basis
  have hEntry (i j : ι) : p (M.matrix i j) = b.repr (F (b j)) i := by
    have h := congrArg (fun A : Matrix ι ι k => A i j) (M.matrix_apply p)
    simpa only [Matrix.map_apply, LinearMap.toMatrix_apply, Basis.coord_apply] using h
  have hRow (i : ι) :
      p (∑ j, algebraMap k H (b.repr x j) * M.matrix i j) = b.repr (F x) i := by
    simp only [map_sum, map_mul, AlgHom.commutes, hEntry]
    have h := congrArg ((b.coord i).comp F) (b.sum_repr x)
    simpa only [LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using h
  change p (∑ i, algebraMap k H (ℓ (b i)) *
    ∑ j, algebraMap k H (b.repr x j) * M.matrix i j) = ℓ (F x)
  simp only [map_sum, map_mul, AlgHom.commutes, hRow]
  have h := congrArg ℓ (b.sum_repr (F x))
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

section FiniteType

variable [Algebra.FiniteType k H]

private theorem adjoint_bijective (M : DerivedAdjointMatrixImage k H ι) (p : H →ₐ[k] k) :
    Bijective (M.adjoint p) := by
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let b := Module.finBasis k (HopfCotangent k H)
  obtain ⟨_, U, hU⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := H)
  let e := hopfAdjointInvariantDerivationsLieEquiv b U.matrix U.comul U.counit hU p
  have h : M.adjoint p = e.toLieHom := by
    apply LieHom.ext
    intro x
    exact (M.adjoint_apply p x).trans
      (hopfAdjointInvariantDerivationsLieEquiv_apply b U.matrix U.comul U.counit hU p x).symm
  rw [h]
  exact e.bijective

/-- The derived adjoint action on the first derived Lie ideal is an
automorphism, with forward map the original restriction. -/
def lieAction (M : DerivedAdjointMatrixImage k H ι) (p : H →ₐ[k] k) : 𝔰 ≃ₗ⁅k⁆ 𝔰 := by
  let e := LieEquiv.ofBijective (M.adjoint p) (adjoint_bijective M p)
  let f : 𝔰 →ₗ⁅k⁆ 𝔰 :=
    { toLinearMap := derivedLieRestriction (M.adjoint p)
      map_lie' := fun {x y} => Subtype.ext ((M.adjoint p).map_lie x.val y.val) }
  refine LieEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply e.injective
    exact congrArg (fun z : 𝔰 => z.val) he
  · intro y
    refine ⟨derivedLieRestriction e.symm.toLieHom y, ?_⟩
    apply Subtype.ext
    exact e.apply_symm_apply y.val

@[simp]
theorem lieAction_apply (M : DerivedAdjointMatrixImage k H ι) (p : H →ₐ[k] k) (x : 𝔰) :
    M.lieAction p x = derivedLieRestriction (M.adjoint p) x := rfl

theorem lieAction_counit (M : DerivedAdjointMatrixImage k H ι) (x : 𝔰) :
    M.lieAction (Bialgebra.counitAlgHom k H) x = x := by
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  let b := Module.finBasis k (HopfCotangent k H)
  apply Subtype.ext
  change M.adjoint (Bialgebra.counitAlgHom k H) x.val = x.val
  rw [M.adjoint_apply, hopfAdjoint_one_point b, LinearEquiv.apply_symm_apply]

theorem lieAction_mul (M : DerivedAdjointMatrixImage k H ι) (p q : H →ₐ[k] k) (x : 𝔰) :
    M.lieAction (hopfPointMul p q) x = M.lieAction p (M.lieAction q x) := by
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let b := Module.finBasis k (HopfCotangent k H)
  apply Subtype.ext
  change M.adjoint (p * q) x.val = M.adjoint p (M.adjoint q x.val)
  rw [M.adjoint_apply, M.adjoint_apply, M.adjoint_apply, LinearEquiv.symm_apply_apply,
    hopfAdjoint_mul b]

end FiniteType
end
end EValuesFactorization.DerivedAdjointMatrixImage
