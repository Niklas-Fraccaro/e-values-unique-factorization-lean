import WideE.HopfPointGroup
import WideE.ScalarHopfIdeal

/-! A section of a primitive coordinate gives a retraction onto its kernel. -/

noncomputable section

open scoped TensorProduct Polynomial

namespace EValuesFactorization

open WideE

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Subtracting the value of the primitive coordinate along a polynomial
section gives a morphism to the scheme-theoretic kernel. Its coordinate map
is a split injection, so the kernel of an integral group is integral. -/
theorem exists_primitiveKernelProjection
    (x : A) (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] x)
    (γ : A →ₐ[k] k[X]) (hγ : γ x = Polynomial.X)
    (hγ₀ : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k A) :
    let Q := A ⧸ Ideal.span ({x} : Set A)
    let π : A →ₐ[k] Q := Ideal.Quotient.mkₐ k _
    ∃ r : Q →ₐ[k] A,
      r.comp π = hopfPointMul (AlgHom.id k A) ((Polynomial.aeval (-x)).comp γ) ∧
      π.comp r = AlgHom.id k Q := by
  let I := Ideal.span ({x} : Set A)
  let Q := A ⧸ I
  let π : A →ₐ[k] Q := Ideal.Quotient.mkₐ k I
  let y : A →ₐ[k] A := (Polynomial.aeval (-x)).comp γ
  let f := hopfPointMul (AlgHom.id k A) y
  have hπx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hfx : f x = 0 := by
    change tensorPoint (AlgHom.id k A) y (Coalgebra.comul (R := k) x) = 0
    rw [hx, map_add, tensorPoint_tmul, tensorPoint_tmul]
    simp [y, hγ]
  have hf : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr <| by
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact hfx
  let r := Ideal.Quotient.liftₐ I f hf
  have hr : r.comp π = f := rfl
  have hEval : π.comp (Polynomial.aeval (-x)) =
      (Algebra.ofId k Q).comp (Polynomial.aeval (0 : k)) := by
    apply Polynomial.algHom_ext
    simp [hπx]
  have hy : π.comp y = hopfPointOne := by
    change π.comp ((Polynomial.aeval (-x)).comp γ) = _
    rw [← AlgHom.comp_assoc, hEval, AlgHom.comp_assoc, hγ₀]
    rfl
  refine ⟨r, hr, AlgHom.ext fun z => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I z
  have hp : π.comp f = π := by
    rw [show f = hopfPointMul (AlgHom.id k A) y from rfl, hopfPointMul_postcompose, hy, AlgHom.comp_id]
    letI : Group (A →ₐ[k] Q) := hopfPointGroup
    exact mul_one π
  exact AlgHom.congr_fun hp a

end EValuesFactorization
