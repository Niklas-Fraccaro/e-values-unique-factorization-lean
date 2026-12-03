import EValuesFactorization.PrimitiveKernelProjection

/-! A split primitive coordinate gives unique root-parameter extraction over any coefficient algebra. -/

noncomputable section

open scoped TensorProduct Polynomial

namespace EValuesFactorization

open WideE

variable {k A J : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing J] [Algebra k J]

/-- Polynomial addition of the section gives addition of its point
parameters over any coefficient algebra. -/
theorem polynomialRootPoint_add
    (γ : A →ₐ[k] k[X])
    (hγ : ∀ a : A, Algebra.TensorProduct.map γ γ (Coalgebra.comul (R := k) a) =
      Polynomial.aeval ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) +
        (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])) (γ a))
    (s t : J) :
    (Polynomial.aeval (s + t)).comp γ =
      hopfPointMul ((Polynomial.aeval s).comp γ) ((Polynomial.aeval t).comp γ) := by
  let e : (k[X] ⊗[k] k[X]) →ₐ[k] J := tensorPoint (Polynomial.aeval s) (Polynomial.aeval t)
  let x := (Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) + (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])
  have hx : e x = s + t := by
    simp only [e, x, map_add, tensorPoint_tmul, map_one, Polynomial.aeval_X, mul_one, one_mul]
  have he : e.comp (Polynomial.aeval x) = Polynomial.aeval (s + t) := by
    rw [← Polynomial.aeval_algHom, hx]
  have hTensor : e.comp (Algebra.TensorProduct.map γ γ) =
      tensorPoint ((Polynomial.aeval s).comp γ) ((Polynomial.aeval t).comp γ) := by
    apply Algebra.TensorProduct.ext'
    intro u v
    simp only [e, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul]
  apply AlgHom.ext
  intro a
  change ((Polynomial.aeval (s + t)) (γ a)) =
    tensorPoint ((Polynomial.aeval s).comp γ) ((Polynomial.aeval t).comp γ) (Coalgebra.comul (R := k) a)
  rw [← he, ← hTensor]
  exact (congrArg e (hγ a)).symm

/-- A point is the product of its projection to the kernel and the section at
its actual primitive-coordinate value. The statement holds over any coefficient algebra. -/
theorem exists_primitiveKernel_factorization
    (x : A) (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] x)
    (γ : A →ₐ[k] k[X]) (hγ : γ x = Polynomial.X)
    (hγ₀ : (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k A)
    (hγD : ∀ a : A, Algebra.TensorProduct.map γ γ (Coalgebra.comul (R := k) a) =
      Polynomial.aeval ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) +
        (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])) (γ a))
    (p : A →ₐ[k] J) :
    ∃ q : (A ⧸ Ideal.span ({x} : Set A)) →ₐ[k] J,
      p = hopfPointMul (q.comp (Ideal.Quotient.mkₐ k _)) ((Polynomial.aeval (p x)).comp γ) := by
  obtain ⟨r, hr, _⟩ := exists_primitiveKernelProjection x hx γ hγ hγ₀
  let y (t : J) : A →ₐ[k] J := (Polynomial.aeval t).comp γ
  letI : Group (A →ₐ[k] J) := hopfPointGroup
  have hy₀ : y 0 = 1 := by
    change (Polynomial.aeval (0 : J)).comp γ = hopfPointOne
    have he : Polynomial.aeval (0 : J) = (Algebra.ofId k J).comp (Polynomial.aeval (0 : k)) := by
      apply Polynomial.algHom_ext
      simp
    rw [he, AlgHom.comp_assoc, hγ₀]
    rfl
  have hy (s t : J) : y (s + t) = y s * y t := polynomialRootPoint_add γ hγD s t
  have hcancel : y (-p x) * y (p x) = 1 := by rw [← hy, neg_add_cancel, hy₀]
  refine ⟨p.comp r, ?_⟩
  have hP : (p.comp r).comp (Ideal.Quotient.mkₐ k (Ideal.span ({x} : Set A))) =
      p * y (-p x) := by
    rw [AlgHom.comp_assoc, hr, hopfPointMul_postcompose, AlgHom.comp_id, ← AlgHom.comp_assoc,
      ← Polynomial.aeval_algHom, map_neg]
    rfl
  change p = ((p.comp r).comp (Ideal.Quotient.mkₐ k (Ideal.span ({x} : Set A)))) * y (p x)
  rw [hP, mul_assoc, hcancel, mul_one]

end EValuesFactorization
