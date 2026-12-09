import Mathlib.RingTheory.TensorProduct.Basic

/-! Multiplication of two coordinate maps with a common coefficient algebra. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {k Q B H J : Type*} [CommRing k] [CommRing Q] [CommRing B]
  [CommRing H] [CommRing J] [Algebra k Q] [Algebra k B] [Algebra k H] [Algebra k J]
  (d : Q →ₐ[k] B) (b : Q →ₐ[k] H) (c : B →ₐ[k] J) (i : H →ₐ[k] J)
  (h : i.comp b = c.comp d)

/-- Multiply two coordinate maps agreeing over the base algebra. -/
def stageTensorMultiplication :
    letI : Algebra Q H := b.toRingHom.toAlgebra
    letI : Algebra Q B := d.toRingHom.toAlgebra
    B ⊗[Q] H →+* J := by
  letI : Algebra Q H := b.toRingHom.toAlgebra
  letI : Algebra Q B := d.toRingHom.toAlgebra
  letI : Algebra Q J := (c.comp d).toRingHom.toAlgebra
  let f : B →ₐ[Q] J := ⟨c.toRingHom, fun _ => rfl⟩
  let g : H →ₐ[Q] J := ⟨i.toRingHom, DFunLike.congr_fun h⟩
  exact (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom

@[simp] theorem stageTensorMultiplication_tmul (x : B) (y : H) :
    letI : Algebra Q H := b.toRingHom.toAlgebra
    letI : Algebra Q B := d.toRingHom.toAlgebra
    stageTensorMultiplication d b c i h (x ⊗ₜ[Q] y) = c x * i y := rfl

end

end EValuesFactorization
