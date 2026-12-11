import EValuesFactorization.SplitEtaleDescent
import WideE.Kummer

/-! Étaleness descends through a positive Laurent power map. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

/-- Étaleness of a finitely presented Laurent algebra descends after a
positive power base change, using the coefficient of the zeroth basis power. -/
theorem etale_of_kummer_baseChange
    {R D : Type} [CommRing R] [CommRing D]
    [Algebra (LaurentPolynomial R) D] [Algebra.FinitePresentation (LaurentPolynomial R) D]
    {n : ℕ} (hn : 0 < n)
    [Algebra.Etale (KummerExtension R n) (KummerExtension R n ⊗[LaurentPolynomial R] D)] :
    Algebra.Etale (LaurentPolynomial R) D := by
  let b := KummerExtension.basis R n hn
  let z : Fin n := ⟨0, hn⟩
  let p := b.coord z
  have hOne : b z = 1 := by
    change KummerExtension.basis R n hn z = 1
    rw [KummerExtension.basis_apply]
    apply (KummerExtension.toLaurent R n).injective
    simp [z]
  have hp : p 1 = 1 := (congrArg p hOne.symm).trans (by simp [p])
  exact etale_of_tensor_of_linearRetraction p hp

end

end EValuesFactorization
