import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.LocalizedFactorial
import WideE.TensorLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! Polynomial principal charts stay factorial with factorial coefficients. -/

noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace EValuesFactorization

variable {k R ι : Type*} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
  [UniqueFactorizationMonoid R] [Algebra k R]

set_option maxHeartbeats 1300000 in
/-- Extending scalars on a polynomial principal chart localizes a polynomial
ring over the new coefficients, hence preserves factoriality. -/
theorem uniqueFactorizationMonoid_tensor_polynomialAway (d : MvPolynomial ι k) (hd : d ≠ 0) :
    letI : IsDomain (Localization.Away d) := IsLocalization.isDomain_of_le_nonZeroDivisors
      (MvPolynomial ι k) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
    letI : IsDomain (Localization.Away d ⊗[k] R) := tensorProduct_isDomain_of_isAlgClosed
    UniqueFactorizationMonoid (Localization.Away d ⊗[k] R) := by
  let P := MvPolynomial ι k
  let Q := MvPolynomial ι R
  let A := Localization.Away d
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors P
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  letI : IsDomain (A ⊗[k] R) := tensorProduct_isDomain_of_isAlgClosed
  let T := A ⊗[k] R
  let t : P ⊗[k] R →ₐ[k] T := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P A) (AlgHom.id k R)
  let tRing : P ⊗[k] R →+* T := t.toRingHom
  letI : Algebra (P ⊗[k] R) T := RingHom.toAlgebra (R := P ⊗[k] R) (S := T) tRing
  let h : P →ₐ[k] P ⊗[k] R := Algebra.TensorProduct.includeLeft
  letI : IsLocalization.Away (h d) T := WideE.constantTensor_isLocalizationAway d
  let e : P ⊗[k] R ≃ₐ[k] Q :=
    (Algebra.TensorProduct.comm k P R).trans ((MvPolynomial.algebraTensorAlgEquiv k R).restrictScalars k)
  let qRing : Q →+* T := tRing.comp e.symm.toRingHom
  letI : Algebra Q T := RingHom.toAlgebra (R := Q) (S := T) qRing
  let δ := e (h d)
  have hδ : δ ≠ 0 := by
    have hh : Function.Injective h := Algebra.TensorProduct.includeLeft_injective (algebraMap k R).injective
    exact fun hδ => hd ((e.injective.comp hh) (hδ.trans ((map_zero (e.toAlgHom.comp h)).symm)))
  letI : IsLocalization.Away δ T := by
    have hLoc := IsLocalization.isLocalization_of_base_ringEquiv (S := T) (Submonoid.powers (h d)) e.toRingEquiv
    rwa [Submonoid.map_powers] at hLoc
  exact uniqueFactorizationMonoid_of_isLocalization (S := T) (Submonoid.powers δ)

end EValuesFactorization
