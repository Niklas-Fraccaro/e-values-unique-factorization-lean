import EValuesFactorization.PolynomialLogAdjoining

/-! The selected lower logarithm remains independent in the common
formal degree and over the coefficient ring of the upper cover. -/

namespace EValuesFactorization

open Function

theorem polynomial_eval₂_injective_of_embedding_and_finite_coefficients
    {A B P V : Type*} [CommRing A] [CommRing B] [CommRing P] [CommRing V]
    [IsDomain B] [Algebra A B] [Module.Finite A B]
    (a : A →+* P) (x : P) (h : Injective (Polynomial.eval₂RingHom a x))
    (e : P →+* V) (he : Injective e) (b : B →+* V)
    (hBase : b.comp (algebraMap A B) = e.comp a) :
    Injective (Polynomial.eval₂RingHom b (e x)) := by
  have hEval : Polynomial.eval₂RingHom (b.comp (algebraMap A B)) (e x) =
      e.comp (Polynomial.eval₂RingHom a x) := by
    rw [hBase]
    apply Polynomial.ringHom_ext
    · intro c
      change (Polynomial.C c).eval₂ (e.comp a) (e x) = e ((Polynomial.C c).eval₂ a x)
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C, RingHom.comp_apply]
    · change Polynomial.X.eval₂ (e.comp a) (e x) = e (Polynomial.X.eval₂ a x)
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X]
  have hInj : Injective (e.comp (Polynomial.eval₂RingHom a x)) := he.comp h
  rw [← hEval] at hInj
  exact polynomial_eval₂_injective_of_finite_coefficients b (e x) hInj

end EValuesFactorization
