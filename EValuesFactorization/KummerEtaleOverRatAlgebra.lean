import EValuesFactorization.EtaleAdjoinRoot
import WideE.Kummer

/-! Étaleness of positive Laurent power maps over rational algebras. -/

namespace EValuesFactorization

noncomputable section

open Polynomial LaurentPolynomial WideE

set_option maxHeartbeats 850000 in
/-- A positive Laurent power map over a nonzero ℚ-algebra is étale. -/
theorem kummerEtale_of_ratAlgebra
    (R : Type) [CommRing R] [Nontrivial R] [Algebra ℚ R] {n : ℕ} (hn : 0 < n) :
    Algebra.Etale (LaurentPolynomial R) (KummerExtension R n) := by
  let A := LaurentPolynomial R
  let B := KummerExtension R n
  let P := KummerExtension.polynomial R n
  let b := KummerExtension.power R n 1
  let e := KummerExtension.adjoinRootEquiv R n hn
  let j : ℚ →+* B := (algebraMap A B).comp
    ((LaurentPolynomial.C : R →+* A).comp (algebraMap ℚ R))
  have hN : IsUnit (n : B) := by
    rw [← map_natCast j]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne') : IsUnit (n : ℚ)).map j
  have hb : IsUnit b := (LaurentPolynomial.isUnit_T (R := R) 1).map (KummerExtension.toLaurent R n).symm
  have hB : IsUnit (aeval b P.derivative) := by
    change IsUnit (aeval b (KummerExtension.polynomial R n).derivative)
    rw [KummerExtension.polynomial, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      map_mul, aeval_C, map_natCast, map_pow, aeval_X]
    exact hN.mul (hb.pow _)
  have hDerivative : IsUnit (aeval (AdjoinRoot.root P) P.derivative) := by
    have hMap : e (aeval (AdjoinRoot.root P) P.derivative) = aeval b P.derivative := by
      rw [← aeval_algHom_apply, KummerExtension.adjoinRootEquiv_root]
    have h := (hMap.symm ▸ hB).map e.symm
    simpa only [AlgEquiv.symm_apply_apply] using h
  letI : Algebra.Etale A (AdjoinRoot P) := etale_adjoinRoot_of_unit_derivative P hDerivative
  exact Algebra.Etale.of_equiv e

end

end EValuesFactorization
