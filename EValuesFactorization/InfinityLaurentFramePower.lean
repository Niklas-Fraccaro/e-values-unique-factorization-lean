import EValuesFactorization.InfinityLaurentEvaluation
import EValuesFactorization.ActualCoverFormalRefinement
import PVTransitionConstants

/-! The ordinary infinity connection evaluated after a further power cover. -/

noncomputable section

open StrictEUnit Polynomial
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι α : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "B" => Polynomial (LaurentSeries K)
local notation "P" => LaurentLattice α B

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Transport a specific infinity frame through a further power cover,
keeping its original phase lattice and rescaling its weight. -/
theorem formalInfinityFrame_powerCover {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (w : (α →₀ ℤ) →+ K) (A : Matrix ι ι (LaurentPolynomial K)) (Y : Matrix ι ι P)
    (hY : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) w) Y =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix
        ((A.map (infinityLaurentEvaluation q hq)).map Polynomial.C) * Y) :
    let e : P →+* P := formalPhasePowerCover m hm
    matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : K)⁻¹ • w))
        (e.mapMatrix Y) =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix
        ((A.map (infinityLaurentEvaluation (q * m) (Nat.mul_pos hq hm))).map Polynomial.C) *
          e.mapMatrix Y := by
  let e : P →+* P := formalPhasePowerCover m hm
  let D := phaseDerivation (formalInfinityLaurentLogDerivation q) w
  let D' := phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : K)⁻¹ • w)
  let e₀ : B →+* P := AddMonoidAlgebra.singleZeroRingHom
  have hD (x : P) : D' (e x) = e (D x) := formalPhasePowerCover_differential_atInfinity q hm w x
  have hCoeff (x : LaurentPolynomial K) :
      e (e₀ (Polynomial.C (infinityLaurentEvaluation q hq x))) =
        e₀ (Polynomial.C (infinityLaurentEvaluation (q * m) (Nat.mul_pos hq hm) x)) := by
    change formalPhasePowerCover m hm (AddMonoidAlgebra.single 0
      (Polynomial.C (infinityLaurentEvaluation q hq x))) = _
    rw [formalPhasePowerCover_single, nsmul_zero, Polynomial.map_C]
    exact congrArg (e₀ ∘ Polynomial.C) (formalLaurentExpand_comp_apply hq hm (laurentPolynomialToSeriesAtInfinity x))
  change matrixDerivative D' (e.mapMatrix Y) = _
  rw [matrixDerivative_map D D' e hD, hY, map_mul]
  congr 1
  exact Matrix.ext fun i j => hCoeff (A i j)

end EValuesFactorization
