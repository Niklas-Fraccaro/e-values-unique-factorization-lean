import EValuesFactorization.FormalDeckHorizontal

/-! The nilpotent log residue respects the exact deck eigenspaces. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit
open scoped LaurentSeries Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => Polynomial (LaurentSeries k)

omit [CharZero k] [DecidableEq ι] in
private theorem formalLogDerivative_mulConstant (Y : Matrix ι ι B) (N : Matrix ι ι k) :
    (Y * N.map (algebraMap k B)).map Polynomial.derivative =
      Y.map Polynomial.derivative * N.map (algebraMap k B) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Polynomial.derivative_mul,
    formalLaurentLog_algebraMap, Polynomial.derivative_C, mul_zero, add_zero]

/-- Commuting the deck rescaling with formal logarithmic differentiation
shows that the nilpotent generator acts within each deck eigenspace. -/
theorem formalCoverLogResidue_compatible_deckWeights
    {q : ℕ} (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (w : ι → Fin q)
    (Y : (Matrix ι ι B)ˣ) (N : Matrix ι ι k)
    (hDeck : Y.val.map (formalLogRescale ζ) =
      Y.val * (Matrix.diagonal (fun j => (ζ : k) ^ (w j).val)).map (algebraMap k B))
    (hLog : Y.val.map Polynomial.derivative = Y.val * N.map (algebraMap k B)) :
    ∀ i j, N i j ≠ 0 → w i = w j := by
  let r := algebraMap k B
  let D : Matrix ι ι k := Matrix.diagonal (fun j => (ζ : k) ^ (w j).val)
  let σ := formalLogRescale ζ
  have hDeriv : (Y.val.map Polynomial.derivative).map σ = (Y.val.map σ).map Polynomial.derivative := by
    apply Matrix.ext
    intro i j
    change (Y.val i j).derivative.map (formalLaurentRescale ζ) =
      ((Y.val i j).map (formalLaurentRescale ζ)).derivative
    exact (Polynomial.derivative_map _ _).symm
  have hFix : (N.map r).map σ = N.map r :=
    Matrix.ext fun i j => formalLogRescale_algebraMap ζ (N i j)
  have hA := congrArg σ.mapMatrix hLog
  change (Y.val.map Polynomial.derivative).map σ = (Y.val * N.map r).map σ at hA
  rw [Matrix.map_mul, hFix, hDeck] at hA
  have hB := congrArg (fun M : Matrix ι ι B => M.map Polynomial.derivative) hDeck
  change (Y.val.map σ).map Polynomial.derivative = (Y.val * D.map r).map Polynomial.derivative at hB
  rw [formalLogDerivative_mulConstant, hLog] at hB
  have hComm := hA.symm.trans (hDeriv.trans hB)
  simp only [mul_assoc] at hComm
  have hDN : D * N = N * D := by
    apply Matrix.map_injective r.injective
    change r.mapMatrix (D * N) = r.mapMatrix (N * D)
    rw [map_mul, map_mul]
    exact Y.isUnit.mul_left_cancel hComm
  intro i j hN
  have h := congrArg (fun M : Matrix ι ι k => M i j) hDN
  change (Matrix.diagonal (fun j => (ζ : k) ^ (w j).val) * N) i j =
    (N * Matrix.diagonal (fun j => (ζ : k) ^ (w j).val)) i j at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (N i j)] at h
  exact Fin.ext (hζ.pow_inj (w i).isLt (w j).isLt (mul_right_cancel₀ hN h))

end EValuesFactorization
