import EValuesFactorization.FormalCoverLogZeroEquation
import EValuesFactorization.FormalCoverDeckPrefactor
import EValuesFactorization.FormalCoverDeckResidue
import EValuesFactorization.FormalDeckWeightEuler

/-! A selected deck frame has the same Laurent prefactor in the
factorization and its ordinary Euler equation. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => Polynomial (LaurentSeries k)

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective

set_option maxHeartbeats 1300000 in
/-- The actual matrix prefactor obtained from the deck columns retains its
ordinary Euler equation with the rational diagonal and nilpotent log residue. -/
theorem exists_formalCoverEulerPrefactor_of_deckFrame
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (w : ι → Fin q)
    (U : Matrix ι ι L) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val =
      (U.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Y.val)
    (hDeck : Y.val.map (formalLogRescale ζ) =
      Y.val * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val))) :
    ∃ (F : (Matrix ι ι L)ˣ) (N : Matrix ι ι k), IsNilpotent N ∧
      (∀ i j, N i j ≠ 0 → w i = w j) ∧
      Y.val = ((F.val.map (TateDisk.formalLaurentExpand k q hq)) *
          Matrix.diagonal (fun j => single ((w j).val : ℤ) 1)).map Polynomial.C *
        finiteLogMatrixExponential (N.map (algebraMap k L)) ∧
      F.val.map laurentEuler + F.val *
        (N + Matrix.diagonal (fun j => ((w j).val : k) / (q : k))).map (algebraMap k L) = U * F.val := by
  let e := TateDisk.formalLaurentExpand k q hq
  let r := algebraMap k L
  let c := Polynomial.constantCoeff (R := L)
  obtain ⟨N, C₀, hN, hExp⟩ := exists_formalCoverLogPrefactor q hq.ne' (U.map e) Y hY
  obtain ⟨J, _, hD⟩ := exists_nilpotentLogGenerator_of_formalCoverFrame q hq.ne' (U.map e) Y hY
  have hNr : IsNilpotent (N.map r) := hN.map r.mapMatrix
  have hCoeff (n : ℕ) : Y.val.map (fun p => p.coeff n) =
      C₀.val * ((n.factorial : L)⁻¹ • (N.map r) ^ n) := by
    rw [hExp]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (C₀.val i l * ·) (finiteLogMatrixExponential_coeff (N.map r) hNr l j n)
  have hC₀ : c.mapMatrix Y.val = C₀.val := by
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, mul_one] using hCoeff 0
  have hC₁ : Y.val.map (fun p => p.coeff 1) = C₀.val * N.map r := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul] using hCoeff 1
  have hScalar : c.mapMatrix (J.map (algebraMap k B)) = J.map r := by
    apply Matrix.ext
    intro i j
    change (algebraMap k B (J i j)).coeff 0 = algebraMap k L (J i j)
    rw [formalLaurentLog_algebraMap, Polynomial.coeff_C_zero, LaurentSeries.algebraMap_apply, C_apply]
  have hD₁ : Y.val.map (fun p => p.coeff 1) = C₀.val * J.map r := by
    have h := congrArg c.mapMatrix hD
    rw [map_mul, hC₀, hScalar] at h
    have hLeft : c.mapMatrix (Y.val.map Polynomial.derivative) = Y.val.map (fun p => p.coeff 1) := by
      apply Matrix.ext
      intro i j
      change (Y.val i j).derivative.coeff 0 = _
      rw [Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one]
      rfl
    rwa [hLeft] at h
  have hNJ : N = J := Matrix.map_injective r.injective (C₀.isUnit.mul_left_cancel (hC₁.symm.trans hD₁))
  rw [← hNJ] at hD
  obtain ⟨F, hF⟩ := exists_formalLaurentPrefactor_of_diagonalCoverFrame hq ζ hζ (fun j => (w j).val) Y
    (by simpa only [zpow_natCast] using hDeck)
  have hFC : C₀.val = F.val.map e * Matrix.diagonal (fun j => single ((w j).val : ℤ) 1) := hC₀.symm.trans hF
  have hDeck' : Y.val.map (formalLogRescale ζ) =
      Y.val * (Matrix.diagonal (fun j => (ζ : k) ^ (w j).val)).map (algebraMap k B) := by
    rw [hDeck, Matrix.diagonal_map (map_zero _)]
  have hw := formalCoverLogResidue_compatible_deckWeights ζ hζ w Y N hDeck' hD
  have hEq := formalCoverLogZero_eulerEquation q hq.ne' (U.map e) Y.val N hY hD
  dsimp only at hEq
  change (algebraMap k L ((q : k)⁻¹)) • (c.mapMatrix Y.val).map laurentEuler +
    c.mapMatrix Y.val * N.map r = U.map e * c.mapMatrix Y.val at hEq
  rw [hC₀] at hEq
  have hFeq := formalDeckWeight_euler_equation hq w U F.val C₀.val N hFC hEq
  have hBlock : Matrix.of (fun i j => if w i = w j then N i j else 0) = N := by
    ext i j
    by_cases h : w i = w j
    · simp [h]
    · simp [h, not_not.mp (mt (hw i j) h)]
  dsimp only at hFeq
  rw [hBlock] at hFeq
  exact ⟨F, N, hN, hw, hExp.trans (by rw [hFC]), hFeq⟩

end EValuesFactorization
