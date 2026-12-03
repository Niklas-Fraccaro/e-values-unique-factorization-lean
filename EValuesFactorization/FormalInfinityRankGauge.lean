import EValuesFactorization.FormalCoverRankOrigin
import EValuesFactorization.FormalCoverDeckPrefactor
import EValuesFactorization.FormalDeckWeightEuler
import EValuesFactorization.FormalInfinityLogZero

/-! The deck-diagonal infinity frame yields the unramified Fourier rank gauge. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

set_option synthInstance.maxHeartbeats 85000

set_option maxHeartbeats 1500000 in
/-- The zeroth log coefficient of the selected deck frame has an
unramified Laurent prefactor. Its phase matrix is constant, and all
remaining terms are multiples of the reciprocal coordinate. -/
theorem exists_infinityRankGauge_of_deckFrame
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (w : ι → Fin q)
    (A : Matrix ι ι (LaurentPolynomial k)) (phase : ι → k) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation q) Y.val +
      Y.val * Matrix.diagonal (fun j => algebraMap k B (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k q hq)).map
          Polynomial.C * Y.val)
    (hDeck : Y.val.map (formalLogRescale ζ) =
      Y.val * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val))) :
    ∃ (H : (Matrix ι ι L)ˣ) (R : Matrix ι ι L),
      (∀ i j n, n ≤ 0 → (R i j).coeff n = 0) ∧
      (∀ i j n, (H.val i j).coeff n =
        ((Y.val j i).coeff 0).coeff ((q : ℤ) * n + (w i).val)) ∧
      H.val * A.map laurentPolynomialToSeriesAtInfinity =
        H.val.map laurentInfinityDerivation +
          ((HahnSeries.C : k →+* L).mapMatrix (Matrix.diagonal phase) + R) * H.val := by
  let A₀ := Aᵀ.map (laurentPolynomialToSeriesAtInfinity (K := k))
  let e := TateDisk.formalLaurentExpand k q hq
  let r := algebraMap k L
  let Λ := Matrix.diagonal (fun j => r (phase j))
  let s (n : ℤ) : L := single n 1
  obtain ⟨C₀, N, hLog, _, hCeq⟩ := exists_infinityLogZeroFrame hq (A₀.map e) phase Y hY
  obtain ⟨F, hF⟩ := exists_formalLaurentPrefactor_of_diagonalCoverFrame hq ζ hζ
    (fun j => (w j).val) Y (by simpa only [zpow_natCast] using hDeck)
  let W := Matrix.diagonal (fun j => s ((w j).val : ℤ))
  have hC : C₀.val = F.val.map e * W := (Matrix.ext hLog).trans hF
  let Q := F.val * Λ * F.inv
  have hQF : Q * F.val = F.val * Λ := by
    change (F.val * Λ * F.inv) * F.val = _
    rw [mul_assoc, show F.inv * F.val = 1 from F.inv_mul, mul_one]
  have hΛ : Λ.map e = Λ := by
    change (Matrix.diagonal (fun j => r (phase j))).map e = Matrix.diagonal (fun j => r (phase j))
    rw [Matrix.diagonal_map (map_zero e)]
    apply congrArg Matrix.diagonal
    funext j
    change e (algebraMap k L (phase j)) = algebraMap k L (phase j)
    rw [LaurentSeries.algebraMap_apply, C_apply]
    have h := (HahnSeries.embDomain_single :
      e (single (0 : ℤ) (phase j)) = single ((q : ℤ) * 0) (phase j))
    simpa only [mul_zero] using h
  have hW : Λ * W = W * Λ := by
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j => mul_comm _ _)
  have hQ : Q.map e * C₀.val = C₀.val * Λ := by
    have h : Q.map e * F.val.map e = F.val.map e * Λ := calc
      _ = e.mapMatrix (Q * F.val) := (map_mul e.mapMatrix Q F.val).symm
      _ = e.mapMatrix (F.val * Λ) := congrArg e.mapMatrix hQF
      _ = F.val.map e * Λ := (map_mul e.mapMatrix F.val Λ).trans
        (congrArg (F.val.map e * ·) hΛ)
    rw [hC, ← mul_assoc, h, mul_assoc (F.val.map e) Λ W, hW, ← mul_assoc]
  let U := -s (-1) • (A₀ - Q)
  have hs (n : ℤ) : e (s n) = s ((q : ℤ) * n) := HahnSeries.embDomain_single
  have hUMap : U.map e = -s (-(q : ℤ)) • ((A₀.map e) - Q.map e) := by
    apply Matrix.ext
    intro i j
    change e (-s (-1) * (A₀ i j - Q i j)) = _
    rw [map_mul, map_neg, map_sub, hs, mul_neg_one]
    rfl
  have hsInv : -s (-(q : ℤ)) * -s (q : ℤ) = 1 := by
    rw [neg_mul_neg]
    change single (-(q : ℤ)) (1 : k) * single (q : ℤ) (1 : k) = 1
    rw [single_mul_single, neg_add_cancel, one_mul, single_zero_one]
  have hUEuler : r ((q : k)⁻¹) • C₀.val.map laurentEuler + C₀.val * N.map r =
      U.map e * C₀.val := by
    rw [hUMap, smul_mul_assoc, sub_mul, hQ, hCeq, add_sub_cancel_right, smul_smul, hsInv, one_smul]
    rfl
  let M : Matrix ι ι k := Matrix.of (fun i j => if w i = w j then N i j else 0) +
    Matrix.diagonal (fun j => ((w j).val : k) / (q : k))
  have hEuler : F.val.map laurentEuler + F.val * r.mapMatrix M = U * F.val :=
    formalDeckWeight_euler_equation hq w U F.val C₀.val N hC hUEuler
  have hDeriv : -s 1 • F.val.map laurentEuler = F.val.map laurentInfinityDerivation :=
    Matrix.ext fun i j => neg_mul (s 1) (laurentEuler (F.val i j))
  have hsOne : -s 1 * -s (-1) = 1 := by
    rw [neg_mul_neg]
    change single (1 : ℤ) (1 : k) * single (-1 : ℤ) (1 : k) = 1
    rw [single_mul_single, add_neg_cancel, one_mul, single_zero_one]
  have hNormal : A₀ * F.val =
      F.val.map laurentInfinityDerivation + F.val * (Λ + -s 1 • r.mapMatrix M) := by
    have h := congrArg (fun V : Matrix ι ι L => -s 1 • V) hEuler
    change -s 1 • (F.val.map laurentEuler + F.val * r.mapMatrix M) =
      -s 1 • ((-s (-1) • (A₀ - Q)) * F.val) at h
    rw [smul_add, ← Matrix.mul_smul, hDeriv, smul_mul_assoc, smul_smul, hsOne,
      one_smul, sub_mul, hQF] at h
    calc
      A₀ * F.val = (A₀ * F.val - F.val * Λ) + F.val * Λ := (sub_add_cancel _ _).symm
      _ = _ := by rw [← h, mul_add]; abel
  let H := formalRankTransposeUnit F
  let R := -s 1 • r.mapMatrix (Mᵀ)
  refine ⟨H, R, ?_, ?_, ?_⟩
  · intro i j n hn
    change (-s 1 * r (M j i)).coeff n = 0
    rw [neg_mul (s 1) (r (M j i)), coeff_neg]
    change -((s 1 * algebraMap k L (M j i)).coeff n) = 0
    rw [LaurentSeries.algebraMap_apply, C_apply]
    change -((single (1 : ℤ) (1 : k) * single (0 : ℤ) (M j i)).coeff n) = 0
    rw [single_mul_single, add_zero, one_mul, coeff_single_of_ne (by omega), neg_zero]
  · intro i j n
    have hEntry : C₀.val j i = e (F.val j i) * s ((w i).val : ℤ) := by
      rw [hC, Matrix.mul_diagonal]
      rfl
    rw [← hLog j i, hEntry, coeff_mul_single_add, mul_one, TateDisk.formalLaurentExpand_coeff_mul]
    rfl
  · have h := congrArg Matrix.transpose hNormal
    have hM : (r.mapMatrix M)ᵀ = r.mapMatrix (Mᵀ) := rfl
    have hPhase : (HahnSeries.C : k →+* L).mapMatrix (Matrix.diagonal phase) =
        Matrix.diagonal (fun j => r (phase j)) := by
      change (Matrix.diagonal phase).map (HahnSeries.C : k →+* L) = _
      rw [Matrix.diagonal_map (map_zero (HahnSeries.C : k →+* L))]
      exact congrArg Matrix.diagonal (funext fun j => (LaurentSeries.algebraMap_apply k (phase j)).symm)
    change (A₀ * F.val)ᵀ =
      (F.val.map laurentInfinityDerivation + F.val * (Λ + -s 1 • r.mapMatrix M))ᵀ at h
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_add,
      Matrix.diagonal_transpose, Matrix.transpose_smul, hM, ← hPhase] at h
    exact h

end EValuesFactorization
