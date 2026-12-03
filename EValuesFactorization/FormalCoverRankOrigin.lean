import EValuesFactorization.LaurentFourierGauge
import CompanionLaurentShearBasics

/-! The Laurent prefactor's column equation gives the ordinary origin rank gauge. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Matrix

variable {K ι b : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "S" => LaurentSeries K
local notation "C₀" => (HahnSeries.C : K →+* S)

def formalRankTransposeUnit (F : (Matrix ι ι S)ˣ) : (Matrix ι ι S)ˣ where
  val := F.valᵀ
  inv := (↑F⁻¹ : Matrix ι ι S)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- The transpose of the same Laurent prefactor has the row gauge equation
used by the Fourier dimension theorem, with its transposed nilpotent residue. -/
theorem exists_originRankGauge_of_laurentEuler
    (A : Matrix ι ι (LaurentPolynomial K)) (a : b → ℚ) (classOf : ι → b)
    (F : (Matrix ι ι S)ˣ) (N : Matrix ι ι K) (hN : IsNilpotent N)
    (hSupport : ∀ i j, N i j ≠ 0 → a (classOf i) = a (classOf j))
    (hF : F.val.map laurentEuler + F.val *
      (C₀).mapMatrix (N + Matrix.diagonal (fun j => (a (classOf j) : K))) =
        (laurentIntegerMonomial (K := K) 1 • (A.map laurentPolynomialToSeries)ᵀ) * F.val) :
    ∃ (H : (Matrix ι ι S)ˣ),
      H.val = F.valᵀ ∧ IsNilpotent Nᵀ ∧
      Commute Nᵀ (Matrix.diagonal (fun j => (a (classOf j) : K))) ∧
      H.val * A.map laurentPolynomialToSeries =
        H.val.map laurentOrdinaryDerivation +
          (single (-1 : ℤ) (1 : K) •
            (C₀).mapMatrix (Matrix.diagonal (fun j => (a (classOf j) : K)) + Nᵀ)) * H.val := by
  let W : Matrix ι ι K := Matrix.diagonal (fun j => (a (classOf j) : K))
  let B := A.map (laurentPolynomialToSeries (k := K))
  let H := formalRankTransposeUnit F
  have hH : H.val = F.valᵀ := rfl
  have hW : Wᵀ = W := Matrix.diagonal_transpose _
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hN
    exact ⟨n, by rw [← Matrix.transpose_pow, hn, Matrix.transpose_zero]⟩
  · change Nᵀ * W = W * Nᵀ
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change N j i * (a (classOf j) : K) = (a (classOf i) : K) * N j i
    by_cases h : N j i = 0
    · rw [h, zero_mul, mul_zero]
    · rw [hSupport j i h, mul_comm]
  · have hT := congrArg Matrix.transpose hF
    have hEulerMap : (F.val.map laurentEuler)ᵀ =
        laurentIntegerMonomial (K := K) 1 • H.val.map laurentOrdinaryDerivation := by
      exact Matrix.ext fun i j => laurentEuler_eq_coordinate_mul_ordinary (F.val j i)
    have hWMap : ((C₀).mapMatrix (N + W))ᵀ = (C₀).mapMatrix (W + Nᵀ) := by
      change (C₀).mapMatrix (N + W)ᵀ = _
      rw [Matrix.transpose_add, hW, add_comm Nᵀ W]
    change ((F.val.map laurentEuler + F.val * (C₀).mapMatrix (N + W))ᵀ) =
      ((laurentIntegerMonomial (K := K) 1 • Bᵀ) * F.val)ᵀ at hT
    rw [Matrix.transpose_add, Matrix.transpose_mul, hEulerMap, hWMap, ← hH,
      Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose, ← hH] at hT
    rw [Matrix.mul_smul] at hT
    have hOrd := congrArg (fun M : Matrix ι ι S => laurentIntegerMonomial (K := K) (-1) • M) hT
    dsimp only at hOrd
    rw [smul_add, smul_smul, laurentIntegerMonomial_mul, neg_add_cancel,
      laurentIntegerMonomial_zero, one_smul, smul_smul, laurentIntegerMonomial_mul,
      neg_add_cancel, laurentIntegerMonomial_zero, one_smul] at hOrd
    rw [← smul_mul_assoc] at hOrd
    exact hOrd.symm

end EValuesFactorization
