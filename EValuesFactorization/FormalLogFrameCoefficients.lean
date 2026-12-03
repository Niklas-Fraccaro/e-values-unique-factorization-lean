import EValuesFactorization.FormalLogFrameUnit

/-! All logarithmic modes of a horizontal frame use finitely many constant matrix factors. -/

noncomputable section

open StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "S" => LaurentSeries K
local notation "P" => S[X]

local instance formalLogCoefficientCharZero : CharZero S :=
  charZero_of_injective_algebraMap (algebraMap K S).injective

/-- Every log coefficient is obtained from the Laurent prefactor by
right multiplication with one of finitely many constant matrices. -/
theorem exists_finite_formalLogCoefficient_factors (q : ℕ) (hq : q ≠ 0)
    (A : Matrix ι ι S) (Y : Matrix ι ι P) (hDet : Y.det ≠ 0)
    (hD : matrixDerivative (formalLaurentLogDerivation q) Y = A.map Polynomial.C * Y) :
    ∃ (B : ℕ → Matrix ι ι K) (d : ℕ), (∀ n, d ≤ n → B n = 0) ∧
      ∀ n, Y.map (fun p => p.coeff n) =
        Y.map (fun p => p.coeff 0) * (B n).map (algebraMap K S) := by
  obtain ⟨U, hU⟩ := isUnit_formalLogFrame_of_differential q hq A Y hDet hD
  rw [← hU] at hD
  obtain ⟨N, V, hN, hY⟩ := exists_formalCoverLogPrefactor q hq A U hD
  have hBound := hN
  obtain ⟨d, hd⟩ := hBound
  let B (n : ℕ) : Matrix ι ι K := fun i j => (n.factorial : K)⁻¹ * (N ^ n) i j
  let f : K →+* S := algebraMap K S
  have hNS : IsNilpotent (f.mapMatrix N) := hN.map f.mapMatrix
  have hMode (n : ℕ) : Y.map (fun p => p.coeff n) = V.val * (B n).map f := by
    rw [← hU, hY]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    apply Finset.sum_congr rfl
    intro l _
    change V.val i l * (finiteLogMatrixExponential (f.mapMatrix N) l j).coeff n = V.val i l * f (B n l j)
    rw [finiteLogMatrixExponential_coeff (f.mapMatrix N) hNS]
    have hPower : (f.mapMatrix N) ^ n = f.mapMatrix (N ^ n) := (map_pow f.mapMatrix N n).symm
    rw [hPower]
    change V.val i l * ((n.factorial : S)⁻¹ * f ((N ^ n) l j)) =
      V.val i l * f ((n.factorial : K)⁻¹ * (N ^ n) l j)
    rw [map_mul, map_inv₀, map_natCast]
  have hBzero : B 0 = 1 := by
    apply Matrix.ext
    intro i j
    simp [B]
  have hZero : Y.map (fun p => p.coeff 0) = V.val := by
    rw [hMode 0, hBzero]
    change V.val * f.mapMatrix 1 = V.val
    rw [map_one, mul_one]
  refine ⟨B, d, ?_, ?_⟩
  · intro n hn
    have hPow : N ^ n = 0 := pow_eq_zero_of_le hn hd
    apply Matrix.ext
    intro i j
    simp [B, hPow]
  · intro n
    rw [hMode n, hZero]

end EValuesFactorization
