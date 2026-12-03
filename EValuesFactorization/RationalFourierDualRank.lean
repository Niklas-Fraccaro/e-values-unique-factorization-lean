import EValuesFactorization.RationalFourierRankBaseChange

/-! The two local Fourier gauges pass to the dual connection. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

/-- Transpose of a matrix together with the transpose of its inverse. -/
def transposeMatrixUnit {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (H : (Matrix ι ι R)ˣ) : (Matrix ι ι R)ˣ where
  val := H.valᵀ
  inv := (↑H⁻¹ : Matrix ι ι R)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "P" => LaurentPolynomial K
local notation "S" => LaurentSeries K
local notation "C₀" => (HahnSeries.C : K →+* S)

private theorem inverseTranspose_laurentDerivative_transport
    (δ : Derivation K S S) (H : (Matrix ι ι S)ˣ) (A B : Matrix ι ι S)
    (hH : H.val * A = H.val.map δ + B * H.val) :
    (transposeMatrixUnit H⁻¹).val * (-Aᵀ) =
      (transposeMatrixUnit H⁻¹).val.map δ + (-Bᵀ) * (transposeMatrixUnit H⁻¹).val := by
  let Q : Matrix ι ι S := ↑H⁻¹
  have hMul : (H.val * Q).map δ = H.val.map δ * Q + H.val * Q.map δ := by
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hdOne : (1 : Matrix ι ι S).map δ = 0 := by
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Derivation.map_one_eq_zero]
  have hHQ : H.val * Q = 1 := H.mul_inv
  rw [hHQ, hdOne] at hMul
  have hNeg : H.val * Q.map δ = -(H.val.map δ * Q) := eq_neg_of_add_eq_zero_right hMul.symm
  have hEq : Q.map δ + Q * (-B) = (-A) * Q := by
    apply H.isUnit.mul_left_cancel
    change H.val * (Q.map δ + Q * (-B)) = H.val * ((-A) * Q)
    rw [mul_add, hNeg, ← mul_assoc H.val Q, hHQ, one_mul, ← mul_assoc H.val (-A), Matrix.mul_neg,
      hH, Matrix.neg_mul, add_mul, mul_assoc B, hHQ, mul_one, neg_add]
    try abel
  have ht := congrArg Matrix.transpose hEq
  change (Q.map δ + Q * -B)ᵀ = ((-A) * Q)ᵀ at ht
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_neg] at ht
  exact ht.symm

/-- The inverse-transpose Laurent gauges compute the generic Fourier rank
of the dual of the original Laurent system. -/
theorem rationalFourier_finrank_of_dualFormalGauges
    (A : Matrix ι ι P) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (M₀ Minf : Matrix ι ι K) (Rinf : Matrix ι ι S)
    (hM₀ : ∀ n : ℤ, IsUnit (Matrix.scalar ι (n : K) + M₀))
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * A.map (laurentPolynomialToSeries (k := K)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀) * H₀.val)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val) :
    FiniteDimensional (RatFunc K) (RationalFourierSpace (-Aᵀ)) ∧
      Module.finrank (RatFunc K) (RationalFourierSpace (-Aᵀ)) = Fintype.card ι := by
  apply rationalFourier_finrank_of_formalGauges (-Aᵀ)
    (transposeMatrixUnit H₀⁻¹) (transposeMatrixUnit Hinf⁻¹) (-M₀ᵀ) (-Minfᵀ) (-Rinfᵀ)
  · intro n
    have hShift : Matrix.scalar ι (n : K) + (-M₀ᵀ) = -(Matrix.scalar ι ((-n : ℤ) : K) + M₀)ᵀ := by
      ext i j : 1
      change Matrix.scalar ι (n : K) i j + (-M₀ j i) =
        -(Matrix.scalar ι ((-n : ℤ) : K) j i + M₀ j i)
      by_cases h : i = j
      · subst j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Int.cast_neg, neg_add_rev, neg_neg]
        exact add_comm _ _
      · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), zero_add]
    rw [hShift]
    simpa only [transposeMatrixUnit, IsUnit.unit_spec] using
      (transposeMatrixUnit (hM₀ (-n)).unit).isUnit.neg
  · intro i j n hn
    change (-(Rinf j i)).coeff n = 0
    rw [HahnSeries.coeff_neg, hRinf j i n hn, neg_zero]
  · let δ : Derivation K S S := laurentOrdinaryDerivation (k := K)
    have h := inverseTranspose_laurentDerivative_transport δ H₀
      (A.map (laurentPolynomialToSeries (k := K))) (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀) hG₀
    have hA : (-Aᵀ).map (laurentPolynomialToSeries (k := K)) = -(A.map (laurentPolynomialToSeries (k := K)))ᵀ := by
      ext i j : 1
      simp
    have hB : single (-1 : ℤ) (1 : K) • (C₀).mapMatrix (-M₀ᵀ) =
        -(single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀)ᵀ := by
      ext i j : 1
      simp [Matrix.smul_apply, smul_eq_mul]
      exact map_neg (HahnSeries.single.addMonoidHom (-1 : ℤ)) _
    rw [hA, hB]
    exact h
  · let δ : Derivation K S S := laurentInfinityDerivation (K := K)
    have h := inverseTranspose_laurentDerivative_transport δ Hinf
      (A.map (laurentPolynomialToSeriesAtInfinity (K := K))) ((C₀).mapMatrix Minf + Rinf) hGinf
    have hA : (-Aᵀ).map (laurentPolynomialToSeriesAtInfinity (K := K)) =
        -(A.map (laurentPolynomialToSeriesAtInfinity (K := K)))ᵀ := by
      ext i j : 1
      simp
    have hB : (C₀).mapMatrix (-Minfᵀ) + (-Rinfᵀ) = -((C₀).mapMatrix Minf + Rinf)ᵀ := by
      ext i j : 1
      simp
      rw [show (single (0 : ℤ) (-Minf j i) : S) = -single (0 : ℤ) (Minf j i) from
        map_neg (HahnSeries.single.addMonoidHom (0 : ℤ)) _]
      exact add_comm _ _
    rw [hA, hB]
    exact h

end EValuesFactorization
