import EValuesFactorization.FormalInfinityCoefficientField
import EValuesFactorization.LaurentGaugeFiltration

/-! Literal Laurent-polynomial connections give finite fields for the deck frames. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
  [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]
local notation "R" => RatFunc k

omit [CharZero k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] in
private def rationalPowerEval (q : ℕ) : LaurentPolynomial k →+* R :=
  LaurentPolynomial.eval₂ (algebraMap k R)
    (Units.mk0 ((RatFunc.X : R) ^ q) (pow_ne_zero _ RatFunc.X_ne_zero))

omit [CharZero k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 850000 in
private theorem rationalPowerEval_coe {q : ℕ} (hq : 0 < q) (f : LaurentPolynomial k) :
    ((rationalPowerEval q f : R) : L) =
      TateDisk.formalLaurentExpand k q hq (laurentPolynomialToSeries f) := by
  let e := TateDisk.formalLaurentExpand k q hq
  let r := algebraMap R L
  change r (rationalPowerEval q f) = e (laurentPolynomialToSeries f)
  induction f using LaurentPolynomial.induction_on' with
  | add p f hp hf =>
    rw [map_add, map_add r, map_add, map_add e, hp, hf]
  | C_mul_T n c =>
    change r (LaurentPolynomial.eval₂ (algebraMap k R)
      (Units.mk0 ((RatFunc.X : R) ^ q) (pow_ne_zero _ RatFunc.X_ne_zero))
        (LaurentPolynomial.C c * LaurentPolynomial.T n)) = _
    rw [LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul r, map_zpow₀,
      map_pow r, ← LaurentPolynomial.single_eq_C_mul_T, laurentPolynomialToSeries_single]
    have hR : r (RatFunc.X : R) = single (1 : ℤ) 1 := RatFunc.coe_X
    have hE : e (single n c) = single ((q : ℤ) * n) c := HahnSeries.embDomain_single
    have hConst : r (algebraMap k R c) = single (0 : ℤ) c :=
      (RatFunc.coe_C c).trans (C_apply c)
    rw [hR, hE, hConst, ← zpow_natCast, ← zpow_mul, ← RatFunc.single_zpow,
      single_mul_single, zero_add, mul_one]

set_option maxHeartbeats 850000 in
/-- A phase-diagonal formal frame has a finite field containing the
Laurent coefficients of every polynomial logarithm in it. -/
theorem exists_finiteCoefficientField_of_diagonalInfinityFrame
    {q : ℕ} (hq : 0 < q) (A : Matrix ι ι R) (phase : ι → k) (Y : Matrix ι ι B)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation q) Y +
      Y * Matrix.diagonal (fun j => algebraMap k B (phase j)) = A.map (fun x => Polynomial.C (x : L)) * Y) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      ∀ i j d n, ((Y i j).coeff d).coeff n ∈ F := by
  classical
  let D := formalInfinityLaurentLogDerivation (k := k) q
  have hField (j : ι) : ∃ G : IntermediateField ℚ k, FiniteDimensional ℚ G ∧
      ∀ i d n, ((Y i j).coeff d).coeff n ∈ G := by
    let Z : Matrix ι ι B := fun i _ => Y i j
    have hZ : matrixDerivative D Z + phase j • Z = A.map (fun x => Polynomial.C (x : L)) * Z := by
      apply Matrix.ext
      intro i l
      have h := congrArg (fun M : Matrix ι ι B => M i j) hY
      change D (Y i j) + (Y * Matrix.diagonal (fun j => algebraMap k B (phase j))) i j =
        ∑ m, Polynomial.C (A i m : L) * Y m j at h
      rw [Matrix.mul_diagonal, mul_comm (Y i j)] at h
      change D (Y i j) + phase j • Y i j = ∑ m, Polynomial.C (A i m : L) * Y m j
      rw [Algebra.smul_def]
      exact h
    obtain ⟨G, hG, hCoeff⟩ := exists_infinityLogCoefficientField q hq Z A (phase j) hZ
    exact ⟨G, hG, fun i d n => hCoeff i j d n⟩
  choose G hG hCoeff using hField
  letI (j : ι) : FiniteDimensional ℚ (G j) := hG j
  refine ⟨⨆ j, G j, inferInstance, ?_⟩
  intro i j d n
  have hj : G j ≤ ⨆ j, G j := le_iSup G j
  exact hj (hCoeff j i d n)

/-- In the reciprocal coordinate the power-expanded Laurent connection
has coefficients in the rational parameter field. -/
theorem exists_finiteCoefficientField_of_coverInfinityFrame
    {q : ℕ} (hq : 0 < q) (A : Matrix ι ι (LaurentPolynomial k)) (phase : ι → k) (Y : Matrix ι ι B)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation q) Y +
      Y * Matrix.diagonal (fun j => algebraMap k B (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k q hq)).map
          Polynomial.C * Y) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      ∀ i j d n, ((Y i j).coeff d).coeff n ∈ F := by
  apply exists_finiteCoefficientField_of_diagonalInfinityFrame hq
    ((Aᵀ).map (fun a => rationalPowerEval q (LaurentPolynomial.invert a))) phase Y
  have hMap : (((Aᵀ).map (fun a => rationalPowerEval q (LaurentPolynomial.invert a))).map
      (fun x => Polynomial.C (x : L))) =
      ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C :=
    Matrix.ext fun i j => congrArg Polynomial.C (rationalPowerEval_coe hq (LaurentPolynomial.invert (A j i)))
  rwa [hMap]

set_option maxHeartbeats 850000 in
/-- Multiplication by the monomial converting Euler to ordinary
differentiation shows the same finite coefficient field property at zero. -/
theorem exists_finiteCoefficientField_of_coverOriginFrame
    {q : ℕ} (hq : 0 < q) (A : Matrix ι ι (LaurentPolynomial k)) (Y : Matrix ι ι B)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      ∀ i j d n, ((Y i j).coeff d).coeff n ∈ F := by
  let E := TateDisk.formalLaurentExpand k q hq
  let U := single (1 : ℤ) (1 : k) • (A.map (laurentPolynomialToSeries (k := k)))ᵀ
  let M := (Aᵀ).map fun f => -((RatFunc.X : R) ^ q) * rationalPowerEval q (LaurentPolynomial.T 1 * f)
  have hMap (i j : ι) : (M i j : L) = -(single (q : ℤ) (1 : k)) * E (U i j) := by
    let r := algebraMap R L
    change r (-((RatFunc.X : R) ^ q) * rationalPowerEval q (LaurentPolynomial.T 1 * A j i)) =
      -(single (q : ℤ) (1 : k)) * E (single (1 : ℤ) (1 : k) * laurentPolynomialToSeries (A j i))
    have hx : r ((RatFunc.X : R) ^ q) = single (q : ℤ) (1 : k) := by
      rw [← zpow_natCast, map_zpow₀, show r (RatFunc.X : R) = single (1 : ℤ) 1 from RatFunc.coe_X,
        ← RatFunc.single_zpow]
    have hy : r (rationalPowerEval q (LaurentPolynomial.T 1 * A j i)) =
        E (laurentPolynomialToSeries (LaurentPolynomial.T 1 * A j i)) :=
      rationalPowerEval_coe hq _
    have hT : laurentPolynomialToSeries (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial k) =
        single (1 : ℤ) (1 : k) := laurentPolynomialToSeries_single 1 1
    rw [map_mul r, map_neg r, hx, hy, map_mul laurentPolynomialToSeries, hT]
  apply exists_finiteCoefficientField_of_diagonalInfinityFrame hq M (fun _ => 0) Y
  rw [map_zero (algebraMap k B), Matrix.diagonal_zero, mul_zero, add_zero]
  apply Matrix.ext
  intro i j
  change -Polynomial.C (single (q : ℤ) (1 : k)) * formalLaurentLogDerivation q (Y i j) =
    ∑ l, Polynomial.C (M i l : L) * Y l j
  have h := congrArg (fun Z : Matrix ι ι B => Z i j) hY
  change formalLaurentLogDerivation q (Y i j) =
    ∑ l, Polynomial.C (E (U i l)) * Y l j at h
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hMap, map_mul Polynomial.C, map_neg Polynomial.C, mul_assoc]

end EValuesFactorization
