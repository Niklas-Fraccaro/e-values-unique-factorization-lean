import EValuesFactorization.FourierSourceKummer
import EValuesFactorization.RationalFourierRankBaseChange

/-! The two formal Fourier gauges are transported by the same scalar Kummer twist. -/

noncomputable section

open HahnSeries LaurentPolynomial StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "P" => LaurentPolynomial K
local notation "S" => LaurentSeries K
local notation "C₀" => (HahnSeries.C : K →+* S)

private theorem mapMatrix_scalar {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (c : R) : φ.mapMatrix (Matrix.scalar ι c) = Matrix.scalar ι (φ c) := by
  ext i j : 1
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private theorem map_fourierKummerTwist (ev : P →+* S) (A : Matrix ι ι P) (c : K) :
    ev.mapMatrix (fourierKummerTwist c A) =
      ev.mapMatrix A + Matrix.scalar ι (ev (LaurentPolynomial.C c * T (-1))) := by
  rw [fourierKummerTwist, map_add, mapMatrix_scalar]

private theorem kummer_origin (c : K) :
    laurentPolynomialToSeries (LaurentPolynomial.C c * T (-1)) = single (-1 : ℤ) c := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, laurentPolynomialToSeries_single]

private theorem kummer_infinity (c : K) :
    laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.C c * T (-1)) = single (1 : ℤ) c := by
  apply HahnSeries.ext
  funext n
  rw [← LaurentPolynomial.single_eq_C_mul_T, laurentPolynomialToSeriesAtInfinity_coeff]
  rw [Finsupp.single_apply, HahnSeries.coeff_single]
  by_cases hn : n = 1
  · subst n
    simp
  · have hneg : (-n : ℤ) ≠ -1 := by omega
    simp only [if_neg hn, if_neg hneg, if_neg (Ne.symm hn), if_neg (Ne.symm hneg)]

private theorem kummer_originResidue (c : K) :
    single (-1 : ℤ) (1 : K) • (C₀).mapMatrix (Matrix.scalar ι c) = Matrix.scalar ι (single (-1 : ℤ) c) := by
  rw [mapMatrix_scalar, HahnSeries.C_apply]
  ext i j : 1
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h, HahnSeries.single_mul_single]

/-- Moving the diagonal exponents off the integers makes each shifted
indicial matrix invertible, including its commuting nilpotent part. -/
theorem isUnit_kummerShiftedResidue (w : ι → K) (N : Matrix ι ι K) (hN : IsNilpotent N)
    (hComm : Commute N (Matrix.diagonal w)) (c : K)
    (hNoninteger : ∀ i (z : ℤ), w i + c ≠ (z : K)) (z : ℤ) :
    IsUnit (Matrix.scalar ι (z : K) + ((Matrix.diagonal w + N) + Matrix.scalar ι c)) := by
  let d (i : ι) := (z : K) + w i + c
  have hd (i : ι) : d i ≠ 0 := by
    intro h
    apply hNoninteger i (-z)
    rw [Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right (by simpa only [d, add_assoc] using h)
  let u : (ι → K)ˣ := {
    val := d
    inv := fun i => (d i)⁻¹
    val_inv := funext fun i => mul_inv_cancel₀ (hd i)
    inv_val := funext fun i => inv_mul_cancel₀ (hd i) }
  let D := Matrix.scalar ι (z : K) + Matrix.diagonal w + Matrix.scalar ι c
  have hD : D = Matrix.diagonal d := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp only [D, Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, d]
    · simp only [D, Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, add_zero]
  have hUnit : IsUnit D := by
    rw [hD]
    exact Matrix.isUnit_diagonal.mpr u.isUnit
  have hND : Commute N D :=
    ((Matrix.scalar_commute _ (fun x => Commute.all _ x) N).symm.add_right hComm).add_right
      (Matrix.scalar_commute _ (fun x => Commute.all _ x) N).symm
  have hEq : Matrix.scalar ι (z : K) + ((Matrix.diagonal w + N) + Matrix.scalar ι c) = D + N := by
    dsimp only [D]
    abel
  rw [hEq]
  exact hN.isUnit_add_left_of_commute hUnit hND

/-- The origin and infinity gauges of the original connection also give
formal gauges for its scalar Kummer twist. -/
theorem kummerTwisted_formalGauges
    (A : Matrix ι ι P) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (M₀ Minf : Matrix ι ι K) (Rinf : Matrix ι ι S) (c : K)
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * A.map (laurentPolynomialToSeries (k := K)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀) * H₀.val)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val) :
    ∃ R : Matrix ι ι S,
      (∀ i j n, n ≤ 0 → (R i j).coeff n = 0) ∧
      H₀.val * (fourierKummerTwist c A).map (laurentPolynomialToSeries (k := K)) =
        H₀.val.map laurentOrdinaryDerivation +
          (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix (M₀ + Matrix.scalar ι c)) * H₀.val ∧
      Hinf.val * (fourierKummerTwist c A).map (laurentPolynomialToSeriesAtInfinity (K := K)) =
        Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + R) * Hinf.val := by
  let R := Rinf + Matrix.scalar ι (single (1 : ℤ) c)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i j k hk
    have hne : k ≠ 1 := by omega
    change (Rinf i j + Matrix.scalar ι (single (1 : ℤ) c) i j).coeff k = 0
    rw [HahnSeries.coeff_add, hRinf i j k hk, zero_add]
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, hne, Ne.symm hne]
  · change H₀.val * (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (fourierKummerTwist c A) = _
    rw [map_fourierKummerTwist]
    change H₀.val * (A.map (laurentPolynomialToSeries (k := K)) +
      Matrix.scalar ι (laurentPolynomialToSeries (LaurentPolynomial.C c * T (-1)))) = _
    rw [kummer_origin, mul_add, hG₀, map_add,
      smul_add, kummer_originResidue, add_mul, ← add_assoc]
    rw [← (Matrix.scalar_commute (single (-1 : ℤ) c : S) (fun x => Commute.all _ x) H₀.val).eq]
  · change Hinf.val * (laurentPolynomialToSeriesAtInfinity (K := K)).toRingHom.mapMatrix (fourierKummerTwist c A) = _
    rw [map_fourierKummerTwist]
    change Hinf.val * (A.map (laurentPolynomialToSeriesAtInfinity (K := K)) +
      Matrix.scalar ι (laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.C c * T (-1)))) = _
    rw [kummer_infinity, mul_add, hGinf]
    change _ = _ + ((C₀).mapMatrix Minf + (Rinf + Matrix.scalar ι (single (1 : ℤ) c))) * Hinf.val
    simp only [add_mul, ← (Matrix.scalar_commute (single (1 : ℤ) c : S)
      (fun x => Commute.all _ x) Hinf.val).eq]
    abel

/-- A scalar Kummer twist changes the indicial residue by the scalar and
adds a term of strictly positive order at infinity. The original gauges
therefore compute the Fourier rank of the twisted system. -/
theorem rationalFourier_finrank_of_kummerTwistedFormalGauges
    (A : Matrix ι ι P) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (M₀ Minf : Matrix ι ι K) (Rinf : Matrix ι ι S) (c : K)
    (hM₀ : ∀ n : ℤ, IsUnit (Matrix.scalar ι (n : K) + (M₀ + Matrix.scalar ι c)))
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * A.map (laurentPolynomialToSeries (k := K)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀) * H₀.val)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val) :
    FiniteDimensional (RatFunc K) (RationalFourierSpace (fourierKummerTwist c A)) ∧
      Module.finrank (RatFunc K) (RationalFourierSpace (fourierKummerTwist c A)) = Fintype.card ι := by
  obtain ⟨R, hR, hOrigin, hInfinity⟩ :=
    kummerTwisted_formalGauges A H₀ Hinf M₀ Minf Rinf c hRinf hG₀ hGinf
  exact rationalFourier_finrank_of_formalGauges (fourierKummerTwist c A) H₀ Hinf
    (M₀ + Matrix.scalar ι c) Minf R hM₀ hR hOrigin hInfinity

end EValuesFactorization
