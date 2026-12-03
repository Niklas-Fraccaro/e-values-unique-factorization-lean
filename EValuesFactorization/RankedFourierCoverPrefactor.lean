import EValuesFactorization.NumberFieldTameCoverPrefactorArithmetic
import EValuesFactorization.RankedFourierCoverSource
import EValuesFactorization.RationalFourierDualRank

/-! Identification of the ranked source with the original deck prefactor. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries K
local notation "B" => L[X]
local notation "C" => (HahnSeries.C : K →+* L)

local instance rankedCoverPrefactorCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap K L).injective

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Literal extraction of every deck coefficient keeps the same Laurent
prefactor and logarithmic generator as the ramified factorization. -/
theorem eq_logFrame_of_literalDeckCoefficients
    {q : ℕ} (hq : 0 < q) (w : ι → Fin q)
    (F : Matrix ι ι L) (N : Matrix ι ι K) (hNil : IsNilpotent N)
    (hWeight : ∀ i j, N i j ≠ 0 → w i = w j)
    (Y p : Matrix ι ι B)
    (hY : Y = ((F.map (TateDisk.formalLaurentExpand K q hq)) *
        Matrix.diagonal (fun j => single ((w j).val : ℤ) 1)).map Polynomial.C *
      finiteLogMatrixExponential (N.map (algebraMap K L)))
    (hLiteral : ∀ i j d n, ((p i j).coeff d).coeff n =
      ((Y i j).coeff d).coeff ((q : ℤ) * n + (w j).val)) :
    p = F.map Polynomial.C * finiteLogMatrixExponential (C.mapMatrix N) := by
  let e := TateDisk.formalLaurentExpand K q hq
  let D : Matrix ι ι L := Matrix.diagonal fun j => single ((w j).val : ℤ) 1
  let M (k : ℕ) := (k.factorial : K)⁻¹ • N ^ k
  have hConstant (c : K) : e (C c) = C c := by
    rw [HahnSeries.C_apply]
    change (TateDisk.formalLaurentExpand K q hq) (single 0 c) = single 0 c
    rw [TateDisk.formalLaurentExpand]
    change HahnSeries.embDomain _ (single 0 c) = single 0 c
    rw [HahnSeries.embDomain_single]
    change single ((q : ℤ) * 0) c = single 0 c
    rw [mul_zero]
  have hCommute : Commute D (C.mapMatrix N : Matrix ι ι L) := by
    change D * C.mapMatrix N = C.mapMatrix N * D
    apply Matrix.ext
    intro i j
    change (Matrix.diagonal (fun l => single ((w l).val : ℤ) 1) * C.mapMatrix N : Matrix ι ι L) i j =
      (C.mapMatrix N * Matrix.diagonal (fun l => single ((w l).val : ℤ) 1) : Matrix ι ι L) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    change single ((w i).val : ℤ) (1 : K) * C (N i j) =
      C (N i j) * single ((w j).val : ℤ) 1
    by_cases hz : N i j = 0
    · rw [hz, map_zero, mul_zero, zero_mul]
    · rw [hWeight i j hz, mul_comm]
  have hPower (k : ℕ) : C.mapMatrix (M k) =
      (k.factorial : L)⁻¹ • (C.mapMatrix N : Matrix ι ι L) ^ k := by
    rw [← map_pow (C.mapMatrix (m := ι))]
    apply Matrix.ext
    intro i j
    change C ((k.factorial : K)⁻¹ * (N ^ k) i j) =
      (k.factorial : L)⁻¹ * C ((N ^ k) i j)
    rw [map_mul, map_inv₀, map_natCast]
  have hMode (k : ℕ) : Y.map (fun f => f.coeff k) = (F * C.mapMatrix (M k)).map e * D := by
    have hMap : N.map (algebraMap K L) = C.mapMatrix N :=
      Matrix.ext fun i j => LaurentSeries.algebraMap_apply K (N i j)
    rw [hY, hMap, sourceLogFrame_coeff_of_finiteLogMatrixExponential _ N hNil k]
    change (F.map e * D) * C.mapMatrix (M k) = _
    have hConstMatrix : (C.mapMatrix (M k)).map e = C.mapMatrix (M k) :=
      Matrix.ext fun i j => hConstant (M k i j)
    have hCommuteMode : D * C.mapMatrix (M k) = C.mapMatrix (M k) * D := by
      rw [hPower, Matrix.mul_smul, Matrix.smul_mul, (hCommute.pow_right k).eq]
    rw [Matrix.map_mul, hConstMatrix, mul_assoc, hCommuteMode, mul_assoc]
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro t
  ext n
  rw [hLiteral]
  have h := congrArg (fun A : Matrix ι ι L =>
    (A i j).coeff ((q : ℤ) * n + (w j).val)) (hMode t)
  change ((Y i j).coeff t).coeff ((q : ℤ) * n + (w j).val) =
    (((F * C.mapMatrix (M t)).map e * D) i j).coeff ((q : ℤ) * n + (w j).val) at h
  rw [Matrix.mul_diagonal, HahnSeries.coeff_mul_single_add, mul_one, Matrix.map_apply,
    TateDisk.formalLaurentExpand_coeff_mul] at h
  rw [h]
  exact (congrArg (fun A : Matrix ι ι L => (A i j).coeff n)
    (sourceLogFrame_coeff_of_finiteLogMatrixExponential F N hNil t)).symm

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 850000 in
/-- A ranked deck source retains exactly the Laurent prefactor of the
original origin frame, including all its logarithmic coefficients. -/
theorem exists_rankedFourierLaurentLogFrame_of_coverDeckFrames
    {d q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) q) (hζi : IsPrimitiveRoot (ζi : K) qi)
    (w : Fin (d + 1) → Fin q) (wi : Fin (d + 1) → Fin qi)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (LaurentPolynomial K)) (phase : Fin (d + 1) → K)
    (Y₀ Yinf : (Matrix (Fin (d + 1)) (Fin (d + 1)) B)ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : K) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand K q hq)).map Polynomial.C) * Y₀.val)
    (hD₀ : Y₀.val.map (formalLogRescale ζ) =
      Y₀.val * Matrix.diagonal (fun j => algebraMap K B ((ζ : K) ^ (w j).val)))
    (hYinf : matrixDerivative (formalInfinityLaurentLogDerivation qi) Yinf.val +
      Yinf.val * Matrix.diagonal (fun j => algebraMap K B (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand K qi hqi)).map
          Polynomial.C * Yinf.val)
    (hDinf : Yinf.val.map (formalLogRescale ζi) =
      Yinf.val * Matrix.diagonal (fun j => algebraMap K B ((ζi : K) ^ (wi j).val))) :
    ∃ (frame : RankedFourierLaurentLogFrame K (Fin q) d) (c : ℚ),
      frame.connection = fourierKummerTwist (c : K) A ∧ frame.classOf = w ∧
      frame.exponent = (fun j => (j.val : ℚ) / (q : ℚ) + c) ∧
      (∀ i j t n, ((frame.logFrame i j).coeff t).coeff n =
        ((Y₀.val i j).coeff t).coeff ((q : ℤ) * n + (w j).val)) ∧
      (∀ i j, frame.logGenerator i j ≠ 0 → w i = w j) ∧
      Y₀.val = ((frame.prefactor.val.map (TateDisk.formalLaurentExpand K q hq)) *
          Matrix.diagonal (fun j => single ((w j).val : ℤ) 1)).map Polynomial.C *
        finiteLogMatrixExponential (frame.logGenerator.map (algebraMap K L)) ∧
      (FiniteDimensional (RatFunc K) (RationalFourierSpace (-frame.connectionᵀ)) ∧
        Module.finrank (RatFunc K) (RationalFourierSpace (-frame.connectionᵀ)) = Fintype.card (Fin (d + 1))) := by
  obtain ⟨p, c, hp, _, hNoninteger, hRank, hSource⟩ :=
    exists_rankedFourierSource_of_coverDeckFrames hq hqi ζ ζi hζ hζi w wi A phase Y₀ Yinf hY₀ hD₀ hYinf hDinf
  obtain ⟨F, N, hNil, hWeight, hExp, hEuler⟩ :=
    exists_formalCoverEulerPrefactor_of_deckFrame hq ζ hζ w _ Y₀ hY₀ hD₀
  let frame : RankedFourierLaurentLogFrame K (Fin q) d := {
    connection := fourierKummerTwist (c : K) A
    rank := hRank
    classOf := w
    exponent := fun j => (j.val : ℚ) / (q : ℚ) + c
    distinctExponents := by
      intro i j hij r
      rw [add_sub_add_right_eq_sub]
      exact deckFractions_distinct hq hij r
    nonintegerExponents := hNoninteger
    logFrame := p
    prefactor := F
    logGenerator := N
    nilpotentGenerator := hNil
    logFactorization := eq_logFrame_of_literalDeckCoefficients hq w F.val N hNil hWeight Y₀.val p hExp hp
    sourceEquation := hSource }
  refine ⟨frame, c, rfl, rfl, rfl, hp, hWeight, hExp, ?_⟩
  let a (j : Fin q) : ℚ := (j.val : ℚ) / (q : ℚ)
  have hCast (j : Fin q) : (a j : K) = (j.val : K) / (q : K) := by
    simp [a, Rat.cast_div]
  have hSupport (i j : Fin (d + 1)) (h : N i j ≠ 0) : a (w i) = a (w j) := by
    rw [hWeight i j h]
  have hOrigin : F.val.map laurentEuler + F.val * C.mapMatrix
      (N + Matrix.diagonal (fun j => (a (w j) : K))) =
        (laurentIntegerMonomial (K := K) 1 • (A.map laurentPolynomialToSeries)ᵀ) * F.val := by
    have hScalar (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
        C.mapMatrix M = M.map (algebraMap K L) :=
      Matrix.ext fun i j => (LaurentSeries.algebraMap_apply K (M i j)).symm
    rw [hScalar]
    change _ = (single (1 : ℤ) (1 : K) • (A.map laurentPolynomialToSeries)ᵀ) * F.val
    simpa only [hCast] using hEuler
  obtain ⟨H₀, _, hNilTransposed, hCommute, hOriginGauge⟩ :=
    exists_originRankGauge_of_laurentEuler A a w F N hNil hSupport hOrigin
  obtain ⟨Hinf, Rinf, hRinf, _, hInfinityGauge⟩ :=
    exists_infinityRankGauge_of_deckFrame hqi ζi hζi wi A phase Yinf hYinf hDinf
  let M₀ := Matrix.diagonal (fun j => (a (w j) : K)) + Nᵀ
  have hNonintegerK (j : Fin (d + 1)) (r : ℤ) : (a (w j) : K) + (c : K) ≠ (r : K) := by
    intro h
    apply hNoninteger (w j) r
    exact_mod_cast h
  obtain ⟨R, hR, hOriginTwist, hInfinityTwist⟩ :=
    kummerTwisted_formalGauges A H₀ Hinf M₀ (Matrix.diagonal phase) Rinf (c : K)
      hRinf hOriginGauge hInfinityGauge
  exact rationalFourier_finrank_of_dualFormalGauges (fourierKummerTwist (c : K) A) H₀ Hinf
    (M₀ + Matrix.scalar _ (c : K)) (Matrix.diagonal phase) R
    (isUnit_kummerShiftedResidue _ Nᵀ hNilTransposed hCommute (c : K) hNonintegerK)
    hR hOriginTwist hInfinityTwist

end EValuesFactorization
