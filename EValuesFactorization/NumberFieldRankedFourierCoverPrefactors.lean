import EValuesFactorization.NumberFieldRankedFourierCoverSource
import EValuesFactorization.RankedFourierCoverPrefactor
import EValuesFactorization.RankedFourierDualPrefactor

/-! The deck prefactor and its dual on one finite coefficient field. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] {d : ℕ}

local notation "I" => Fin (d + 1)
local notation "B" f:max => (LaurentSeries f)[X]

local instance numberFieldDeckPrefactorCharZero : CharZero (LaurentSeries k) :=
  charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective

omit [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] in
set_option synthInstance.maxHeartbeats 85000 in
/-- The literal mode-zero coefficients determine the same Laurent prefactor
as any prescribed factorization of the origin deck frame. -/
theorem map_laurentPrefactor_eq_of_deckFactorization
    {K : Type*} [Field K] (e : K →+* k) {q : ℕ} (hq : 0 < q) (w : I → Fin q)
    (Y : Matrix I I (B k)) (P : Matrix I I K⸨X⸩) (F : Matrix I I k⸨X⸩)
    (N : Matrix I I k) (hNil : IsNilpotent N)
    (hLiteral : ∀ i j n, e ((P i j).coeff n) =
      ((Y i j).coeff 0).coeff ((q : ℤ) * n + (w j).val))
    (hY : Y = ((F.map (TateDisk.formalLaurentExpand k q hq)) *
        Matrix.diagonal (fun j => single ((w j).val : ℤ) 1)).map Polynomial.C *
      finiteLogMatrixExponential (N.map (algebraMap k k⸨X⸩))) :
    P.map (laurentSeriesMap e) = F := by
  let expand := TateDisk.formalLaurentExpand k q hq
  let D : Matrix I I k⸨X⸩ := Matrix.diagonal fun j => single ((w j).val : ℤ) 1
  have hConstant : N.map (algebraMap k k⸨X⸩) = (HahnSeries.C : k →+* k⸨X⸩).mapMatrix N :=
    Matrix.ext fun i j => LaurentSeries.algebraMap_apply k (N i j)
  have hMode : Y.map (fun f => f.coeff 0) = F.map expand * D := by
    rw [hY, hConstant]
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, map_one, mul_one] using
      sourceLogFrame_coeff_of_finiteLogMatrixExponential (F.map expand * D) N hNil 0
  apply Matrix.ext
  intro i j
  ext n
  rw [Matrix.map_apply, laurentSeriesMap_coeff, hLiteral]
  have h := congrArg (fun M : Matrix I I k⸨X⸩ =>
    (M i j).coeff ((q : ℤ) * n + (w j).val)) hMode
  change ((Y i j).coeff 0).coeff ((q : ℤ) * n + (w j).val) =
    ((F.map expand * D) i j).coeff ((q : ℤ) * n + (w j).val) at h
  rw [Matrix.mul_diagonal, HahnSeries.coeff_mul_single_add, mul_one, Matrix.map_apply,
    TateDisk.formalLaurentExpand_coeff_mul] at h
  exact h

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The two original deck frames give one number-field model for the ranked
prefactor and its dual, retaining all literal origin coefficients. -/
theorem exists_numberFieldRankedFourierCoverPrefactors
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (w : I → Fin q) (wi : I → Fin qi)
    (A : Matrix I I (LaurentPolynomial k)) (phase : I → k)
    (Y₀ Yinf : (Matrix I I (B k))ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hD₀ : Y₀.val.map (formalLogRescale ζ) =
      Y₀.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζ : k) ^ (w j).val)))
    (hYinf : matrixDerivative (formalInfinityLaurentLogDerivation qi) Yinf.val +
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k qi hqi)).map
          Polynomial.C * Yinf.val)
    (hDinf : Yinf.val.map (formalLogRescale ζi) =
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζi : k) ^ (wi j).val))) :
    ∃ (F : IntermediateField ℚ k) (A' : Matrix I I (LaurentPolynomial F)) (c : ℚ)
      (primal dual : RankedFourierLaurentLogFrame F (Fin q) d),
      FiniteDimensional ℚ F ∧
      (∀ i j, mapLaurentPolynomialCoefficients F.toSubfield.subtype (A' i j) = A i j) ∧
      primal.connection = fourierKummerTwist (c : F) A' ∧ primal.classOf = w ∧
      primal.exponent = (fun j => (j.val : ℚ) / (q : ℚ) + c) ∧
      (∀ i j t n, F.toSubfield.subtype (((primal.logFrame i j).coeff t).coeff n) =
        ((Y₀.val i j).coeff t).coeff ((q : ℤ) * n + (w j).val)) ∧
      (∀ i j n, F.toSubfield.subtype ((primal.prefactor.val i j).coeff n) =
        ((Y₀.val i j).coeff 0).coeff ((q : ℤ) * n + (w j).val)) ∧
      dual.connection = -primal.connectionᵀ ∧ dual.classOf = w ∧
      dual.exponent = (fun j => -primal.exponent j) ∧ dual.prefactor.val = (primal.prefactor⁻¹).valᵀ := by
  obtain ⟨F, A', phase', ζ', ζi', Z₀, Zinf, hF, hA, _, _, _, hζ', hζi', hZ₀, _,
      hZOrigin, hZDeck, hZInfinity, hZDeckInfinity⟩ :=
    exists_numberFieldCoverDeckFrames hq hqi ζ ζi hζ hζi w wi A phase Y₀ Yinf hY₀ hD₀ hYinf hDinf
  obtain ⟨primal, c, hConn, hClass, hExpo, hLiteral, _, _, hDualRank⟩ :=
    exists_rankedFourierLaurentLogFrame_of_coverDeckFrames hq hqi ζ' ζi' hζ' hζi' w wi A' phase'
      Z₀ Zinf hZOrigin hZDeck hZInfinity hZDeckInfinity
  obtain ⟨dual, hDualConn, hDualClass, hDualExpo, hDualPrefactor⟩ :=
    exists_rankedFourierLaurentLogFrame_inverseTranspose primal hDualRank
  let e := F.toSubfield.subtype
  have hCoeff (i j : I) (t : ℕ) (n : ℤ) :
      e (((primal.logFrame i j).coeff t).coeff n) =
        ((Y₀.val i j).coeff t).coeff ((q : ℤ) * n + (w j).val) := by
    rw [hLiteral]
    have h := congrArg (fun M : Matrix I I (B k) =>
      ((M i j).coeff t).coeff ((q : ℤ) * n + (w j).val)) hZ₀
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, stage38_logMap_coeff] using h
  have hPrefactor : primal.logFrame.map (fun f => f.coeff 0) = primal.prefactor.val := by
    have h := sourceLogFrame_coeff_of_finiteLogMatrixExponential
      primal.prefactor.val primal.logGenerator primal.nilpotentGenerator 0
    rw [← primal.logFactorization] at h
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, map_one, mul_one] using h
  have hPrefactorCoeff (i j : I) (n : ℤ) :
      e ((primal.prefactor.val i j).coeff n) =
        ((Y₀.val i j).coeff 0).coeff ((q : ℤ) * n + (w j).val) := by
    rw [← hPrefactor]
    exact hCoeff i j 0 n
  exact ⟨F, A', c, primal, dual, hF, hA, hConn, hClass, hExpo, hCoeff, hPrefactorCoeff,
    hDualConn, hDualClass.trans hClass, hDualExpo, hDualPrefactor⟩

end EValuesFactorization
