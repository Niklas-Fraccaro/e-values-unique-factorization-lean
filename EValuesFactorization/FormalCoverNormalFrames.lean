import EValuesFactorization.FormalCoverLevelt
import EValuesFactorization.FormalInfinityDeckFrame
import EValuesFactorization.FormalInfinityHomogeneousFrame
import EValuesFactorization.NumberFieldRankedFourierCoverSource

/-! The two formal points of a cover give the local frames for the ranked source. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

local instance (priority := 2500) coverNormalSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) coverNormalGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000

set_option maxHeartbeats 1000000 in
/-- The origin deck acts diagonally after a constant change of the lifted
fundamental frame. The same change preserves the differential equation. -/
theorem exists_originDeckFrame_of_ordinaryFrame
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (A : Matrix ι ι L) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val =
      (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Y.val) :
    ∃ (P : (Matrix ι ι k)ˣ) (w : ι → Fin q) (Z : (Matrix ι ι B)ˣ),
      Z.val = Y.val * (algebraMap k B).mapMatrix P.val ∧
      matrixDerivative (formalLaurentLogDerivation q) Z.val =
        (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Z.val ∧
      Z.val.map (formalLogRescale ζ) =
        Z.val * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val)) := by
  obtain ⟨G, P, w, hDeck, hP⟩ := exists_formalCoverDeckWeights_of_frame hq ζ hζ A Y hY
  let r := algebraMap k B
  let V := Units.map r.mapMatrix.toMonoidHom P
  let Z := Y * V
  have hD :
      r.mapMatrix (Matrix.diagonal (fun j => (ζ : k) ^ (w j).val)) =
        Matrix.diagonal (fun j => r ((ζ : k) ^ (w j).val)) :=
    Matrix.diagonal_map (map_zero r)
  have hGP : G * P.val = P.val * Matrix.diagonal (fun j => (ζ : k) ^ (w j).val) := by
    have hDiag : P.inv * G * P.val = Matrix.diagonal (fun j => (ζ : k) ^ (w j).val) := by
      simpa only [zpow_natCast] using hP
    rw [← hDiag, ← mul_assoc, ← mul_assoc, show P.val * P.inv = 1 from P.mul_inv, one_mul]
  have hGV : r.mapMatrix G * V.val = V.val * Matrix.diagonal (fun j => r ((ζ : k) ^ (w j).val)) := by
    change r.mapMatrix G * r.mapMatrix P.val = r.mapMatrix P.val * _
    rw [← map_mul r.mapMatrix, hGP, map_mul r.mapMatrix, hD]
  have hσV : V.val.map (formalLogRescale ζ) = V.val :=
    Matrix.ext fun i j => formalLogRescale_algebraMap ζ (P.val i j)
  have hDV : matrixDerivative (formalLaurentLogDerivation q) V.val = 0 := by
    apply Matrix.ext
    intro i j
    change (formalLaurentLogDerivation q) (r (P.val i j)) = 0
    exact (formalLaurentLogDerivation q).map_algebraMap (P.val i j)
  refine ⟨P, w, Z, rfl, ?_, ?_⟩
  · change matrixDerivative (formalLaurentLogDerivation q) (Y.val * V.val) =
      (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * (Y.val * V.val)
    rw [matrixDerivative_mul, hDV, Matrix.mul_zero, add_zero, hY, Matrix.mul_assoc]
  · change (Y.val * V.val).map (formalLogRescale ζ) = (Y.val * V.val) * _
    rw [Matrix.map_mul, hσV, hDeck, mul_assoc]
    change Y.val * (r.mapMatrix G * V.val) = _
    rw [hGV, ← mul_assoc]

variable {α : Type*}

local notation "Λ" => (α →₀ ℤ)
local notation "Phase" => LaurentLattice α B

set_option maxHeartbeats 1000000 in
/-- A horizontal matrix in the formal phase ring supplies a Laurent frame
with diagonal phase and deck. Its columns come from the phase projections of
the original matrix followed by one constant change. -/
theorem exists_infinityDeckFrame_of_formalPhasePoint
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (wt : Λ →+ k) (hwt : Function.Injective wt)
    (A : Matrix ι ι L) (Y : (Matrix ι ι Phase)ˣ)
    (hY : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) wt) Y.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* Phase).mapMatrix
        ((A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y.val) :
    ∃ (phase : ι → Λ) (column : ι → ι) (V : (Matrix ι ι B)ˣ)
      (P : (Matrix ι ι k)ˣ) (phase' : ι → k) (w : ι → Fin q) (Z : (Matrix ι ι B)ˣ),
      (∀ i j, V.val i j = (Y.val i (column j)) (phase j)) ∧
      Z.val = V.val * (algebraMap k B).mapMatrix P.val ∧
      matrixDerivative (formalInfinityLaurentLogDerivation q) Z.val +
        Z.val * Matrix.diagonal (fun j => algebraMap k B (phase' j)) =
          (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Z.val ∧
      Z.val.map (formalLogRescale ζ) =
        Z.val * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val)) := by
  obtain ⟨phase, column, V, hCoeff, hV⟩ := exists_infinityPhaseCoefficientFrame hq wt hwt
    ((A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) Y hY
  obtain ⟨P, phase', w, Z, hZ, hEq, hDeck⟩ := exists_infinityDeckFrame_of_phaseFrame
    hq ζ hζ A (wt ∘ phase) V hV
  exact ⟨phase, column, V, P, phase', w, Z, hCoeff, hZ, hEq, hDeck⟩

variable [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]

set_option maxHeartbeats 1300000 in
/-- The horizontal formal points themselves supply the finite-field ranked
source. Its origin coefficients are those of the lifted frame after the
constant basis change that diagonalizes the deck action. -/
theorem exists_numberFieldRankedFourierSource_of_formalCoverPoints
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (wt : Λ →+ k) (hwt : Function.Injective wt)
    (A : Matrix ι ι (LaurentPolynomial k)) (Y₀ : (Matrix ι ι B)ˣ) (Yinf : (Matrix ι ι Phase)ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hYinf : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) wt) Yinf.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* Phase).mapMatrix
        (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
          (TateDisk.formalLaurentExpand k qi hqi)).map Polynomial.C) * Yinf.val) :
    ∃ (P : (Matrix ι ι k)ˣ) (w : ι → Fin q) (Z : (Matrix ι ι B)ˣ)
      (F : IntermediateField ℚ k) (A' : Matrix ι ι (LaurentPolynomial F))
      (p : Matrix ι ι (LaurentSeries F)[X]) (c : ℚ),
      Z.val = Y₀.val * (algebraMap k B).mapMatrix P.val ∧
      FiniteDimensional ℚ F ∧
      (∀ i j, mapLaurentPolynomialCoefficients F.toSubfield.subtype (A' i j) = A i j) ∧
      (∀ i j d n, F.toSubfield.subtype (((p i j).coeff d).coeff n) =
        ((Z.val i j).coeff d).coeff ((q : ℤ) * n + (w j).val)) ∧
      IsUnit (p.map fun f => f.coeff 0) ∧
      (∀ a : Fin q, ∀ r : ℤ, (a.val : ℚ) / (q : ℚ) + c ≠ (r : ℚ)) ∧
      (FiniteDimensional (RatFunc F) (RationalFourierSpace (fourierKummerTwist (c : F) A')) ∧
        Module.finrank (RatFunc F) (RationalFourierSpace (fourierKummerTwist (c : F) A')) = Fintype.card ι) ∧
      ∀ j i, generalizedLogOrdinaryDerivative ((((w j).val : ℚ) / (q : ℚ) + c : ℚ) : F)
          (logPolynomialToCoefficientSeries (p i j)) =
        ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ*
          (fourierKummerTwist (c : F) A').map logLaurentPolynomialEmbedding) i := by
  obtain ⟨P, w, Z, hZ, hOrigin, hDeck⟩ := exists_originDeckFrame_of_ordinaryFrame hq ζ hζ
    (single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ) Y₀ hY₀
  obtain ⟨_, _, _, _, phase, wi, Zinf, _, _, hInfinity, hDeckInf⟩ :=
    exists_infinityDeckFrame_of_formalPhasePoint hqi ζi hζi wt hwt
      (Aᵀ.map laurentPolynomialToSeriesAtInfinity) Yinf hYinf
  obtain ⟨F, A', p, c, hF, hA, hp, hp₀, hc, hrank, hSource⟩ :=
    exists_numberFieldRankedFourierSource_of_coverDeckFrames hq hqi ζ ζi hζ hζi w wi A phase Z Zinf
      hOrigin hDeck hInfinity hDeckInf
  exact ⟨P, w, Z, F, A', p, c, hZ, hF, hA, hp, hp₀, hc, hrank, hSource⟩

end EValuesFactorization
