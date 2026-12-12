import EValuesFactorization.BorelOriginalEuler

/-! Ordinary radius bounds for solutions of the original Borel companion. -/

noncomputable section

open Filter HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "ι" => Fin (n + 1)
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K
local notation "C₀" => (HahnSeries.C : K →+* S)
local notation "ℓ" => (algebraMap K[X] S)

theorem numberFieldConnectionDefect_eq_same_rational_matrix
    (A : Matrix ι ι F) (T S₀ : K[X]) (hT : T ≠ 0) (hS : S₀ ≠ 0)
    (U V : Matrix ι ι K[X])
    (hU : ∀ i j, algebraMap K[X] F (U i j) = algebraMap K[X] F T * A i j)
    (hV : ∀ i j, algebraMap K[X] F (V i j) = algebraMap K[X] F S₀ * A i j)
    (v : FinitePlace K) : numberFieldConnectionDefect T U v = numberFieldConnectionDefect S₀ V v := by
  have hUV : S₀ • U = T • V := by
    ext i j : 1
    apply (IsFractionRing.injective K[X] F)
    change algebraMap K[X] F (S₀ * U i j) = algebraMap K[X] F (T * V i j)
    rw [map_mul, map_mul, hU, hV]
    ring
  rw [numberFieldConnectionDefect_eq_clearing_mul T S₀ hT hS U v,
    numberFieldConnectionDefect_eq_clearing_mul S₀ T hS hT V v, hUV, mul_comm T]

omit [NumberField K] in
private theorem coefficientMap_polyToLaurentSeries {L : Type*} [Field L]
    (f : K →+* L) (p : LaurentPolynomial K) :
    laurentSeriesMap f (laurentPolynomialToSeries p) =
      laurentPolynomialToSeries (mapLaurentPolynomialCoefficients f p) := by
  ext i
  rw [laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff, laurentPolynomialToSeries_coeff]
  rfl

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- For the actual ordinary Borel minimal companion, its generic radius
budget bounds the ordinary radius defect of the original Borel series. -/
theorem ordinaryBorelDefectBudget_of_minimalCompanion
    (g : S) (c : ι → F) (hMin : OrdinaryBorelMinimalCyclicData g (n + 1) c)
    (T : K[X]) (U : Matrix ι ι K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] F (U i j) = algebraMap K[X] F T * minimalDerivativeCompanion (n + 1) c i j)
    (hArithmetic : WideE.HasSubfactorialConnectionDenominators T U) :
    let R (v : FinitePlace K) := powerSeriesRadius (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v) g) 0)
    let b (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q, fourierOrdinaryRadiusDefect 1 (R v)
    let B (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q, numberFieldConnectionDefect T U v
    (∀ v, 0 < R v) ∧
    ((∃ Z, ∀ q, B q ≤ Z) → ∃ Z, ∀ q, b q ≤ Z) ∧
    ((B =o[atTop] fun n => Real.log (n : ℝ)) → b =o[atTop] fun n => Real.log (n : ℝ)) := by
  classical
  intro R b B
  let A : Matrix ι ι F := minimalDerivativeCompanion (n + 1) c
  let D := A.map (fun a => algebraMap K[X] F X * a)
  let D₀ := D.map ordinaryLaurentExpansion
  obtain ⟨V, M, hSplit, hRat, hV⟩ :=
    exists_actualBorel_originalEulerFrobeniusFrame n c T U hT hClear hArithmetic
  have hC : (C₀) = algebraMap K S := RingHom.ext fun x => (LaurentSeries.algebraMap_apply K x).symm
  have hV' : V.val.map laurentEuler + V.val * (C₀).mapMatrix M = D₀ * V.val := by rwa [hC]
  obtain ⟨Q, Wps, T', U', hT', _, hVQ, hWps, S₀, U₀, W₀, hS₀, hClear₀, hFactorT, hFactorU, hGauge⟩ :=
    exists_regularClearedEuler_of_rationalLaurentFrame D V M hV'
  let w := ofPowerSeries ℤ K
  let W := Units.map w.mapMatrix.toMonoidHom Wps
  let q := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := ι)
  have hW : ℓ T' • (W.val.map laurentEuler + W.val * (C₀).mapMatrix M) = (ℓ).mapMatrix U' * W.val := by
    have h := congrArg w.mapMatrix hWps
    have hA (i j : ι) : (w.mapMatrix (Wps.val.map powerSeriesEuler)) i j = (W.val.map laurentEuler) i j :=
      powerSeriesEuler_laurent (Wps.val i j)
    have hA' := Matrix.ext hA
    have hGround : w.mapMatrix ((PowerSeries.C K).mapMatrix M) = (C₀).mapMatrix M :=
      Matrix.ext fun i j => by simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using
        (ofPowerSeries_C (Γ := ℤ) (M i j))
    have hTMap : w (T' : K⟦X⟧) = ℓ T' := by rw [Polynomial.algebraMap_hahnSeries_apply]
    have hUMap : w.mapMatrix (Polynomial.coeToPowerSeries.ringHom.mapMatrix U') = (ℓ).mapMatrix U' :=
      Matrix.ext fun i j => by
        change w (U' i j : K⟦X⟧) = ℓ (U' i j)
        rw [Polynomial.algebraMap_hahnSeries_apply]
    change w.mapMatrix ((T' : K⟦X⟧) • (Wps.val.map powerSeriesEuler + Wps.val * (PowerSeries.C K).mapMatrix M)) =
      w.mapMatrix (Polynomial.coeToPowerSeries.ringHom.mapMatrix U' * Wps.val) at h
    have hSmul (x : K⟦X⟧) (Q : Matrix ι ι K⟦X⟧) : w.mapMatrix (x • Q) = w x • w.mapMatrix Q :=
      Matrix.ext fun i j => map_mul w x (Q i j)
    rw [hSmul, map_add, map_mul, map_mul, hA', hGround, hTMap, hUMap] at h
    exact h
  have hComp (i j : ι) : algebraMap K[X] F (U₀ i j) = algebraMap K[X] F (S₀ * X) * A i j := by
    rw [hClear₀]
    change algebraMap K[X] F S₀ * (algebraMap K[X] F X * A i j) = _
    rw [map_mul, mul_assoc]
  have hGeneric (v : FinitePlace K) : numberFieldConnectionDefect T U v = numberFieldConnectionDefect (T' * X) U' v :=
    (numberFieldConnectionDefect_eq_same_rational_matrix A T (S₀ * X) hT (mul_ne_zero hS₀ X_ne_zero)
      U U₀ hClear hComp v).trans
      (numberFieldConnectionDefect_eq_of_cancelledLaurentEulerGauge S₀ T' hS₀
        (fun h => hT' (h ▸ coeff_zero 0)) U₀ W₀ U' S₀.natTrailingDegree hFactorT hFactorU Q hGauge v)
  let P : Matrix ι ι S := fun i _ => (laurentOrdinaryDerivation : S → S)^[i.val] g
  have hP : P.map laurentEuler = D₀ * P := by
    ext i j : 1
    change laurentEuler ((laurentOrdinaryDerivation : S → S)^[i.val] g) = (D₀ * P) i j
    rw [laurentEuler_eq_coordinate_mul_ordinary]
    have hp := hMin.2.2.2.2 i
    change laurentOrdinaryDerivation ((laurentOrdinaryDerivation : S → S)^[i.val] g) =
      ∑ l, A i l • (laurentOrdinaryDerivation : S → S)^[l.val] g at hp
    rw [hp, Finset.mul_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l hl
    change single (1 : ℤ) (1 : K) * (A i l • (laurentOrdinaryDerivation : S → S)^[l.val] g) =
      ordinaryLaurentExpansion ((algebraMap K[X] F X) * A i l) * (laurentOrdinaryDerivation : S → S)^[l.val] g
    rw [Algebra.smul_def, map_mul, ordinaryLaurentExpansion_polynomial, Polynomial.coe_X, ofPowerSeries_X, mul_assoc]
    rfl
  have hLower (v : FinitePlace K) : ENNReal.ofReal (numberFieldLaurentOrdinaryRadius W v) ≤ R v := by
    let L := FinitePlacePadicCompletion v
    let f := finitePlacePadicEmbedding v
    let ψ := laurentSeriesMap f
    let cL := algebraMap L L⸨X⸩
    let Vᵥ := finitePlaceLaurentUnit v V
    let Wᵥ := finitePlaceLaurentUnit v W
    let Pᵥ := ψ.mapMatrix P
    let Aᵥ := ψ.mapMatrix D₀
    let η := (mapLaurentPolynomialCoefficients f).mapMatrix (m := ι)
    let Qᵥ := Units.map η.toMonoidHom Q
    have hQ (P : Matrix ι ι (LaurentPolynomial K)) : ψ.mapMatrix (q P) =
        laurentPolynomialToSeries.toRingHom.mapMatrix (η P) :=
      Matrix.ext fun i j => coefficientMap_polyToLaurentSeries f (P i j)
    have hEq : Vᵥ.val = laurentPolynomialToSeries.toRingHom.mapMatrix Qᵥ.val * Wᵥ.val := by
      change ψ.mapMatrix V.val = _
      rw [hVQ, map_mul, hQ]
      rfl
    have hEuler (H : Matrix ι ι S) : ψ.mapMatrix (H.map laurentEuler) = (ψ.mapMatrix H).map laurentEuler :=
      Matrix.ext fun i j => laurentSeriesMap_euler f (H i j)
    have hCM : ψ.mapMatrix ((C₀).mapMatrix M) = cL.mapMatrix (f.mapMatrix M) := by
      ext i j : 1
      change laurentSeriesMap f (HahnSeries.C (M i j)) = cL (f (M i j))
      rw [laurentSeriesMap_C, LaurentSeries.algebraMap_apply]
    have hVE : Vᵥ.val.map laurentEuler = Aᵥ * Vᵥ.val - Vᵥ.val * cL.mapMatrix (f.mapMatrix M) := by
      have h := congrArg ψ.mapMatrix hV'
      rw [map_add, map_mul, map_mul, hEuler, hCM] at h
      exact eq_sub_of_add_eq h
    have hPE : Pᵥ.map laurentEuler = Aᵥ * Pᵥ - Pᵥ * cL.mapMatrix 0 := by
      have h := congrArg ψ.mapMatrix hP
      rw [hEuler, map_mul] at h
      simpa only [map_zero, mul_zero, sub_zero] using h
    have hCmp := matrixLaurentRadius_le_of_frobeniusCoordinates Aᵥ (f.mapMatrix M) 0 Vᵥ Pᵥ hVE hPE
    have hEntry : matrixLaurentRadius Pᵥ ≤ R v := by
      have hRadius : matrixLaurentRadius Pᵥ ≤ powerSeriesRadius (laurentPowerTail (Pᵥ 0 0) 0) :=
        (iInf_le _ (0 : ι)).trans (iInf_le _ (0 : ι))
      change matrixLaurentRadius Pᵥ ≤ powerSeriesRadius (laurentPowerTail (ψ g) 0)
      simpa only [Pᵥ, P, RingHom.mapMatrix_apply, Matrix.map_apply, Fin.val_zero, Function.iterate_zero_apply] using hRadius
    rw [hEq, matrixLaurentRadius_eq_of_finiteLaurentUnit_mul Qᵥ] at hCmp
    exact (ENNReal.ofReal_toReal_le.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (hCmp.trans hEntry)
  have hBudget := ordinaryLaurentDefectBudget_of_frameRadiusLe T' hT' U' W M hW hSplit hRat R hLower
  have hB (q : ℕ) : B q = ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      numberFieldConnectionDefect (T' * X) U' v := Finset.sum_congr rfl (fun v _ => hGeneric v)
  simpa only [← hB] using hBudget

end EValuesFactorization
