import EValuesFactorization.ArithmeticLaurentNormalForms
import EValuesFactorization.LaurentExponentNormalization

/-! Arithmetic of Laurent prefactors with rational exponents differing by integers. -/

noncomputable section

open Filter HahnSeries NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial ENNReal Asymptotics Classical

namespace EValuesFactorization

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

local notation "I" => Fin (d + 1)
local notation "S" => LaurentSeries K
local notation "κ" => WideE.AlgebraicComplex
local notation "C₀" => (HahnSeries.C : K →+* S)

private theorem realize_laurent_shift (e : K →ₐ[ℚ] κ)
    (C : Subalgebra (LaurentPolynomial κ) WidePunctured) (f : S) (m : ℤ)
    (h : ∃ u : C, wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom f) :
    ∃ u : C, wideLaurentTaylor u.val = single m (1 : κ) * laurentSeriesMap e.toRingHom f := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(LaurentPolynomial.T m : LaurentPolynomial κ) • u, ?_⟩
  change wideLaurentTaylor ((LaurentPolynomial.T m : LaurentPolynomial κ) • u.val) = _
  rw [Algebra.smul_def, map_mul, hu]
  change wideLaurentTaylor (puncturedLaurentEmbedding (LaurentPolynomial.T m)) * _ = _
  rw [wideLaurentTaylor_laurentPolynomial,
    show laurentPolynomialToSeries (LaurentPolynomial.T m : LaurentPolynomial κ) =
      single m (1 : κ) from laurentPolynomialToSeries_single m 1]

set_option maxHeartbeats 2000000 in
/-- Allow integral differences between the rational diagonal exponents of the
origin residue. The monomial changes of prefactor preserve both radii and
the two Laurent E-classes. -/
theorem laurentPrefactor_and_inverse_realization_of_split_formalGauges
    (A : Matrix I I (LaurentPolynomial K)) (a : I → ℚ)
    (Y Hinf : (Matrix I I S)ˣ) (N Minf : Matrix I I K) (Rinf : Matrix I I S)
    (hN : IsNilpotent N) (hComm : Commute N (Matrix.diagonal fun j => (a j : K)))
    (hY : Y.val.map laurentEuler + Y.val * (C₀).mapMatrix (Matrix.diagonal (fun j => (a j : K)) + N) =
      laurentPolynomialToSeries.toRingHom.mapMatrix ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ) * Y.val)
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val)
    (e : K →ₐ[ℚ] κ) (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞)
    (hPos : ∀ v ∉ bad, 0 < R v)
    (hRadius : ∀ v ∉ bad, R v ≤ min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) :
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
    ((∃ Z, ∀ q, budget q ≤ Z) →
      ∀ i j, ∃ u v : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) ∧
    ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
      ∀ i j, ∃ u v : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) := by
  classical
  let m (i : I) := ⌊a i⌋
  let B := Set.range (fun i : I => Int.fract (a i))
  letI : Fintype B := (Set.finite_range _).fintype
  let c (i : I) : B := ⟨Int.fract (a i), ⟨i, rfl⟩⟩
  have hDistinct (x y : B) (hxy : x ≠ y) (n : ℤ) : x.val - y.val ≠ (n : ℚ) := by
    intro h
    apply hxy
    apply Subtype.ext
    obtain ⟨i, hi⟩ := x.property
    obtain ⟨j, hj⟩ := y.property
    have hFracX : Int.fract x.val = x.val := by rw [← hi, Int.fract_fract]
    have hFracY : Int.fract y.val = y.val := by rw [← hj, Int.fract_fract]
    rw [← hFracX, ← hFracY]
    exact Int.fract_eq_fract.mpr ⟨n, h⟩
  have hComm' : Commute N (Matrix.diagonal fun i => ((c i).val : K)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : N i j = 0
    · rw [h, mul_zero, zero_mul]
    · have hEntry := congrArg (fun M : Matrix I I K => M i j) hComm.eq
      change (N * Matrix.diagonal (fun l => (a l : K))) i j =
        (Matrix.diagonal (fun l => (a l : K)) * N) i j at hEntry
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (N i j)] at hEntry
      have ha : a j = a i := by exact_mod_cast mul_left_cancel₀ h hEntry
      change N i j * ((Int.fract (a j) : ℚ) : K) = ((Int.fract (a i) : ℚ) : K) * N i j
      rw [ha, mul_comm]
  let ψ := (laurentPolynomialToSeries (k := K)).toRingHom.mapMatrix (m := I)
  let D := Units.map ψ.toMonoidHom (laurentExponentShift (K := K) m)
  let Z := Y * D
  have hMap {L : Type} [Field L] (φ : K →+* L) :
      (laurentSeriesMap φ).mapMatrix D.val = Matrix.diagonal fun i => single (m i) (1 : L) :=
    laurentExponentShift_mapped_series φ m
  have hMapInv {L : Type} [Field L] (φ : K →+* L) :
      (laurentSeriesMap φ).mapMatrix (D⁻¹).val = Matrix.diagonal fun i => single (-m i) (1 : L) := by
    change (laurentSeriesMap φ).mapMatrix (ψ ((laurentExponentShift (K := K) m)⁻¹).val) = _
    rw [laurentExponentShift_inv]
    exact laurentExponentShift_mapped_series φ _
  have hRadius' (v : FinitePlace K) (hv : v ∉ bad) : R v ≤
      min (matrixLaurentRadius (finitePlaceLaurentUnit v Z).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Z)⁻¹).val) := by
    let φ := laurentSeriesMap (finitePlacePadicEmbedding v)
    have hZ : (finitePlaceLaurentUnit v Z).val = φ.mapMatrix Y.val * φ.mapMatrix D.val :=
      map_mul φ.mapMatrix Y.val D.val
    have hZi : ((finitePlaceLaurentUnit v Z)⁻¹).val = φ.mapMatrix (D⁻¹).val * φ.mapMatrix (Y⁻¹).val :=
      map_mul φ.mapMatrix (D⁻¹).val (Y⁻¹).val
    have hD₁ : φ.mapMatrix D.val = Matrix.diagonal (fun i => single (m i) 1) :=
      hMap (finitePlacePadicEmbedding v)
    have hD₂ : φ.mapMatrix (D⁻¹).val = Matrix.diagonal (fun i => single (-m i) 1) :=
      hMapInv (finitePlacePadicEmbedding v)
    rw [hZ, hZi, hD₁, hD₂]
    have hR₁ : matrixLaurentRadius (φ.mapMatrix Y.val * Matrix.diagonal (fun i => single (m i) 1)) =
        matrixLaurentRadius (φ.mapMatrix Y.val) := by
      unfold matrixLaurentRadius
      refine congrArg iInf (funext fun i => congrArg iInf (funext fun j => ?_))
      simp only [Matrix.map_apply, Matrix.mul_diagonal]
      rw [mul_comm]
      exact powerSeriesRadius_laurentPowerTail_shift _ _
    have hR₂ : matrixLaurentRadius (Matrix.diagonal (fun i => single (-m i) 1) * φ.mapMatrix (Y⁻¹).val) =
        matrixLaurentRadius (φ.mapMatrix (Y⁻¹).val) := by
      unfold matrixLaurentRadius
      refine congrArg iInf (funext fun i => congrArg iInf (funext fun j => ?_))
      simp only [Matrix.map_apply, Matrix.diagonal_mul]
      exact powerSeriesRadius_laurentPowerTail_shift _ _
    rw [hR₁, hR₂]
    exact hRadius v hv
  have hRecover (C : Subalgebra (LaurentPolynomial κ) WidePunctured) (i j : I)
      (u v : C) (hu : wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Z.val i j))
      (hv : wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Z⁻¹).val i j)) :
      ∃ u' v' : C, wideLaurentTaylor u'.val = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v'.val = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j) := by
    let φ := laurentSeriesMap e.toRingHom
    have hY₀ : φ.mapMatrix Y.val = φ.mapMatrix Z.val * φ.mapMatrix (D⁻¹).val := by
      rw [← map_mul]
      exact congrArg φ.mapMatrix (D.mul_inv_cancel_right Y.val).symm
    have hY₁ : φ.mapMatrix (Y⁻¹).val = φ.mapMatrix D.val * φ.mapMatrix (Z⁻¹).val := by
      rw [← map_mul]
      exact congrArg φ.mapMatrix (D.mul_inv_cancel_left (Y⁻¹).val).symm
    obtain ⟨u', hu'⟩ := realize_laurent_shift e C _ (-m j) ⟨u, hu⟩
    obtain ⟨v', hv'⟩ := realize_laurent_shift e C _ (m i) ⟨v, hv⟩
    refine ⟨u', v', hu'.trans ?_, hv'.trans ?_⟩
    · change _ = φ.mapMatrix Y.val i j
      rw [hY₀, hMapInv e.toRingHom, Matrix.mul_diagonal, mul_comm]
      rfl
    · change _ = φ.mapMatrix (Y⁻¹).val i j
      rw [hY₁, hMap e.toRingHom, Matrix.diagonal_mul]
      rfl
  obtain ⟨hStrict, hWide⟩ := laurentPrefactor_and_inverse_realization_of_normalized_formalGauges
    A Subtype.val c (fun {i j} h => hDistinct i j h) Z Hinf N Minf Rinf hN hComm'
    (laurentEuler_shift_to_fractional_exponents _ _ a N hComm hY) hRinf hGinf e bad R hPos hRadius'
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · obtain ⟨u, v, hu, hv⟩ := hStrict h i j
    exact hRecover _ i j u v hu hv
  · obtain ⟨u, v, hu, hv⟩ := hWide h i j
    obtain ⟨u', v', hu', hv'⟩ := hRecover ⊤ i j ⟨u, trivial⟩ ⟨v, trivial⟩ hu hv
    exact ⟨u'.val, v'.val, hu', hv'⟩

end EValuesFactorization
