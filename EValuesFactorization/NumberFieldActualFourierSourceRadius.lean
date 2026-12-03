import EValuesFactorization.NumberFieldFourierSourceRadiusBudget
import EValuesFactorization.NumberFieldGalochkinPrefixArithmetic
import EValuesFactorization.NumberFieldLaurentGaugeDefect
import EValuesFactorization.NumberFieldTameReciprocalRadius
import EValuesFactorization.RamifiedExponentClasses
import EValuesFactorization.RationalFourierForwardGalochkin
import EValuesFactorization.RationalFourierRegularFrame

/-! The finite-family source-radius budget for the original Fourier quotient. -/

noncomputable section

open Filter HahnSeries NumberField StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries Polynomial ENNReal Asymptotics Classical

namespace EValuesFactorization

variable {K b J : Type*} [Field K] [NumberField K] [Fintype b] [Fintype J] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "S" => LaurentSeries K
local notation "P" => S[X]

/-- One Fourier frame gives both the raw log-mode radii and the arithmetic
estimate for the same clearing of the original connection. -/
theorem exists_rationalFourierSourceRadiusBudget_with_arithmetic
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (classOf : ι → b) (a : b → ℚ)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (hNoninteger : ∀ (k : b) (r : ℤ), a k ≠ (r : ℚ))
    (p : Matrix ι ι P) (hp : IsUnit (p.map fun f => f.coeff 0))
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (w : J → ι → LaurentPolynomial K) :
    ∃ (basis : Basis ι F (RationalFourierSpace A)) (T₀ : K[X]) (U₀ : Matrix ι ι K[X])
      (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞),
      T₀ ≠ 0 ∧
      (∀ i, ∃ v : ι → LaurentPolynomial K,
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      (∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F T₀ *
        basis.repr (rationalFourierDifferentiation A (basis i)) j) ∧
      (∀ v, 0 < R v ∧ R v ≤ 1) ∧
      (∀ v ∉ bad, ∀ i j t, R v ≤ powerSeriesRadius (PowerSeries.mk fun k =>
        finitePlacePadicEmbedding v
          (((logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)).coeff
            (k : ℤ)).coeff t))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∉ bad,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v) ≤
          C * numberFieldConnectionDefect T₀ U₀ v) ∧
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        numberFieldConnectionDefect T₀ U₀ v
      let sourceBudget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
      ((∃ B, ∀ q, budget q ≤ B) → ∃ B, ∀ q, sourceBudget q ≤ B) ∧
      (budget =o[atTop] (fun n => Real.log (n : ℝ)) → sourceBudget =o[atTop] (fun n => Real.log (n : ℝ))) ∧
      (∀ e : K →ₐ[ℚ] AlgebraicComplex,
        let coeff (j : ι) (v : ι → LaurentPolynomial K) (t n : ℕ) :=
          e ((n.factorial : K) *
            ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v).coeff
              (n : ℤ)).coeff t)
        ((∀ j v t, HasStrictEArithmetic (coeff j v t)) → ∃ B, ∀ q, budget q ≤ B) ∧
        ((∀ j v t, WideE.HasWideEArithmetic (coeff j v t)) → budget =o[atTop] fun n => Real.log (n : ℝ))) := by
  obtain ⟨n, m, hn, hValue, hClass⟩ := exists_ramifiedExponentClasses a hDistinct
  have hCast (k : b) : (m k : K) / (n : K) = (a k : K) := by exact_mod_cast hValue k
  have ha (k : b) (r : ℤ) : (a k : K) ≠ (r : K) := by
    intro h
    exact hNoninteger k r (by exact_mod_cast h)
  have hDen (k : b) : (a k).den ∣ n := by
    have h := Rat.den_dvd (m k) (n : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, hValue k] at h
    exact_mod_cast h
  obtain ⟨basis, V, M, L, Z, T, U, hLaurent, hNil, _, hT, hZ₀, hFactor, hZ, hEntry, hGauge,
    modes, _, _, hExtract⟩ :=
    exists_regularEulerFrame_of_fourierLogFrame A hRank n hn classOf m hClass
      (fun k => (a k : K)) hCast ha p hp hSource
  let B : Matrix ι ι F := Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j
  obtain ⟨T₀, hT₀, U₀, hOriginal⟩ := exists_polynomial_matrix_clearing K (d + 1) B
  obtain ⟨S₀, U₁, W₁, hS, hEuler, hT', hU', hChange⟩ := hGauge
  have hTNe : T ≠ 0 := fun h => hT (by simp [h])
  have hCompare (v : FinitePlace K) :
      numberFieldConnectionDefect (T * Polynomial.X) U v ≤ numberFieldConnectionDefect T₀ U₀ v := by
    have hSame := numberFieldConnectionDefect_eq_of_cancelledLaurentEulerGauge S₀ T hS hTNe
      U₁ W₁ U S₀.natTrailingDegree hT' hU' L hChange v
    exact hSame.symm.le.trans (finitePlace_rationalFourierEuler_defect_le v n hn B T₀ S₀ hT₀ hS U₀ U₁
      hOriginal hEuler)
  let s (ij : J × ι) := logLaurentRowFunctional
    (fun l => logPolynomialToCoefficientSeries (p l ij.2)) (w ij.1)
  let loc (i : J) := (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap (w i))
  let ρ (ij : J × ι) (i : ι) := rationalFourierReciprocal n hn (basis.repr (loc ij.1) i)
  have hFinite (ij : J × ι) : ∃ ell : ℕ, ∀ k : ℤ, ((s ij).coeff k).natDegree ≤ ell :=
    logLaurentRowFunctional_has_bounded_degree (fun l => p l ij.2) (w ij.1)
  choose ell hDegree using hFinite
  have hCoeff (ij : J × ι) (k t : ℕ) :
      ((fourierLogBlockEquiv (a (classOf ij.2) : K) (ha (classOf ij.2)) (s ij)).coeff (k : ℤ)).coeff t =
        (∑ l, ordinaryLaurentExpansion (ρ ij l) *
          ((laurentPolynomialToSeries.toRingHom.mapMatrix L.val * (ofPowerSeries ℤ K).mapMatrix Z.val) *
            (modes t).map (algebraMap K S)) l ij.2).coeff ((n : ℤ) * (k : ℤ) + m (classOf ij.2)) := by
    let u := fourierLogBlockEquiv (a (classOf ij.2) : K) (ha (classOf ij.2)) (s ij)
    have hUniform : HasUniformLogBound u (ell ij + 1) := by
      intro k t ht
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((fourierLogBlockEquiv_degree_bound _ _ _ (ell ij) (hDegree ij) k).trans_lt (by omega))
    let f := finiteLogLaurentTranspose (ell ij + 1) u
    have hf : logPolynomialToCoefficientSeries f = u :=
      logPolynomialToCoefficientSeries_finiteLogLaurentTranspose (ell ij + 1) u hUniform
    change (u.coeff (k : ℤ)).coeff t = _
    rw [← hf, logPolynomialToCoefficientSeries_double_coeff, ← hFactor]
    exact (hExtract ij.2 (w ij.1) f (k : ℤ) t hf).symm
  obtain ⟨bad, R, hR, hRadii, hDefect, hStrict, hWide⟩ :=
    exists_sourceLogFrame_radius_budget_of_normalizedFourierFrame ρ L.val Z modes Prod.snd
      (Nat.pos_of_ne_zero hn) (fun ij => m (classOf ij.2)) (fun ij => a (classOf ij.2))
      (fun ij => hNoninteger (classOf ij.2)) (fun ij => ha (classOf ij.2)) (fun ij => hDen (classOf ij.2))
      s ell (fun ij k => hDegree ij (k : ℤ)) hCoeff T hT U M hNil hZ T₀ U₀ hCompare
  refine ⟨basis, T₀, U₀, bad, R, hT₀, hLaurent, hOriginal, hR,
    fun v hv i j t => hRadii v hv (i, j) t,
    ⟨((n * ((d + 1) * ((d + 1) * (d + 1))) : ℕ) : ℝ), Nat.cast_nonneg _, hDefect⟩,
    hStrict, hWide, ?_⟩
  intro e
  have hRepresentatives := hLaurent
  choose row hrow using hRepresentatives
  let W : Matrix ι ι (LaurentPolynomial K) := Matrix.of row
  obtain ⟨hGalochkinStrict, hGalochkinWide⟩ := rationalFourier_normalizedFrame_galochkin_prefixes
    A basis W hrow n hn (m ∘ classOf) (a ∘ classOf) (fun j => ha (classOf j))
    p V.val hEntry L Z.val hFactor hZ₀ T hT U M hNil hZ e
  obtain ⟨hBudgetStrict, hBudgetWide⟩ :=
    numberFieldConnectionDefectBudget_of_prefixArithmetic (T * Polynomial.X)
      (mul_ne_zero hTNe Polynomial.X_ne_zero) U
  let exceptional := finitePlacesUpTo (numberFieldPrimeFiber K) n
  let normalizedDefect := numberFieldConnectionDefect (T * Polynomial.X) U
  let originalDefect := numberFieldConnectionDefect T₀ U₀
  have hComparison (v : FinitePlace K) (hv : v ∉ exceptional) :
      originalDefect v ≤ 1 * normalizedDefect v := by
    have hTame : ¬ finitePlaceRationalPrime v ∣ n := by
      intro hDvd
      have hLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hDvd
      have hPrime : finitePlaceRationalPrime v ∈ rationalPrimesUpTo n :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hLe), finitePlaceRationalPrime_prime v⟩
      have hFiber := (mem_numberFieldPrimeFiber_iff (finitePlaceRationalPrime v) v).mpr rfl
      exact hv (Finset.mem_biUnion.mpr ⟨finitePlaceRationalPrime v, hPrime, hFiber⟩)
    have hReciprocal := finitePlace_rationalFourierEuler_defect_eq_of_tame v n hn hTame
      B T₀ S₀ hT₀ hS U₀ U₁ hOriginal hEuler
    have hNormalized := numberFieldConnectionDefect_eq_of_cancelledLaurentEulerGauge S₀ T hS hTNe
      U₁ W₁ U S₀.natTrailingDegree hT' hU' L hChange v
    simpa only [one_mul, originalDefect, normalizedDefect] using (hReciprocal.trans hNormalized).le
  constructor
  · intro hRows
    exact bounded_defectBudget_of_comparison exceptional normalizedDefect originalDefect 1 zero_le_one
      (fun _ => radiusDefect_nonneg 1 _) (fun _ => radiusDefect_nonneg 1 _) hComparison
      (finitePlacesUpTo (numberFieldPrimeFiber K))
      (hBudgetStrict (hGalochkinStrict fun i j k => hRows j (W i) k))
  · intro hRows
    exact littleO_defectBudget_of_comparison exceptional normalizedDefect originalDefect 1 zero_le_one
      (fun _ => radiusDefect_nonneg 1 _) (fun _ => radiusDefect_nonneg 1 _) hComparison
      (finitePlacesUpTo (numberFieldPrimeFiber K))
      (hBudgetWide (hGalochkinWide fun i j k => hRows j (W i) k))

/-- In the actual rational Fourier quotient, one common raw radius for
all chosen original rows and their log modes has the strict or broad
defect budget of the original connection clearing. -/
theorem exists_rationalFourierSourceRadiusBudget
    (A : Matrix ι ι (LaurentPolynomial K))
    (hRank : FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι)
    (classOf : ι → b) (a : b → ℚ)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ))
    (hNoninteger : ∀ (k : b) (r : ℤ), a k ≠ (r : ℚ))
    (p : Matrix ι ι P) (hp : IsUnit (p.map fun f => f.coeff 0))
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a (classOf j) : K)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (w : J → ι → LaurentPolynomial K) :
    ∃ (basis : Basis ι F (RationalFourierSpace A)) (T₀ : K[X]) (U₀ : Matrix ι ι K[X])
      (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞),
      T₀ ≠ 0 ∧
      (∀ i, ∃ v : ι → LaurentPolynomial K,
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      (∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F T₀ *
        basis.repr (rationalFourierDifferentiation A (basis i)) j) ∧
      (∀ v, 0 < R v ∧ R v ≤ 1) ∧
      (∀ v ∉ bad, ∀ i j t, R v ≤ powerSeriesRadius (PowerSeries.mk fun k =>
        finitePlacePadicEmbedding v
          (((logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)).coeff
            (k : ℤ)).coeff t))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∉ bad,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v) ≤
          C * numberFieldConnectionDefect T₀ U₀ v) ∧
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        numberFieldConnectionDefect T₀ U₀ v
      let sourceBudget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
      ((∃ B, ∀ q, budget q ≤ B) → ∃ B, ∀ q, sourceBudget q ≤ B) ∧
      (budget =o[atTop] (fun n => Real.log (n : ℝ)) → sourceBudget =o[atTop] fun n => Real.log (n : ℝ)) := by
  obtain ⟨basis, T₀, U₀, bad, R, hT₀, hBasis, hOriginal, hR, hModes, hDefect, hStrict, hWide, _⟩ :=
    exists_rationalFourierSourceRadiusBudget_with_arithmetic A hRank classOf a hDistinct hNoninteger p hp hSource w
  exact ⟨basis, T₀, U₀, bad, R, hT₀, hBasis, hOriginal, hR, hModes, hDefect, hStrict, hWide⟩

end EValuesFactorization
