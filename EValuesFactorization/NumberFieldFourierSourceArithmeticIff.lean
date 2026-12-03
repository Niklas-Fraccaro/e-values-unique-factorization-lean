import EValuesFactorization.RationalFourierRegularFrame
import EValuesFactorization.FourierSourceArithmeticFromFrame
import EValuesFactorization.NumberFieldFourierFrameDenominators
import EValuesFactorization.NumberFieldFourierLaurentDefect
import EValuesFactorization.NumberFieldGalochkinPrefixArithmetic
import EValuesFactorization.NumberFieldPowerSeriesPrefixes
import EValuesFactorization.RamifiedExponentClasses
import EValuesFactorization.RationalFourierForwardGalochkin

/-! The original rational Fourier connection controls the arithmetic of its original E-source rows. -/

noncomputable section

open HahnSeries Filter NumberField StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix Polynomial PowerSeries Asymptotics Classical ENNReal

namespace EValuesFactorization

variable {K b : Type*} [Field K] [NumberField K] [Fintype b] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "F" => RatFunc K
local notation "P" => (LaurentSeries K)[X]

/-- The strict and broad arithmetic of the original source rows are
equivalent to the corresponding generic defect budgets of the same actual
Fourier clearing. The source log-mode radii also control its local defects. -/
theorem exists_arithmetic_iff_of_rationalFourierSourceFrame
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
    (e : K →ₐ[ℚ] AlgebraicComplex) :
    ∃ (basis : Basis ι F (RationalFourierSpace A)) (T₀ : K[X]) (U₀ : Matrix ι ι K[X]),
      T₀ ≠ 0 ∧
      (∀ i, ∃ v : ι → LaurentPolynomial K,
        basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)) ∧
      (∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F T₀ *
        basis.repr (rationalFourierDifferentiation A (basis i)) j) ∧
      (∃ (D : ℕ) (exceptional : Finset (FinitePlace K)), ∀ v ∉ exceptional,
        ∀ {r : ℝ≥0∞}, 0 < r →
          (∀ k : ℕ, r ≤ matrixLaurentRadius
            (p.map fun f => laurentSeriesMap (finitePlacePadicEmbedding v) (f.coeff k))) →
          numberFieldConnectionDefect T₀ U₀ v ≤ (1 + (D : ℝ)) *
            fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) r) ∧
      let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
        numberFieldConnectionDefect T₀ U₀ v
      let coeff (j : ι) (v : ι → LaurentPolynomial K) (t n : ℕ) :=
        e ((n.factorial : K) *
          ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v).coeff (n : ℤ)).coeff t)
      ((∃ C, ∀ q, budget q ≤ C) ↔ ∀ j v t, HasStrictEArithmetic (coeff j v t)) ∧
        ((budget =o[atTop] fun q => Real.log (q : ℝ)) ↔ ∀ j v t, WideE.HasWideEArithmetic (coeff j v t)) := by
  obtain ⟨n, m, hn, hValue, hClass⟩ := exists_ramifiedExponentClasses a hDistinct
  have hCast (k : b) : (m k : K) / (n : K) = (a k : K) := by exact_mod_cast hValue k
  have ha (k : b) (r : ℤ) : (a k : K) ≠ (r : K) := by
    intro h
    exact hNoninteger k r (by exact_mod_cast h)
  have hDen (k : b) : (a k).den ∣ n := by
    have h := Rat.den_dvd (m k) (n : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, hValue k] at h
    exact_mod_cast h
  obtain ⟨basis, V, M, L, Z, T, U, hLaurent, hNil, hV, hT, hZ₀, hFactor, hZ, hEntry, hGauge,
    modes, dLog, hModes, hExtract⟩ :=
    exists_regularEulerFrame_of_fourierLogFrame A hRank n hn classOf m hClass
      (fun k => (a k : K)) hCast ha p hp hSource
  let B : Matrix ι ι F := Matrix.of fun i j => basis.repr (rationalFourierDifferentiation A (basis i)) j
  obtain ⟨T₀, hT₀, U₀, hOriginal⟩ := exists_polynomial_matrix_clearing K (d + 1) B
  obtain ⟨S₀, U₁, W₁, hS, hEuler, hT', hU', hChange⟩ := hGauge
  let DRadius := max (S₀ * Polynomial.X).natDegree
    ((Finset.univ : Finset (ι × ι)).sup fun ij => (U₁ ij.1 ij.2).natDegree)
  let exceptional := finitePlacesUpTo (numberFieldPrimeFiber K) n
  have hTame (v : FinitePlace K) (hv : v ∉ exceptional) : ¬ finitePlaceRationalPrime v ∣ n := by
    intro hDvd
    have hLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hDvd
    have hPrime : finitePlaceRationalPrime v ∈ rationalPrimesUpTo n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hLe), finitePlaceRationalPrime_prime v⟩
    have hFiber := (mem_numberFieldPrimeFiber_iff (finitePlaceRationalPrime v) v).mpr rfl
    exact hv (Finset.mem_biUnion.mpr ⟨finitePlaceRationalPrime v, hPrime, hFiber⟩)
  have hDefect (v : FinitePlace K) (hv : v ∉ exceptional) {r : ℝ≥0∞} (hr : 0 < r)
      (hR : ∀ k : ℕ, r ≤ matrixLaurentRadius
        (p.map fun f => laurentSeriesMap (finitePlacePadicEmbedding v) (f.coeff k))) :
      numberFieldConnectionDefect T₀ U₀ v ≤ (1 + (DRadius : ℝ)) *
        fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) r := by
    have hSDeg : (S₀ * Polynomial.X).natDegree ≤ DRadius := le_max_left _ _
    have hUDeg (i j : ι) : (U₁ i j).natDegree ≤ DRadius :=
      (Finset.le_sup (f := fun ij : ι × ι => (U₁ ij.1 ij.2).natDegree)
        (Finset.mem_univ (i, j))).trans (le_max_right _ _)
    exact finitePlace_rationalFourier_defect_le_of_sourceLogRadii v n hn (hTame v hv) A basis hLaurent
      (m ∘ classOf) (a ∘ classOf) (fun j => hNoninteger (classOf j)) (fun j => ha (classOf j))
      (fun j hj => hTame v hv (hj.trans (hDen (classOf j)))) p V M hNil hEntry T₀ S₀ hT₀ hS U₀ U₁
      DRadius hSDeg hUDeg hOriginal hEuler hV r hr hR
  have hLaurentRepresentatives := hLaurent
  choose row hrow using hLaurentRepresentatives
  let w : Matrix ι ι (LaurentPolynomial K) := Matrix.of row
  obtain ⟨hGalochkinStrict, hGalochkinWide⟩ := rationalFourier_normalizedFrame_galochkin_prefixes
    A basis w hrow n hn (m ∘ classOf) (a ∘ classOf) (fun j => ha (classOf j))
    p V.val hEntry L Z.val hFactor hZ₀ T hT U M hNil hZ e
  have hTNe : T ≠ 0 := fun h => hT (by simp [h])
  obtain ⟨hBudgetStrict, hBudgetWide⟩ :=
    numberFieldConnectionDefectBudget_of_prefixArithmetic (T * Polynomial.X)
      (mul_ne_zero hTNe Polynomial.X_ne_zero) U
  let normalizedDefect := numberFieldConnectionDefect (T * Polynomial.X) U
  let originalDefect := numberFieldConnectionDefect T₀ U₀
  have hComparison (v : FinitePlace K) (hv : v ∉ exceptional) :
      originalDefect v ≤ 1 * normalizedDefect v := by
    have hReciprocal := finitePlace_rationalFourierEuler_defect_eq_of_tame v n hn (hTame v hv)
      B T₀ S₀ hT₀ hS U₀ U₁ hOriginal hEuler
    have hNormalized := numberFieldConnectionDefect_eq_of_cancelledLaurentEulerGauge S₀ T hS hTNe
      U₁ W₁ U S₀.natTrailingDegree hT' hU' L hChange v
    simpa only [one_mul, originalDefect, normalizedDefect] using (hReciprocal.trans hNormalized).le
  obtain ⟨s₀, D, hD, hInt, hStrict, hWide⟩ := numberField_powerSeries_denominators_of_reciprocalFourierGauge
    n hn B T₀ hT₀ U₀ hOriginal S₀ T hS hT U₁ W₁ U L hEuler hT' hU' hChange Z M hNil hZ
  obtain ⟨hNormStrict, hNormWide⟩ := powerSeriesPrefixArithmetic_of_shiftedFrameDenominators Z s₀
  let input (N E : ℕ) := ∀ k ≤ N, ∀ i j, IsIntegral ℤ ((E : K) * PowerSeries.coeff K k (Z.val i j))
  let coeff (j : ι) (v : ι → LaurentPolynomial K) (t n : ℕ) :=
    e ((n.factorial : K) *
      ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v).coeff (n : ℤ)).coeff t)
  have hRow (j : ι) (v : ι → LaurentPolynomial K) :
      ((∃ C : ℝ, 1 ≤ C ∧ ∀ N, ∃ E : ℕ, 0 < E ∧ (E : ℝ) ≤ C ^ (N + 1) ∧ input N E) →
        ∀ t, HasStrictEArithmetic (coeff j v t)) ∧
      (HasSubfactorialPrefixDenominators input → ∀ t, WideE.HasWideEArithmetic (coeff j v t)) := by
    let s := logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) v
    obtain ⟨dSource, hSourceDegree⟩ := logLaurentRowFunctional_has_bounded_degree (fun i => p i j) v
    let u := fourierLogBlockEquiv (a (classOf j) : K) (ha (classOf j)) s
    have hDegree (k : ℤ) : (u.coeff k).natDegree ≤ dSource :=
      fourierLogBlockEquiv_degree_bound (a (classOf j) : K) (ha (classOf j)) s dSource hSourceDegree k
    have hUniform : HasUniformLogBound u (dSource + 1) := by
      intro k t ht
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hDegree k).trans_lt (by omega))
    let f := finiteLogLaurentTranspose (dSource + 1) u
    have hf : logPolynomialToCoefficientSeries f = u :=
      logPolynomialToCoefficientSeries_finiteLogLaurentTranspose (dSource + 1) u hUniform
    let loc := (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v)
    let ρ (i : ι) : F := rationalFourierReciprocal n hn (basis.repr loc i)
    have hCoeff (k t : ℕ) : (u.coeff (k : ℤ)).coeff t =
        (∑ i, ordinaryLaurentExpansion (ρ i) *
          ((laurentPolynomialToSeries.toRingHom.mapMatrix L.val * (ofPowerSeries ℤ K).mapMatrix Z.val) *
            (modes t).map (algebraMap K K⸨X⸩)) i j).coeff ((n : ℤ) * (k : ℤ) + m (classOf j)) := by
      rw [← hf, logPolynomialToCoefficientSeries_double_coeff, ← hFactor]
      exact (hExtract j v f (k : ℤ) t hf).symm
    exact fourierFrame_hasSourceArithmetic ρ L.val Z.val modes j dLog hModes n (m (classOf j))
      (a (classOf j)) (ha (classOf j)) s dSource hSourceDegree hCoeff T hT U M hZ₀ hZ e
  refine ⟨basis, T₀, U₀, hT₀, hLaurent, hOriginal, ⟨DRadius, exceptional, hDefect⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hBudget j v t
    obtain ⟨C, hC, hBound⟩ := hStrict hBudget
    exact (hRow j v).1 (hNormStrict ⟨C, hC, fun N => ⟨D N, hD N, hBound N, hInt N⟩⟩) t
  · intro hRows
    exact bounded_defectBudget_of_comparison exceptional normalizedDefect originalDefect 1 zero_le_one
      (fun _ => radiusDefect_nonneg 1 _) (fun _ => radiusDefect_nonneg 1 _) hComparison
      (finitePlacesUpTo (numberFieldPrimeFiber K))
      (hBudgetStrict (hGalochkinStrict fun i j k => hRows j (w i) k))
  · intro hBudget j v t
    have hBounds := (hWide hBudget).2
    apply (hRow j v).2 _ t
    apply hNormWide
    intro ε hε
    obtain ⟨C, hC, hBound⟩ := hBounds ε hε
    exact ⟨C, hC, fun N => ⟨D N, hD N, hBound N, hInt N⟩⟩
  · intro hRows
    exact littleO_defectBudget_of_comparison exceptional normalizedDefect originalDefect 1 zero_le_one
      (fun _ => radiusDefect_nonneg 1 _) (fun _ => radiusDefect_nonneg 1 _) hComparison
      (finitePlacesUpTo (numberFieldPrimeFiber K))
      (hBudgetWide (hGalochkinWide fun i j k => hRows j (w i) k))

end EValuesFactorization
