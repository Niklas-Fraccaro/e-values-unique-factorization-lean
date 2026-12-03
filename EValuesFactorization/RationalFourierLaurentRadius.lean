import EValuesFactorization.FourierLogBlockRadius
import EValuesFactorization.LaurentRamificationRadius
import EValuesFactorization.LaurentMatrixRadiusNormalization
import EValuesFactorization.RationalFourierLaurentBasis
import EValuesFactorization.RationalFourierSourceFrame

/-! The ordinary radius of the actual Fourier frame in a basis lifted from Laurent vectors. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix PowerSeries Polynomial ENNReal

namespace EValuesFactorization

variable {K E ι : Type*} [Field K] [CharZero K] [NontriviallyNormedField E]
  [IsUltrametricDist E] [CharZero E] [Fintype ι] [DecidableEq ι]

local notation "P" => (K⸨X⸩)[X]
local notation "F" => RatFunc K

omit [IsUltrametricDist E] [CharZero E] in
private theorem map_logLaurentRowFunctional_mode (φ : K →+* E)
    (p : Matrix ι ι P) (W : Matrix ι ι (LaurentPolynomial K)) (i j : ι) (k : ℕ) :
    (logCoefficientFieldMap φ
      (logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (W i))).map
        (Polynomial.lcoeff E k) =
    (laurentPolynomialToSeries.toRingHom.mapMatrix (W.map (mapLaurentPolynomialCoefficients φ)) *
      p.map (fun f => laurentSeriesMap φ (f.coeff k))) i j := by
  let g : P := ∑ l, Polynomial.C (laurentPolynomialToSeries (W i l)) * p l j
  have hg : logPolynomialToCoefficientSeries g =
      logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (W i) := by
    change logPolynomialToCoefficientSeries g =
      ∑ l, logLaurentPolynomialEmbedding (W i l) * logPolynomialToCoefficientSeries (p l j)
    simp only [g, map_sum, map_mul, logPolynomialToCoefficientSeries_C, logLaurentPolynomialEmbedding,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
    rfl
  rw [← hg]
  apply HahnSeries.ext
  funext n
  change (((logPolynomialToCoefficientSeries g).coeff n).map φ).coeff k = _
  rw [Polynomial.coeff_map, logPolynomialToCoefficientSeries_double_coeff]
  change (laurentSeriesMap φ (g.coeff k)).coeff n = _
  congr 1
  simp only [g, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, map_sum, map_mul,
    Matrix.mul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  apply HahnSeries.ext
  funext m
  change (laurentSeriesMap φ (laurentPolynomialToSeries (W i l))).coeff m =
    (laurentPolynomialToSeries (mapLaurentPolynomialCoefficients φ (W i l))).coeff m
  simp only [laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff, mapLaurentPolynomialCoefficients_apply]

/-- In the actual Laurent-supported rational quotient basis, the transformed prefactor
has the centered radius obtained from the source log modes by the factorial factor
and the common positive power ramification. The coefficient extension can be a
normalized completion at any finite place prime to the exponent denominators. -/
theorem le_matrixLaurentRadius_of_rationalFourierLaurentBasis
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] E]
    (φ : K →+* E) (A : Matrix ι ι (LaurentPolynomial K))
    (basis : Basis ι F (RationalFourierSpace A))
    (hLaurent : ∀ i, ∃ v : ι → LaurentPolynomial K,
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v))
    (q : ℕ) (hq : q ≠ 0) (m : ι → ℤ) (a : ι → ℚ)
    (ha : ∀ j (z : ℤ), a j ≠ (z : ℚ)) (haK : ∀ j (z : ℤ), (a j : K) ≠ (z : K))
    (hDen : ∀ j, ¬ prime ∣ (a j).den)
    (p : Matrix ι ι P) (V : Matrix ι ι K⸨X⸩)
    (hEntry : ∀ (i j : ι) (v : ι → LaurentPolynomial K) (f : P),
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v) →
      logPolynomialToCoefficientSeries f =
        fourierLogBlockEquiv (a j : K) (haK j)
          (logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) v) →
      V i j = single (m j) (1 : K) * stage38_laurentRamification q hq (f.coeff 0))
    (r R : ℝ≥0∞)
    (hr : ∀ k : ℕ, r ≤ matrixLaurentRadius (p.map fun f => laurentSeriesMap φ (f.coeff k)))
    (hR : R ^ q ≤ r / (padicFactorialRadius prime : ℝ≥0∞)) :
    R ≤ matrixLaurentRadius ((laurentSeriesMap φ).mapMatrix V) := by
  classical
  choose v hv using hLaurent
  unfold matrixLaurentRadius matrixPowerSeriesRadius
  refine le_iInf fun i => le_iInf fun j => ?_
  let s := logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (v i)
  let u := fourierLogBlockEquiv (a j : K) (haK j) s
  let S := logCoefficientFieldMap φ s
  obtain ⟨d, hd⟩ := logLaurentRowFunctional_has_bounded_degree (fun l => p l j) (v i)
  have hDegree (n : ℤ) : (u.coeff n).natDegree ≤ d :=
    fourierLogBlockEquiv_degree_bound _ _ s d hd n
  have hBound : HasUniformLogBound u (d + 1) := by
    intro n k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hDegree n).trans_lt (by omega))
  let f := finiteLogLaurentTranspose (d + 1) u
  have hf : logPolynomialToCoefficientSeries f = u :=
    logPolynomialToCoefficientSeries_finiteLogLaurentTranspose (d + 1) u hBound
  have hV := hEntry i j (v i) f (hv i) hf
  have hEntryDegree (n : ℕ) : (S.coeff n).natDegree ≤ d := by
    change ((s.coeff (n : ℤ)).map φ).natDegree ≤ d
    exact Polynomial.natDegree_map_le.trans (hd n)
  let W : Matrix ι ι (LaurentPolynomial K) := Matrix.of v
  have hSource (k : ℕ) (_ : k ≤ d) :
      r ≤ powerSeriesRadius (laurentPowerTail (S.map (Polynomial.lcoeff E k)) 0) := by
    rw [show S.map (Polynomial.lcoeff E k) = _ from map_logLaurentRowFunctional_mode φ p W i j k]
    let M := laurentPolynomialToSeries.toRingHom.mapMatrix (W.map (mapLaurentPolynomialCoefficients φ)) *
      p.map (fun f => laurentSeriesMap φ (f.coeff k))
    exact (hr k).trans ((le_matrixLaurentRadius_mul_finiteLaurentMatrix
      (W.map (mapLaurentPolynomialCoefficients φ))
      (p.map (fun f => laurentSeriesMap φ (f.coeff k)))).trans
      (matrixPowerSeriesRadius_le_entry (M.map fun g => laurentPowerTail g 0) i j))
  have haE (z : ℤ) : (a j : E) ≠ (z : E) := by
    exact_mod_cast ha j z
  have hUnramified : laurentSeriesMap φ (f.coeff 0) =
      (fourierLogBlockEquiv (a j : E) haE S).map (Polynomial.lcoeff E 0) := by
    have hMap : logCoefficientFieldMap φ u = fourierLogBlockEquiv (a j : E) haE S := by
      simpa only [u, S, map_ratCast] using fourierLogBlockEquiv_field_map φ (a j : K) (haK j)
        (fun z hz => haK j z (φ.injective (by simpa only [map_intCast] using hz))) s
    rw [← hMap]
    apply HahnSeries.ext
    funext n
    change φ ((f.coeff 0).coeff n) = ((u.coeff n).map φ).coeff 0
    rw [← hf, Polynomial.coeff_map, logPolynomialToCoefficientSeries_double_coeff]
  change R ≤ powerSeriesRadius (laurentPowerTail (laurentSeriesMap φ (V i j)) 0)
  rw [hV, map_mul, laurentSeriesMap_single, map_one, laurentSeriesMap_stage38_laurentRamification]
  have hPower := hR.trans (le_radius_fourierLogBlockEquiv_logfree prime (a j) (ha j) haE
    (hDen j) S d hEntryDegree r hSource)
  rw [← hUnramified, ← powerSeriesRadius_laurentPowerTail_shifted_ramification_pow q hq (m j),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at hPower
  exact (ENNReal.rpow_le_rpow_iff (by exact_mod_cast Nat.pos_of_ne_zero hq : (0 : ℝ) < q)).mp hPower

end EValuesFactorization
