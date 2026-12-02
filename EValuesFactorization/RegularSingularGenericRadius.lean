import EValuesFactorization.PadicRegularSingularSolution

/-! Generic solubility inside the ordinary radius of a regular-singular reduction. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {ρ : ℝ≥0} {d : ℕ}

private theorem gaussPoint_norm (hρ : 0 < ρ) :
    ‖CompletedGaussField.point (K := K) hρ‖₊ = ρ := by
  have h := CompletedGaussField.isGaussPoint (K := K) hρ (X : K[X])
  simpa [gaussNNNorm, Polynomial.support_X, Polynomial.coeff_X] using h

private theorem completedGauss_norm_algebraMap (hρ : 0 < ρ) (a : K) :
    ‖algebraMap K (CompletedGaussField K hρ) a‖ = ‖a‖ := by
  have h := CompletedGaussField.isGaussPoint (K := K) hρ (Polynomial.C a)
  rw [eval₂_C, gaussNNNorm_C] at h
  exact congrArg NNReal.toReal h

variable [CompleteSpace K] [CharZero K]

/-- Every disk inside the ordinary radius of the reduction is soluble at its
Gauss point when the split residue has p-integral eigenvalues. -/
theorem le_gaussPointFundamentalMatrix_radius_of_regularSingular
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] (hρ : 0 < ρ)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x)
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (hDet : Y.det ≠ 0)
    (hRadius : (ρ : ℝ≥0∞) < matrixPowerSeriesRadius Y)
    (hY : (Polynomial.coeToPowerSeries.ringHom (X * T)) • formalMatrixDerivative Y =
      (PowerSeries.X : K⟦X⟧) • (Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) -
        Polynomial.coeToPowerSeries.ringHom T • (Y * (PowerSeries.C K).mapMatrix M)) :
    (ρ : ℝ≥0∞) ≤ matrixPowerSeriesRadius (gaussPointFundamentalMatrix hρ T U) := by
  let L := CompletedGaussField K hρ
  letI : Fact (0 < ρ) := ⟨hρ⟩
  let φ : K →+* L := algebraMap K L
  letI : CharZero L := charZero_of_injective_algebraMap φ.injective
  let f : ℚ_[p] →+* L := φ.comp (algebraMap ℚ_[p] K)
  letI : NormedAlgebra ℚ_[p] L :=
    { f.toAlgebra with
      norm_smul_le := fun a b => by
        change ‖f a * b‖ ≤ ‖a‖ * ‖b‖
        rw [norm_mul, show f a = φ (algebraMap ℚ_[p] K a) from rfl,
          completedGauss_norm_algebraMap hρ, norm_algebraMap'] }
  let g : ℤ_[p] →+* L := φ.comp (algebraMap ℤ_[p] K)
  letI : Algebra ℤ_[p] L := g.toAlgebra
  letI : IsBoundedSMul ℤ_[p] L := IsBoundedSMul.of_norm_smul_le fun a b => by
    change ‖g a * b‖ ≤ ‖a‖ * ‖b‖
    rw [norm_mul, show g a = φ (algebraMap ℤ_[p] K a) from rfl,
      completedGauss_norm_algebraMap hρ]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [Algebra.algebraMap_eq_smul_one, norm_one, mul_one] using
        (norm_smul_le a (1 : K))) (norm_nonneg b)
  let t := CompletedGaussField.point (K := K) hρ
  have htNorm : ‖t‖₊ = ρ := gaussPoint_norm hρ
  have ht : t ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at htNorm
    exact hρ.ne' htNorm.symm
  let M' : Matrix (Fin d) (Fin d) L := M.map φ
  have hCharpoly : M'.charpoly = M.charpoly.map φ := Matrix.charpoly_map _ _
  have hSplits' : M'.charpoly.Splits (RingHom.id L) := by
    rw [hCharpoly]
    exact (Polynomial.splits_id_iff_splits φ).mpr (Polynomial.splits_of_splits_id φ hSplit)
  have hRoots' : ∀ x ∈ M'.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] L a = x := by
    intro x hx
    rw [hCharpoly, Polynomial.roots_map φ hSplit] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨a, ha⟩ := hRoots y hy
    exact ⟨a, congrArg φ ha⟩
  obtain ⟨W, hW₀, hWRadius, hW⟩ :=
    exists_padicRegularSingularSolution_of_splits p ht M' hSplits' hRoots'
  have hWUnit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hW₀, Matrix.det_one]; exact isUnit_one))
  rw [htNorm] at hWRadius
  obtain ⟨Z, hZUnit, hZRadius, hZ⟩ := TateDisk.exists_generic_solution_of_regularSingular_reduction
    (CompletedGaussField.isGaussPoint hρ) ht T U M Y hDet hRadius hY W hWUnit hWRadius hW
  exact hZRadius.trans (le_gaussPointFundamentalMatrix_radius_of_solution hρ T hT U Z hZUnit hZ)

/-- The upper side of the regular-singular radius comparison follows from
solubility on each inner disk and the degrees of the polynomial clearing. -/
theorem log_ordinary_generic_matrix_radius_defect_le_of_regularSingular
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (M : Matrix (Fin d) (Fin d) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ x ∈ M.charpoly.roots, ∃ a : ℤ_[p], algebraMap ℤ_[p] K a = x)
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (hDet : Y.det ≠ 0)
    (hY : (Polynomial.coeToPowerSeries.ringHom (X * T)) • formalMatrixDerivative Y =
      (PowerSeries.X : K⟦X⟧) • (Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) -
        Polynomial.coeToPowerSeries.ringHom T • (Y * (PowerSeries.C K).mapMatrix M))
    {Rord y : ℝ} (hOrd : 0 < Rord) (hOrdLe : Real.log Rord ≤ y)
    (hRadius : ENNReal.ofReal Rord ≤ matrixPowerSeriesRadius Y) :
    let Rgen := (gaussPointMatrixCappedRadius T U y).toReal
    0 < Rgen ∧ Real.log (Real.exp y / Rgen) ≤ (1 + (D : ℝ)) * Real.log (Real.exp y / Rord) := by
  apply log_ordinary_generic_matrix_radius_defect_le T hT U D hTDegree hUDegree hOrd hOrdLe
  intro x hx
  have hLt : ENNReal.ofReal (Real.exp x) < matrixPowerSeriesRadius Y := by
    apply lt_of_lt_of_le _ hRadius
    apply (ENNReal.ofReal_lt_ofReal_iff hOrd).mpr
    simpa only [Real.exp_log hOrd] using Real.exp_lt_exp.mpr hx
  let hρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
  have hρeq : ((Real.exp x).toNNReal : ℝ≥0∞) = ENNReal.ofReal (Real.exp x) := rfl
  have h := le_gaussPointFundamentalMatrix_radius_of_regularSingular p hρ T hT U
    M hSplit hRoots Y hDet (hρeq.symm ▸ hLt) hY
  unfold gaussPointMatrixCappedRadius
  apply min_eq_left
  rwa [hρeq] at h

end EValuesFactorization
