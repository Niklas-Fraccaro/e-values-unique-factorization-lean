import EValuesFactorization.DworkTateFactorization
import EValuesFactorization.NormedFieldResidue
import EValuesFactorization.TateGaussRadiusTarget

/-! Dwork--Christol factorization with the actual Gauss norm and coefficient residue field. -/

noncomputable section

open scoped NNReal Polynomial

namespace EValuesFactorization.TateDisk

section Reduction

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))]

/-- Canonical reduction of the Tate unit ball to the coefficient residue
polynomial ring. -/
def unitDiskResidueMap (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Fact (0 < (1 : ℝ≥0))] : normUnitBall (TateDisk K 1) →+* (NormResidueField K)[X] :=
  unitDiskReduction (normResidueMap K) (fun a => (normResidueMap_eq_zero_iff a).mpr)

theorem unitDiskResidueMap_surjective : Function.Surjective (unitDiskResidueMap K) :=
  unitDiskReduction_surjective _ _ normResidueMap_surjective

set_option maxHeartbeats 500000 in
theorem unitDiskResidueMap_eq_zero_iff (a : normUnitBall (TateDisk K 1)) :
    unitDiskResidueMap K a = 0 ↔ ‖(a : TateDisk K 1)‖ < 1 := by
  let red : normUnitBall K →+* NormResidueField K := normResidueMap K
  have hRed (b : normUnitBall K) : red b = 0 ↔ ‖(b : K)‖ < 1 := normResidueMap_eq_zero_iff b
  change unitDiskReduction red (fun b => (hRed b).mpr) a = 0 ↔ ‖(a : TateDisk K 1)‖ < 1
  exact unitDiskReduction_eq_zero_iff red hRed a

end Reduction

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]

theorem norm_evalMeromorphicAtGauss_algebraMap_sameRadius
    {r : ℝ≥0} [Fact (0 < r)] {t : E} (ht : IsGaussPoint (K := K) r t) (f : TateDisk K r) :
    ‖evalMeromorphicAtGauss le_rfl ht (algebraMap (TateDisk K r) (Meromorphic K r) f)‖ = ‖f‖ := by
  have h : restrict (le_refl r) f = f := (taylor_injective r) (taylor_restrict le_rfl f)
  rw [norm_evalMeromorphicAtGauss_algebraMap, h]

variable [Fact (0 < (1 : ℝ≥0))] {ι : Type*} [Fintype ι] [DecidableEq ι] {t : E}

/-- Every invertible meromorphic matrix on the Tate unit disk over a locally
compact coefficient field factors into a Tate matrix unit and a matrix
bounded along with its inverse at the Gauss point. -/
theorem exists_dworkChristolMatrixFactorization_atGauss [LocallyCompactSpace K]
    (ht : IsGaussPoint (K := K) 1 t) (H : Matrix ι ι (Meromorphic K 1)) (hH : H.det ≠ 0) :
    let ev := evalMeromorphicAtGauss le_rfl ht
    ∃ (U : (Matrix ι ι (TateDisk K 1))ˣ) (L : Matrix ι ι (Meromorphic K 1)),
      H = (algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix
        (U : Matrix ι ι (TateDisk K 1)) * L ∧ IsUnit L ∧
      (∀ i j, ‖ev (L i j)‖ ≤ 1) ∧ (∀ i j, ‖ev (L⁻¹ i j)‖ ≤ 1) := by
  obtain ⟨π, hπ₀, hπ, hGap⟩ := exists_uniformizer_normGap (K := K)
  exact exists_dworkChristolMatrixFactorization (normResidueMap K) normResidueMap_surjective
    normResidueMap_eq_zero_iff π hπ₀ hπ hGap (evalMeromorphicAtGauss le_rfl ht)
    (norm_evalMeromorphicAtGauss_algebraMap_sameRadius ht) H hH

/-- Finite-dimensional normed p-adic extensions satisfy the coefficient
conditions for Gauss-point Dwork--Christol factorization. -/
theorem exists_dworkChristolMatrixFactorization_atGauss_of_finiteDimensional_padic
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (ht : IsGaussPoint (K := K) 1 t) (H : Matrix ι ι (Meromorphic K 1)) (hH : H.det ≠ 0) :
    let ev := evalMeromorphicAtGauss le_rfl ht
    ∃ (U : (Matrix ι ι (TateDisk K 1))ˣ) (L : Matrix ι ι (Meromorphic K 1)),
      H = (algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix
        (U : Matrix ι ι (TateDisk K 1)) * L ∧ IsUnit L ∧
      (∀ i j, ‖ev (L i j)‖ ≤ 1) ∧ (∀ i j, ‖ev (L⁻¹ i j)‖ ≤ 1) := by
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  exact exists_dworkChristolMatrixFactorization_atGauss ht H hH

end EValuesFactorization.TateDisk
