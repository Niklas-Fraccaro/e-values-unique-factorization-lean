import EValuesFactorization.MatrixDerivativeOperator
import EValuesFactorization.NormAdaptedEulerBasis
import EValuesFactorization.TateMeromorphicUnitBallDVR

/-! Analytic changes of basis from the stable lattice over the normed
meromorphic field of the unit Tate disk. -/

noncomputable section

open StrictEUnit
open scoped NNReal Matrix PowerSeries

namespace EValuesFactorization.TateDisk

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance : Fact (0 < (1 : ℝ≥0)) := ⟨zero_lt_one⟩

local notation "A₁" => TateDisk K 1
local notation "F₁" => UnitMeromorphicGaussField K
local notation "R₁" => normUnitBall (UnitMeromorphicGaussField K)

set_option maxHeartbeats 2300000 in
/-- Factor the matrix of a stable meromorphic lattice into an analytic unit
and an integral matrix with integral inverse. This preserves the explicit
forward and inverse norms and makes the analytic connection integral. -/
theorem exists_normAdaptedEulerGauge_unitDisk_of_powerBound
    (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖)
    (N : Matrix ι ι A₁) {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C) (hN : ∀ i j, ‖N i j‖ ≤ C)
    (hBound : ∀ (n : ℕ) (x : ι → F₁), ‖x‖ ≤ 1 →
      ‖(⇑(matrixDerivativeOperator unitMeromorphicGaussEulerDerivation
        ((algebraMap A₁ F₁).mapMatrix N)) : (ι → F₁) → (ι → F₁))^[n] x‖ ≤ B) :
    ∃ U : (Matrix ι ι A₁)ˣ,
      (∀ i j, ‖(U : Matrix ι ι A₁) i j‖ ≤ C ^ (Fintype.card ι - 1)) ∧
      (∀ i j, ‖(↑U⁻¹ : Matrix ι ι A₁) i j‖ ≤ 1) ∧
      (∀ i j, ‖((↑U⁻¹ : Matrix ι ι A₁) *
        ((U : Matrix ι ι A₁).map euler - N * (U : Matrix ι ι A₁))) i j‖ ≤ 1) := by
  letI : IsDiscreteValuationRing R₁ := isDiscreteValuationRing_unitMeromorphicGaussField_of_normGap π hπ₀ hπ hGap
  let θ := algebraMap A₁ F₁
  let δ : Derivation K F₁ F₁ := unitMeromorphicGaussEulerDerivation
  let NF := θ.mapMatrix N
  let D := matrixDerivativeOperator δ NF
  let S := vectorNormUnitBall F₁ ι
  let L := derivativeStableSpan D S
  let c := C ^ (Fintype.card ι - 1)
  have hc : 0 ≤ c := pow_nonneg (zero_le_one.trans hC) _
  have hNF (i j : ι) : ‖NF i j‖ ≤ C := by
    change ‖θ (N i j)‖ ≤ C
    rw [norm_algebraMap_unitMeromorphicGaussField]
    exact hN i j
  have hGrowth := norm_matrixDerivativeOperator_le δ norm_unitMeromorphicGaussEulerDerivation_le NF hC hNF
  have hLBound (x : ι → F₁) (hx : x ∈ L) : ‖x‖ ≤ c :=
    norm_le_of_mem_stable_vectorNormUnitBall δ D norm_unitMeromorphicGaussEulerDerivation_le
      (matrixDerivativeOperator_smul δ NF) hB hC hGrowth hBound hx
  obtain ⟨H, hHCols, hHNorm, hHInv, hCoord⟩ := exists_matrixUnit_of_bounded_vectorNormLattice L
    (le_derivativeStableSpan D S) hLBound
  let HF := (H : Matrix ι ι F₁)
  let HI := (↑H⁻¹ : Matrix ι ι F₁)
  have hHDet : HF.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det HF).mp H.isUnit)
  let ht := CompletedGaussField.isGaussPoint (K := K) (zero_lt_one : 0 < (1 : ℝ≥0))
  obtain ⟨U, Jm, hFac, hJm, hJmNorm, hJmInv⟩ :=
    exists_dworkChristolMatrixFactorization (normResidueMap K) normResidueMap_surjective
      normResidueMap_eq_zero_iff π hπ₀ hπ hGap (evalMeromorphicAtGauss le_rfl ht)
      (norm_evalMeromorphicAtGauss_algebraMap_sameRadius ht) (HF : Matrix ι ι (Meromorphic K 1)) hHDet
  let J : Matrix ι ι F₁ := Jm
  let UF := θ.mapMatrix (U : Matrix ι ι A₁)
  let UI := θ.mapMatrix (↑U⁻¹ : Matrix ι ι A₁)
  have hFacF : HF = UF * J := hFac
  have hJDet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJm
  have hJNorm (i j : ι) : ‖J i j‖ ≤ 1 := hJmNorm i j
  have hJInv (i j : ι) : ‖J⁻¹ i j‖ ≤ 1 := hJmInv i j
  have hUF : UF = HF * J⁻¹ := by
    rw [hFacF, mul_assoc, Matrix.mul_nonsing_inv J hJDet, mul_one]
  have hUFUI : UF * UI = 1 := by
    change θ.mapMatrix (U : Matrix ι ι A₁) * θ.mapMatrix (↑U⁻¹ : Matrix ι ι A₁) = 1
    rw [← map_mul, U.mul_inv, map_one]
  have hUI : UI = J * HI := by
    have hProd : (J * HI) * UF = 1 := by
      rw [hUF, mul_assoc, ← mul_assoc HI HF, show HI * HF = 1 from H.inv_mul,
        one_mul, Matrix.mul_nonsing_inv J hJDet]
    calc
      _ = ((J * HI) * UF) * UI := by rw [hProd, one_mul]
      _ = J * HI := by rw [mul_assoc, hUFUI, mul_one]
  have hProduct (P Q : Matrix ι ι F₁) {g : ℝ} (hg : 0 ≤ g)
      (hP : ∀ i j, ‖P i j‖ ≤ g) (hQ : ∀ i j, ‖Q i j‖ ≤ 1) (i j : ι) : ‖(P * Q) i j‖ ≤ g := by
    have hCol : ‖fun k => Q k j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun k => hQ k j)
    exact (norm_le_pi_norm (P *ᵥ (fun k => Q k j)) i).trans
      ((norm_mulVec_le_of_entry_norm_le P _ hg hP).trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hCol hg))
  have hUCol (j : ι) : (fun i => UF i j) ∈ L := by
    let b (k : ι) : R₁ := ⟨J⁻¹ k j, hJInv k j⟩
    have hEq : (fun i => UF i j) = ∑ k, b k • fun i => HF i k := by
      rw [hUF]
      funext i
      simp only [Matrix.mul_apply, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    rw [hEq]
    exact Submodule.sum_mem L (fun k _ => L.smul_mem (b k) (hHCols k))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i j
    rw [← norm_algebraMap_unitMeromorphicGaussField]
    change ‖UF i j‖ ≤ c
    rw [hUF]
    exact hProduct HF J⁻¹ hc hHNorm hJInv i j
  · intro i j
    rw [← norm_algebraMap_unitMeromorphicGaussField]
    change ‖UI i j‖ ≤ 1
    rw [hUI]
    exact hProduct J HI zero_le_one hJNorm hHInv i j
  · intro i j
    let B₀ := (U : Matrix ι ι A₁).map euler - N * (U : Matrix ι ι A₁)
    let v := D (fun k => UF k j)
    have hv : v ∈ L := derivativeStableSpan_apply_mem D S (hUCol j)
    have hvRep : v = fun k => θ (B₀ k j) := by
      funext k
      change δ (θ ((U : Matrix ι ι A₁) k j)) - (NF * UF) k j = θ (B₀ k j)
      have hMul : (NF * UF) k j = θ ((N * (U : Matrix ι ι A₁)) k j) :=
        (congrArg (fun Q : Matrix ι ι F₁ => Q k j) (θ.mapMatrix.map_mul N (U : Matrix ι ι A₁))).symm
      rw [unitMeromorphicGaussEulerDerivation_algebraMap, hMul, ← θ.map_sub]
      rfl
    have hV : ‖HI *ᵥ v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hCoord v hv)
    change ‖((↑U⁻¹ : Matrix ι ι A₁) * B₀) i j‖ ≤ 1
    rw [← norm_algebraMap_unitMeromorphicGaussField]
    have hEqu : θ (((↑U⁻¹ : Matrix ι ι A₁) * B₀) i j) = (UI *ᵥ v) i := by
      rw [hvRep]
      change (θ.mapMatrix ((↑U⁻¹ : Matrix ι ι A₁) * B₀)) i j = (UI * θ.mapMatrix B₀) i j
      rw [map_mul]
    rw [hEqu, hUI, ← Matrix.mulVec_mulVec]
    exact (norm_le_pi_norm (J *ᵥ (HI *ᵥ v)) i).trans
      ((norm_mulVec_le_of_entry_norm_le J _ zero_le_one hJNorm).trans (by simpa only [one_mul] using hV))

private theorem exists_matrixEntryBound (G : Matrix ι ι F₁) : ∃ b : ℝ, 1 ≤ b ∧ ∀ i j, ‖G i j‖ ≤ b := by
  let bound := ∑ a : ι × ι, ‖G a.1 a.2‖
  have hb : 0 ≤ bound := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨bound + 1, by linarith, fun i j => ?_⟩
  have h : ‖G i j‖ ≤ bound := Finset.single_le_sum (fun (a : ι × ι) _ => norm_nonneg (G a.1 a.2))
    (Finset.mem_univ (i, j))
  exact h.trans (le_add_of_nonneg_right zero_le_one)

set_option maxHeartbeats 1400000 in
/-- On the unit Tate disk over a discretely normed coefficient field, an
invertible analytic reduction to a nilpotent residue gives a norm-adapted
analytic Euler gauge with the rank-minus-one cost. -/
theorem exists_normAdaptedEulerGauge_unitDisk_of_nilpotent_reduction
    (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖)
    (N : Matrix ι ι A₁) (Y : (Matrix ι ι A₁)ˣ) (M : Matrix ι ι K) {d : ℕ} (hNil : M ^ d = 0)
    (hY : (Y : Matrix ι ι A₁).map euler = N * (Y : Matrix ι ι A₁) -
      (Y : Matrix ι ι A₁) * (algebraMap K A₁).mapMatrix M)
    {C : ℝ} (hC : 1 ≤ C) (hN : ∀ i j, ‖N i j‖ ≤ C) :
    ∃ U : (Matrix ι ι A₁)ˣ,
      (∀ i j, ‖(U : Matrix ι ι A₁) i j‖ ≤ C ^ (Fintype.card ι - 1)) ∧
      (∀ i j, ‖(↑U⁻¹ : Matrix ι ι A₁) i j‖ ≤ 1) ∧
      (∀ i j, ‖((↑U⁻¹ : Matrix ι ι A₁) *
        ((U : Matrix ι ι A₁).map euler - N * (U : Matrix ι ι A₁))) i j‖ ≤ 1) := by
  let θ := algebraMap A₁ F₁
  let δ : Derivation K F₁ F₁ := unitMeromorphicGaussEulerDerivation
  let NF := θ.mapMatrix N
  let MF := (θ.comp (algebraMap K A₁)).mapMatrix M
  let YF := Units.map θ.mapMatrix.toMonoidHom Y
  have hMF : MF.map δ = 0 := by
    ext i j : 1
    change δ (θ (algebraMap K A₁ (M i j))) = 0
    have h : euler (algebraMap K A₁ (M i j)) = 0 := by
      apply taylor_injective 1
      rw [taylor_euler, taylor_algebraMap, map_zero]
      simp [powerSeriesEuler]
    rw [unitMeromorphicGaussEulerDerivation_algebraMap, h, map_zero]
  have hNilF : MF ^ d = 0 := by
    change ((θ.comp (algebraMap K A₁)).mapMatrix M) ^ d = 0
    rw [← map_pow, hNil, map_zero]
  have hYF : (YF : Matrix ι ι F₁).map δ = NF * (YF : Matrix ι ι F₁) - (YF : Matrix ι ι F₁) * MF := by
    have hMap : (YF : Matrix ι ι F₁).map δ = θ.mapMatrix ((Y : Matrix ι ι A₁).map euler) := by
      ext i j : 1
      exact unitMeromorphicGaussEulerDerivation_algebraMap _
    rw [hMap, hY, map_sub, map_mul, map_mul]
    rfl
  obtain ⟨a, ha, haY⟩ := exists_matrixEntryBound (YF : Matrix ι ι F₁)
  obtain ⟨b, hb, hbY⟩ := exists_matrixEntryBound (↑YF⁻¹ : Matrix ι ι F₁)
  obtain ⟨e, he, heM⟩ := exists_matrixEntryBound MF
  have hCost : 0 ≤ a * (e ^ (d - 1) * b) :=
    mul_nonneg (zero_le_one.trans ha) (mul_nonneg (pow_nonneg (zero_le_one.trans he) _) (zero_le_one.trans hb))
  apply exists_normAdaptedEulerGauge_unitDisk_of_powerBound π hπ₀ hπ hGap N hCost hC hN
  intro n x hx
  exact (norm_iterate_matrixDerivativeOperator_le_of_nilpotent_reduction δ norm_unitMeromorphicGaussEulerDerivation_le
    NF MF hMF YF hYF hNilF (zero_le_one.trans ha) (zero_le_one.trans hb) he haY hbY heM n x).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hCost)

end EValuesFactorization.TateDisk
