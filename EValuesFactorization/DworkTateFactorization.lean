import EValuesFactorization.TateUnitBallReduction
import EValuesFactorization.TateFractionCyclicVector
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Integer

/-! Dwork--Christol matrix factorization over the meromorphic unit Tate field. -/

noncomputable section

open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K k ι : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] [Field k] [Fintype ι] [DecidableEq ι]

local notation "A" => TateDisk K 1
local notation "B" => normUnitBall (TateDisk K 1)
local notation "M" => Meromorphic K 1

variable (red : normUnitBall K →+* k) (hSurj : Function.Surjective red)
  (hKernel : ∀ a : normUnitBall K, red a = 0 ↔ ‖(a : K)‖ < 1)
  (π : K) (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1)
  (hGap : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖)

include hSurj hKernel hπ₀ hπ hGap

/-- An integral Tate matrix with nonzero determinant factors into a Tate
matrix unit and an integral matrix with norm-one determinant. -/
theorem exists_unit_mul_unitDisk_norm_det_eq_one
    (G : Matrix ι ι B) (hG : G.det ≠ 0) :
    ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι B), ‖(L.det : A)‖ = 1 ∧
      (B).subtype.mapMatrix G = (U : Matrix ι ι A) * (B).subtype.mapMatrix L := by
  let r := unitDiskReduction red (fun a => (hKernel a).mpr)
  let p : A := algebraMap K A π
  have hp : ‖p‖ = ‖π‖ := norm_algebraMap' A π
  let pB : B := ⟨p, by change ‖p‖ ≤ 1; rw [hp]; exact hπ.le⟩
  have hUnit : IsUnit p := (isUnit_iff_ne_zero.mpr hπ₀).map (algebraMap K A)
  have hSmall : ‖(pB : A)‖ < 1 := hp.trans_lt hπ
  have hGap' (a : B) (ha : ‖(a : A)‖ < 1) : ‖(a : A)‖ ≤ ‖(pB : A)‖ := by
    obtain ⟨c, hc⟩ := exists_norm_eq_coeffField (a : A)
    rw [← hc]
    exact (hGap c (hc.trans_lt ha)).trans_eq hp.symm
  exact exists_unit_mul_matrix_norm_det_eq_one (TateDisk.norm_mul K 1) r
    (unitDiskReduction_surjective red _ hSurj) (unitDiskReduction_eq_zero_iff red hKernel)
    pB hUnit hSmall hGap' G hG

omit [CompleteSpace K] [DecidableEq ι] hSurj hKernel hGap in
private theorem exists_integral_scalar_multiple (G : Matrix ι ι A) :
    ∃ c : K, c ≠ 0 ∧ ∀ i j, ‖algebraMap K A c * G i j‖ ≤ 1 := by
  let b : ℝ≥0 := max 1 (Finset.univ.sup fun ij : ι × ι => ‖G ij.1 ij.2‖₊)
  have hB : 0 < (b : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (le_max_left (1 : ℝ≥0) _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hB) hπ
  refine ⟨π ^ n, pow_ne_zero _ hπ₀, fun i j => ?_⟩
  have hEntry : ‖G i j‖ ≤ (b : ℝ) := by
    have h := (Finset.le_sup (f := fun ij : ι × ι => ‖G ij.1 ij.2‖₊) (Finset.mem_univ (i, j))).trans
      (le_max_right (1 : ℝ≥0) _)
    exact_mod_cast h
  rw [TateDisk.norm_mul, norm_algebraMap', norm_pow]
  exact (mul_le_mul hn.le hEntry (norm_nonneg _) (inv_nonneg.mpr hB.le)).trans_eq
    (inv_mul_cancel₀ hB.ne')

/-- Scalar normalization extends integral determinant descent to every
analytic Tate matrix with nonzero determinant. -/
theorem exists_unit_mul_integralMatrix_norm_det_eq_one (G : Matrix ι ι A) (hG : G.det ≠ 0) :
    ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι B), ‖(L.det : A)‖ = 1 ∧
      G = (U : Matrix ι ι A) * (B).subtype.mapMatrix L := by
  obtain ⟨c, hc₀, hBounds⟩ := exists_integral_scalar_multiple π hπ₀ hπ G
  let a := algebraMap K A
  let I : B →+* A := (B).subtype
  let H : Matrix ι ι B := fun i j => ⟨a c * G i j, hBounds i j⟩
  have hH : I.mapMatrix H = a c • G := rfl
  have hNonzero : (I.mapMatrix H).det ≠ 0 := by
    rw [hH, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero a).mpr hc₀)) hG
  have hDet : H.det ≠ 0 := by
    intro h
    apply hNonzero
    rw [← I.map_det, h, map_zero]
  obtain ⟨U, L, hL, hFac⟩ := exists_unit_mul_unitDisk_norm_det_eq_one red hSurj hKernel π hπ₀ hπ hGap H hDet
  let w : Kˣ := Units.mk0 c hc₀
  let W := Units.map ((Matrix.scalar ι : A →+* Matrix ι ι A).comp a).toMonoidHom w⁻¹
  let W₀ : Matrix ι ι A := W
  let U₀ : Matrix ι ι A := U
  have hWU : W₀ = Matrix.diagonal (fun _ => a c⁻¹) := Matrix.scalar_apply (a c⁻¹)
  have hScalar : a c⁻¹ * a c = 1 := by rw [← a.map_mul, inv_mul_cancel₀ hc₀, a.map_one]
  have hUndo : W₀ * I.mapMatrix H = G := by
    rw [hWU, hH, ← Matrix.smul_eq_diagonal_mul, smul_smul, hScalar, one_smul]
  refine ⟨W * U, L, hL, ?_⟩
  change G = (W₀ * U₀) * I.mapMatrix L
  rw [mul_assoc, ← hFac, hUndo]

omit hSurj hKernel hπ₀ hπ hGap in
/-- A finite family of Tate fractions has an analytic common denominator of
Gauss norm exactly one. -/
theorem exists_norm_one_commonDenominator (H : Matrix ι ι M) :
    ∃ (D : A) (G : Matrix ι ι A), ‖D‖ = 1 ∧
      (algebraMap A M).mapMatrix G = algebraMap A M D • H := by
  let a := algebraMap K A
  let θ := algebraMap A M
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun ij : ι × ι => H ij.1 ij.2)
  have hEntry (i j : ι) : ∃ f : A, θ f = θ d.val * H i j := by
    obtain ⟨f, hf⟩ := hd (i, j)
    exact ⟨f, by simpa only [Algebra.smul_def] using hf⟩
  choose P hP using hEntry
  let G : Matrix ι ι A := P
  have hG : θ.mapMatrix G = θ d.val • H := Matrix.ext hP
  obtain ⟨c, hc⟩ := exists_norm_eq_coeffField (d.val : A)
  have hc' : 0 < ‖c‖ := hc.symm ▸ norm_pos_iff.mpr (nonZeroDivisors.ne_zero d.property)
  refine ⟨a c⁻¹ * d.val, a c⁻¹ • G, ?_, ?_⟩
  · rw [TateDisk.norm_mul, norm_algebraMap', norm_inv, ← hc, inv_mul_cancel₀ hc'.ne']
  · change (a c⁻¹ • G).map θ = θ (a c⁻¹ * d.val) • H
    rw [Matrix.map_smul' _ _ _ θ.map_mul]
    change θ (a c⁻¹) • θ.mapMatrix G = θ (a c⁻¹ * d.val) • H
    rw [hG, smul_smul, θ.map_mul]

/-- A meromorphic Tate matrix factors into a Tate matrix unit and a
meromorphic matrix whose entries and inverse entries have Gauss norm at
most one, as witnessed by an isometric Gauss evaluation. -/
theorem exists_dworkChristolMatrixFactorization {F : Type*} [NormedField F]
    (ev : M →+* F) (hev : ∀ f : A, ‖ev (algebraMap A M f)‖ = ‖f‖)
    (H : Matrix ι ι M) (hH : H.det ≠ 0) :
    ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι M),
      H = (algebraMap A M).mapMatrix (U : Matrix ι ι A) * L ∧ IsUnit L ∧
      (∀ i j, ‖ev (L i j)‖ ≤ 1) ∧ (∀ i j, ‖ev (L⁻¹ i j)‖ ≤ 1) := by
  let θ := algebraMap A M
  let I : B →+* A := (B).subtype
  obtain ⟨D, G, hD, hClear⟩ := exists_norm_one_commonDenominator H
  have hD₀ : D ≠ 0 := by intro h; rw [h, norm_zero] at hD; exact zero_ne_one hD
  have hθD : θ D ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hD₀)
  have hG : G.det ≠ 0 := by
    intro h
    have hMapped := θ.map_det G
    rw [h, θ.map_zero, hClear, Matrix.det_smul] at hMapped
    exact (mul_ne_zero (pow_ne_zero _ hθD) hH) hMapped.symm
  obtain ⟨U, B₀, hB, hFac⟩ := exists_unit_mul_integralMatrix_norm_det_eq_one red hSurj hKernel π hπ₀ hπ hGap G hG
  let J := θ.mapMatrix (I.mapMatrix B₀)
  let a : M := (θ D)⁻¹
  let L : Matrix ι ι M := a • J
  have hRel : θ D • H = θ.mapMatrix (U : Matrix ι ι A) * J := by
    rw [← hClear, hFac, map_mul]
  have hL : H = θ.mapMatrix (U : Matrix ι ι A) * L := by
    change H = θ.mapMatrix (U : Matrix ι ι A) * (a • J)
    rw [Matrix.mul_smul, ← hRel, smul_smul]
    change H = ((θ D)⁻¹ * θ D) • H
    rw [inv_mul_cancel₀ hθD, one_smul]
  have hLDet : IsUnit L.det := isUnit_iff_ne_zero.mpr fun h => by
    apply hH
    rw [hL, Matrix.det_mul, h, mul_zero]
  let ψ : A →+* F := ev.comp θ
  let N := (ψ.comp I).mapMatrix B₀
  obtain ⟨hN, hN₁, hN₂⟩ := matrix_norms_le_one_of_norm_det_eq_one ψ hev B₀ hB
  let e : Matrix ι ι M →+* Matrix ι ι F := ev.mapMatrix
  have hScale : e L = ev a • N := Matrix.ext fun i j => ev.map_mul a (J i j)
  have hNormA : ‖ev a‖ = 1 := by
    change ‖ev ((θ D)⁻¹)‖ = 1
    rw [map_inv₀, norm_inv, hev D, hD, inv_one]
  have hA₀ : ev a ≠ 0 := by intro h; rw [h, norm_zero] at hNormA; exact zero_ne_one hNormA
  have hInvMap : e L⁻¹ = (e L)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← e.map_mul, Matrix.nonsing_inv_mul _ hLDet, e.map_one]
  have hInv : (e L)⁻¹ = (ev a)⁻¹ • N⁻¹ := by
    rw [hScale]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hA₀, one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det N).mp hN)]
  refine ⟨U, L, hL, (Matrix.isUnit_iff_isUnit_det L).mpr hLDet, fun i j => ?_, fun i j => ?_⟩
  · change ‖(e L) i j‖ ≤ 1
    rw [hScale]
    change ‖ev a * N i j‖ ≤ 1
    rw [_root_.norm_mul, hNormA, one_mul]
    exact hN₁ i j
  · change ‖(e L⁻¹) i j‖ ≤ 1
    rw [hInvMap, hInv]
    change ‖(ev a)⁻¹ * N⁻¹ i j‖ ≤ 1
    rw [_root_.norm_mul, norm_inv, hNormA, inv_one, one_mul]
    exact hN₂ i j

end EValuesFactorization.TateDisk
