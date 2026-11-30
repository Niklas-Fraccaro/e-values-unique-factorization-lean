import EValuesFactorization.GaussNorm
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! Units on the closed disk and in the Laurent localization in Proposition 7. -/

noncomputable section

namespace EValuesFactorization

open Polynomial NNReal IsUltrametricDist

variable {K : Type*} [NormedField K]

private def truncatePolynomial (p : K[X]) (i : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (i + 1), monomial j (p.coeff j)

@[simp] private theorem coeff_truncatePolynomial (p : K[X]) (i j : ℕ) :
    (truncatePolynomial p i).coeff j = if j ≤ i then p.coeff j else 0 := by
  simp [truncatePolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range, Nat.lt_succ_iff]

private theorem gaussNNNorm_truncatePolynomial_le (r : ℝ≥0) (p : K[X]) (i : ℕ) :
    gaussNNNorm r (truncatePolynomial p i) ≤ gaussNNNorm r p := by
  apply Finset.sup_le
  intro j _
  rw [coeff_truncatePolynomial]
  split
  · exact gaussNNNorm_coeff_le r p j
  · simp

private theorem coeff_mul_truncated_boundary (p q : K[X]) (i j : ℕ) :
    (truncatePolynomial p i * truncatePolynomial q j).coeff (i + j) = p.coeff i * q.coeff j := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (i, j)]
  · simp
  · intro t ht hne
    have hsum := Finset.mem_antidiagonal.mp ht
    by_cases hFirst : i < t.1
    · simp [Nat.not_le_of_gt hFirst]
    · have hSecond : j < t.2 := by
        by_contra hh
        exact hne (Prod.ext (by omega) (by omega))
      simp [Nat.not_le_of_gt hSecond]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem greatest_maximal_gauss_coefficient {r : ℝ≥0} (hr : 0 < r) {p : K[X]}
    (hp : p ≠ 0) : ∃ i, ‖p.coeff i‖₊ * r ^ i = gaussNNNorm r p ∧
      ∀ j, i < j → ‖p.coeff j‖₊ * r ^ j < gaussNNNorm r p := by
  classical
  let S := p.support.filter fun i => ‖p.coeff i‖₊ * r ^ i = gaussNNNorm r p
  obtain ⟨i, hi, hMax⟩ := p.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
    (fun i => ‖p.coeff i‖₊ * r ^ i)
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hMax.symm⟩⟩
  let j := S.max' hne
  have hMem : j ∈ S := Finset.max'_mem S hne
  refine ⟨j, (Finset.mem_filter.mp hMem).2, ?_⟩
  intro s hs
  by_contra! hs'
  have hSame := le_antisymm (gaussNNNorm_coeff_le r p s) hs'
  have hSupport : s ∈ p.support := by
    apply Polynomial.mem_support_iff.mpr
    intro hz
    simp [hz] at hSame
    exact hp (eq_zero_of_gaussNNNorm_eq_zero hr hSame.symm)
  exact (not_le_of_gt hs) (Finset.le_max' S s (Finset.mem_filter.mpr ⟨hSupport, hSame⟩))

private theorem gaussNNNorm_sub_truncatePolynomial_lt {r : ℝ≥0} {p : K[X]} {i : ℕ}
    (hp : 0 < gaussNNNorm r p)
    (hMax : ∀ j, i < j → ‖p.coeff j‖₊ * r ^ j < gaussNNNorm r p) :
    gaussNNNorm r (p - truncatePolynomial p i) < gaussNNNorm r p := by
  apply (Finset.sup_lt_iff hp).mpr
  intro j _
  rw [Polynomial.coeff_sub, coeff_truncatePolynomial]
  by_cases h : j ≤ i
  · simpa [h] using hp
  · simpa [h] using hMax j (Nat.lt_of_not_ge h)

/-- Polynomial approximants to a disk unit and its inverse have a unique
constant coefficient attaining their weighted Gauss norms. -/
private theorem gaussNNNorm_constant_tail_of_product_close [IsUltrametricDist K]
    {r : ℝ≥0} (hr : 0 < r) {p q : K[X]}
    (hProd : gaussNNNorm r p * gaussNNNorm r q = 1)
    (hClose : gaussNNNorm r (p * q - 1) < 1) :
    gaussNNNorm r (C (p.coeff 0)) = gaussNNNorm r p ∧
    gaussNNNorm r (p - C (p.coeff 0)) < gaussNNNorm r p := by
  have hp₀ : 0 < gaussNNNorm r p := by
    apply pos_iff_ne_zero.mpr
    intro hz
    simp [hz] at hProd
  have hq₀ : 0 < gaussNNNorm r q := by
    apply pos_iff_ne_zero.mpr
    intro hz
    simp [hz] at hProd
  have hp : p ≠ 0 := by rintro rfl; simp at hp₀
  have hq : q ≠ 0 := by rintro rfl; simp at hq₀
  obtain ⟨i, hi, hiMax⟩ := greatest_maximal_gauss_coefficient hr hp
  obtain ⟨j, hj, hjMax⟩ := greatest_maximal_gauss_coefficient hr hq
  let P := truncatePolynomial p i
  let Q := truncatePolynomial q j
  have hpTail : gaussNNNorm r (p - P) < gaussNNNorm r p :=
    gaussNNNorm_sub_truncatePolynomial_lt hp₀ hiMax
  have hqTail : gaussNNNorm r (q - Q) < gaussNNNorm r q :=
    gaussNNNorm_sub_truncatePolynomial_lt hq₀ hjMax
  have hProductTail : gaussNNNorm r (p * q - P * Q) < 1 := by
    rw [show p * q - P * Q = (p - P) * q + P * (q - Q) by ring, ← hProd]
    apply (gaussNNNorm_add_le_max r _ _).trans_lt
    apply max_lt
    · exact (gaussNNNorm_mul_le r _ _).trans_lt (mul_lt_mul_of_pos_right hpTail hq₀)
    · exact (gaussNNNorm_mul_le r _ _).trans_lt <|
        (mul_le_mul' (gaussNNNorm_truncatePolynomial_le r p i) le_rfl).trans_lt
          (mul_lt_mul_of_pos_left hqTail hp₀)
  have hPrefix : gaussNNNorm r (P * Q - 1) < 1 := by
    rw [show P * Q - 1 = (p * q - 1) + -(p * q - P * Q) by ring]
    simpa only [gaussNNNorm_neg] using
      (gaussNNNorm_add_le_max r (p * q - 1) (-(p * q - P * Q))).trans_lt
        (max_lt hClose (by simpa only [gaussNNNorm_neg] using hProductTail))
  have hsum : i + j = 0 := by
    by_contra hzero
    have hCoeff : ‖(P * Q - 1).coeff (i + j)‖₊ * r ^ (i + j) = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg hzero, sub_zero,
        coeff_mul_truncated_boundary, nnnorm_mul, pow_add, mul_mul_mul_comm, hi, hj, hProd]
    rw [← hCoeff] at hPrefix
    exact (not_lt_of_ge (gaussNNNorm_coeff_le r _ _)) hPrefix
  have hi₀ : i = 0 := by omega
  subst i
  constructor
  · simpa using hi
  · simpa [P, truncatePolynomial, monomial_zero_left] using hpTail

namespace TateDisk

open UniformSpace.Completion

variable [IsUltrametricDist K] (r : ℝ≥0) [Fact (0 < r)]

private theorem norm_eq_of_close {a b : TateDisk K r} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  by_contra hne
  have hDiff : ‖a‖ ≠ ‖-b‖ := by simpa only [norm_neg] using Ne.symm hne
  have hh := norm_add_eq_max_of_norm_ne_norm hDiff
  rw [← sub_eq_add_neg, norm_neg] at hh
  rw [hh] at h
  exact (not_lt_of_ge (le_max_left _ _)) h

/-- A unit of the fixed-radius Tate algebra is a nonzero constant times
`1 + h`, with `h` strictly smaller than one in the Gauss norm. -/
theorem exists_unit_factorization (u : (TateDisk K r)ˣ) :
    ∃ (c : Kˣ) (h : TateDisk K r), ‖h‖ < 1 ∧
      (u : TateDisk K r) = algebraMap K (TateDisk K r) (c : K) * (1 + h) := by
  let a : TateDisk K r := u
  let b : TateDisk K r := ↑(u⁻¹ : (TateDisk K r)ˣ)
  have hab : a * b = 1 := Units.mul_inv u
  have hNormProd : ‖a‖ * ‖b‖ = 1 := by rw [← TateDisk.norm_mul, hab, norm_one]
  have ha : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (by intro h; simp [← h] at hNormProd)
  have hb : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (by intro h; simp [← h] at hNormProd)
  have hDense : DenseRange ((↑) : GaussPolynomial K r → TateDisk K r) := denseRange_coe
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp hDense a ‖a‖ ha
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp hDense b ‖b‖ hb
  let P : TateDisk K r := p
  let Q : TateDisk K r := q
  have hp' : ‖a - P‖ < ‖a‖ := by simpa only [dist_eq_norm] using hp
  have hq' : ‖b - Q‖ < ‖b‖ := by simpa only [dist_eq_norm] using hq
  have hP : ‖P‖ = ‖a‖ := norm_eq_of_close r hp'
  have hQ : ‖Q‖ = ‖b‖ := norm_eq_of_close r hq'
  have hPQ : ‖P * Q - 1‖ < 1 := by
    rw [show P * Q - 1 = (P - a) * Q + a * (Q - b) by rw [← hab]; ring, ← hNormProd]
    apply (norm_add_le_max _ _).trans_lt
    apply max_lt
    · rw [TateDisk.norm_mul, norm_sub_rev, hQ]
      exact mul_lt_mul_of_pos_right hp' hb
    · rw [TateDisk.norm_mul, norm_sub_rev]
      exact mul_lt_mul_of_pos_left hq' ha
  let p₀ : K[X] := p
  let q₀ : K[X] := q
  have hpNorm : (gaussNNNorm r p₀ : ℝ) = ‖a‖ := (norm_coe p).symm.trans hP
  have hqNorm : (gaussNNNorm r q₀ : ℝ) = ‖b‖ := (norm_coe q).symm.trans hQ
  have hProdPoly : gaussNNNorm r p₀ * gaussNNNorm r q₀ = 1 := by
    exact_mod_cast (show (gaussNNNorm r p₀ : ℝ) * (gaussNNNorm r q₀ : ℝ) = 1 by
      rw [hpNorm, hqNorm, hNormProd])
  have hClosePoly : gaussNNNorm r (p₀ * q₀ - 1) < 1 := by
    have h : (gaussNNNorm r (p₀ * q₀ - 1) : ℝ) < 1 := by
      simpa only [P, Q, ← coe_mul, ← UniformSpace.Completion.coe_one (GaussPolynomial K r),
        ← coe_sub, norm_coe] using hPQ
    exact_mod_cast h
  let c := p₀.coeff 0
  obtain ⟨hcNorm, hTail⟩ := gaussNNNorm_constant_tail_of_product_close Fact.out hProdPoly hClosePoly
  have hc : ‖c‖ = ‖a‖ := calc
    ‖c‖ = (gaussNNNorm r (C c) : ℝ) := by simp
    _ = (gaussNNNorm r p₀ : ℝ) := congrArg NNReal.toReal hcNorm
    _ = ‖a‖ := hpNorm
  have hc₀ : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; exact (ne_of_lt ha) hc
  have hSmallTail : ‖P - algebraMap K (TateDisk K r) c‖ < ‖a‖ := by
    let pc : GaussPolynomial K r := Polynomial.C c
    have hAlg : algebraMap K (TateDisk K r) c = (pc : TateDisk K r) := rfl
    rw [hAlg]
    change ‖(p : TateDisk K r) - (pc : TateDisk K r)‖ < ‖a‖
    rw [← coe_sub, norm_coe, ← hpNorm]
    change (gaussNNNorm r (p₀ - C c) : ℝ) < gaussNNNorm r p₀
    exact_mod_cast hTail
  have hNear : ‖a - algebraMap K (TateDisk K r) c‖ < ‖a‖ := by
    rw [show a - algebraMap K (TateDisk K r) c =
      (a - P) + (P - algebraMap K (TateDisk K r) c) by abel]
    exact (norm_add_le_max _ _).trans_lt (max_lt hp' hSmallTail)
  let h := algebraMap K (TateDisk K r) c⁻¹ * (a - algebraMap K (TateDisk K r) c)
  have hSmall : ‖h‖ < 1 := by
    change ‖algebraMap K (TateDisk K r) c⁻¹ * (a - algebraMap K (TateDisk K r) c)‖ < 1
    rw [TateDisk.norm_mul, norm_algebraMap', norm_inv, hc, ← inv_mul_cancel₀ ha.ne']
    exact mul_lt_mul_of_pos_left hNear (inv_pos.mpr ha)
  refine ⟨Units.mk0 c hc₀, h, hSmall, ?_⟩
  have hcInv : algebraMap K (TateDisk K r) c * algebraMap K (TateDisk K r) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc₀, map_one]
  change a = algebraMap K (TateDisk K r) c * (1 + h)
  simp only [h, mul_add, mul_one]
  rw [← mul_assoc, hcInv, one_mul]
  abel

instance : IsDomain (TateDisk K r) := by
  letI : Nontrivial (TateDisk K r) := NormOneClass.nontrivial
  letI : NoZeroDivisors (TateDisk K r) := ⟨fun {x y} h => by
    have hp : ‖x‖ * ‖y‖ = 0 := by rw [← TateDisk.norm_mul, h, norm_zero]
    exact (mul_eq_zero.mp hp).imp norm_eq_zero.mp norm_eq_zero.mp⟩
  exact NoZeroDivisors.to_isDomain _

/-- The disk coordinate, before it is inverted in the Laurent algebra. -/
def coordinate : TateDisk K r :=
  let X₀ : GaussPolynomial K r := Polynomial.X
  (X₀ : TateDisk K r)

@[simp] theorem norm_coordinate : ‖coordinate (K := K) r‖ = (r : ℝ) := by
  rw [coordinate, norm_coe]
  change (gaussNNNorm r (Polynomial.X : K[X]) : ℝ) = r
  simp [gaussNNNorm, Polynomial.support_X one_ne_zero]

private def polynomialConstantCoeff : GaussPolynomial K r →+* K := Polynomial.constantCoeff

private theorem polynomialConstantCoeff_continuous :
    Continuous (polynomialConstantCoeff (K := K) r) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro p q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul]
  change ‖((p - q : GaussPolynomial K r) : K[X]).coeff 0‖ ≤
    (gaussNNNorm r ((p - q : GaussPolynomial K r) : K[X]) : ℝ)
  have h := gaussNNNorm_coeff_le r ((p - q : GaussPolynomial K r) : K[X]) 0
  simpa using NNReal.coe_le_coe.mpr h

/-- Evaluation at the disk center extends from polynomials by continuity. -/
def evalAtZero [CompleteSpace K] : TateDisk K r →+* K :=
  extensionHom (polynomialConstantCoeff r) (polynomialConstantCoeff_continuous r)

@[simp] theorem evalAtZero_coe [CompleteSpace K] (p : GaussPolynomial K r) :
    evalAtZero r (p : TateDisk K r) = (p : K[X]).coeff 0 :=
  extensionHom_coe _ _ p

@[simp] theorem evalAtZero_coordinate [CompleteSpace K] :
    evalAtZero r (coordinate r) = (0 : K) := by
  simp [coordinate]

private def polynomialDivX : GaussPolynomial K r →+ GaussPolynomial K r := Polynomial.divX_hom

omit [IsUltrametricDist K] in
private theorem gaussNNNorm_divX_le (p : K[X]) :
    gaussNNNorm r p.divX ≤ r⁻¹ * gaussNNNorm r p := by
  apply Finset.sup_le
  intro j _
  rw [Polynomial.coeff_divX, mul_comm r⁻¹, ← div_eq_mul_inv, le_div_iff₀ Fact.out,
    mul_assoc, ← pow_succ]
  exact gaussNNNorm_coeff_le r p (j + 1)

private theorem polynomialDivX_lipschitz : LipschitzWith r⁻¹ (polynomialDivX (K := K) r) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm r ((p - q : GaussPolynomial K r) : K[X]).divX : ℝ) ≤
    (r⁻¹ : ℝ≥0) * (gaussNNNorm r ((p - q : GaussPolynomial K r) : K[X]) : ℝ)
  exact_mod_cast gaussNNNorm_divX_le r ((p - q : GaussPolynomial K r) : K[X])

private def divX : TateDisk K r → TateDisk K r :=
  UniformSpace.Completion.map (polynomialDivX (K := K) r)

private theorem coordinate_mul_divX_add [CompleteSpace K] (a : TateDisk K r) :
    coordinate r * divX r a + algebraMap K (TateDisk K r) (evalAtZero r a) = a := by
  have hd : Continuous (divX (K := K) r) := (polynomialDivX_lipschitz r).completion_map.continuous
  have he : Continuous (evalAtZero (K := K) r) := UniformSpace.Completion.continuous_extension
  have hf : Continuous (fun a : TateDisk K r =>
      coordinate r * divX r a + algebraMap K (TateDisk K r) (evalAtZero r a)) :=
    (continuous_const.mul hd).add ((continuous_algebraMap K (TateDisk K r)).comp he)
  induction a using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq hf continuous_id
  | ih p =>
      rw [divX, map_coe (polynomialDivX_lipschitz r).uniformContinuous, evalAtZero_coe, coordinate,
        UniformSpace.Completion.algebraMap_def, ← coe_mul, ← coe_add]
      exact congrArg ((↑) : GaussPolynomial K r → TateDisk K r) (Polynomial.X_mul_divX_add (p : K[X]))

/-- Vanishing at the disk center means divisibility by the coordinate. -/
theorem coordinate_dvd_iff_evalAtZero [CompleteSpace K] (a : TateDisk K r) :
    coordinate r ∣ a ↔ evalAtZero r a = (0 : K) := by
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · intro ha
    refine ⟨divX r a, ?_⟩
    simpa [ha] using (coordinate_mul_divX_add r a).symm

theorem coordinate_prime [CompleteSpace K] : Prime (coordinate (K := K) r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := norm_coordinate (K := K) r
    rw [h, norm_zero] at he
    have hr : (0 : ℝ) < r := by exact_mod_cast (Fact.out : 0 < r)
    exact (ne_of_lt hr) he
  · intro hu
    have hu₀ := hu.map (evalAtZero (K := K) r)
    rw [evalAtZero_coordinate] at hu₀
    exact not_isUnit_zero hu₀
  · intro a b h
    simp only [coordinate_dvd_iff_evalAtZero] at h ⊢
    simpa only [map_mul, mul_eq_zero] using h

section Laurent

variable (L : Type*) [CommRing L] [Algebra (TateDisk K r) L]
  [IsLocalization.Away (coordinate (K := K) r) L]

/-- The coordinate becomes a unit after Laurent localization. -/
def laurentCoordinate : Lˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := L) (coordinate (K := K) r)).unit

@[simp] theorem laurentCoordinate_val :
    ((laurentCoordinate (K := K) r L : Lˣ) : L) =
      algebraMap (TateDisk K r) L (coordinate (K := K) r) :=
  IsUnit.unit_spec _

/-- Every Laurent disk unit is a monomial in the localized coordinate times
a nonzero constant and a principal unit on the same disk. -/
theorem exists_laurentUnit_factorization [CompleteSpace K] (u : Lˣ) :
    ∃ (c : Kˣ) (n : ℤ) (h : TateDisk K r), ‖h‖ < 1 ∧
      (u : L) = algebraMap (TateDisk K r) L (algebraMap K (TateDisk K r) (c : K) * (1 + h)) *
        ((laurentCoordinate (K := K) r L ^ n : Lˣ) : L) := by
  let x := coordinate (K := K) r
  let T := laurentCoordinate (K := K) r L
  let f := algebraMap (TateDisk K r) L
  obtain ⟨j, a, hj⟩ := IsLocalization.Away.surj x (u : L)
  have hDen : IsUnit (f x ^ j) := IsLocalization.Away.algebraMap_pow_isUnit x j
  have hNum : IsUnit (f a) := hj ▸ u.isUnit.mul hDen
  obtain ⟨d, hd⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := L) x).mp hNum
  obtain ⟨k, _, hAssoc⟩ := (dvd_prime_pow (coordinate_prime (K := K) r) d).mp hd
  obtain ⟨v, hA⟩ := hAssoc.symm
  obtain ⟨c, h, hh, hv⟩ := exists_unit_factorization r v
  let C := f (algebraMap K (TateDisk K r) (c : K) * (1 + h))
  have hT : (T : L) = f x := laurentCoordinate_val (K := K) r L
  have hA' : f a = C * ((T ^ k : Lˣ) : L) := by
    rw [← hA, map_mul, hv, map_pow, Units.val_pow_eq_pow_val, hT, mul_comm]
  refine ⟨c, (k : ℤ) - (j : ℤ), h, hh, ?_⟩
  change (u : L) = C * ((T ^ ((k : ℤ) - (j : ℤ)) : Lˣ) : L)
  apply hDen.mul_left_inj.mp
  rw [hj, hA', ← hT, ← Units.val_pow_eq_pow_val, mul_assoc, ← Units.val_mul,
    ← zpow_natCast T j, ← zpow_add, sub_add_cancel, zpow_natCast]

/-- The logarithm variable is polynomial, so it creates no new units in
the Laurent algebra used for the lifted point. -/
theorem exists_laurentLogUnit_factorization [CompleteSpace K] (u : L[X]ˣ) :
    ∃ (c : Kˣ) (n : ℤ) (h : TateDisk K r), ‖h‖ < 1 ∧
      (u : L[X]) = Polynomial.C (algebraMap (TateDisk K r) L
        (algebraMap K (TateDisk K r) (c : K) * (1 + h)) *
        ((laurentCoordinate (K := K) r L ^ n : Lˣ) : L)) := by
  letI : IsDomain L := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors (TateDisk K r) (S := L)
      (M := Submonoid.powers (coordinate (K := K) r))
    intro x hx
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (coordinate_prime (K := K) r).ne_zero)
  obtain ⟨a, ha, hu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, n, h, hh, hfac⟩ := exists_laurentUnit_factorization (K := K) r L ha.unit
  refine ⟨c, n, h, hh, ?_⟩
  rw [ha.unit_spec] at hfac
  rw [← hu, ← hfac]

end Laurent

section PowerCover

variable (m : ℕ) [Fact (0 < r ^ m)]

private theorem expand_coe (hm : 0 < m) (p : GaussPolynomial K (r ^ m)) :
    TateDisk.expand K r m hm (p : TateDisk K (r ^ m)) =
      (TateDisk.polynomialExpand K r m p : TateDisk K r) := by
  unfold TateDisk.expand UniformSpace.Completion.mapRingHom
  rw [UniformSpace.Completion.extensionHom_coe]
  rfl

theorem expand_coordinate (hm : 0 < m) :
    TateDisk.expand K r m hm (coordinate (K := K) (r ^ m)) = coordinate (K := K) r ^ m := by
  let X₀ : GaussPolynomial K (r ^ m) := Polynomial.X
  let X₁ : GaussPolynomial K r := Polynomial.X
  change TateDisk.expand K r m hm (X₀ : TateDisk K (r ^ m)) = (X₁ : TateDisk K r) ^ m
  have hPow : (X₁ : TateDisk K r) ^ m = ((X₁ ^ m : GaussPolynomial K r) : TateDisk K r) :=
    (map_pow (UniformSpace.Completion.coeRingHom : GaussPolynomial K r →+* TateDisk K r) X₁ m).symm
  rw [expand_coe, hPow]
  exact congrArg ((↑) : GaussPolynomial K r → TateDisk K r) (Polynomial.expand_X (R := K) m)

theorem expand_scalar (hm : 0 < m) (c : K) :
    TateDisk.expand K r m hm (algebraMap K (TateDisk K (r ^ m)) c) = algebraMap K (TateDisk K r) c := by
  let p : GaussPolynomial K (r ^ m) := Polynomial.C c
  let q : GaussPolynomial K r := Polynomial.C c
  change TateDisk.expand K r m hm (p : TateDisk K (r ^ m)) = (q : TateDisk K r)
  rw [expand_coe]
  exact congrArg ((↑) : GaussPolynomial K r → TateDisk K r) (Polynomial.expand_C (R := K) m c)

variable (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
  [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
  [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
  [IsLocalization.Away (coordinate (K := K) r) L₁]

/-- Pullback of Laurent analytic functions by the degree `m` power map at
the compatible radii `r ^ m` and `r`. -/
def laurentExpand (hm : 0 < m) : L₀ →+* L₁ :=
  let f := (algebraMap (TateDisk K r) L₁).comp (TateDisk.expand K r m hm)
  have hUnit : IsUnit (f (coordinate (K := K) (r ^ m))) := by
    change IsUnit (algebraMap (TateDisk K r) L₁
      (TateDisk.expand K r m hm (coordinate (K := K) (r ^ m))))
    rw [expand_coordinate, map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit (coordinate (K := K) r) m
  IsLocalization.Away.lift (coordinate (K := K) (r ^ m)) hUnit

@[simp] theorem laurentExpand_algebraMap (hm : 0 < m) (a : TateDisk K (r ^ m)) :
    laurentExpand (K := K) r m L₀ L₁ hm (algebraMap (TateDisk K (r ^ m)) L₀ a) =
      algebraMap (TateDisk K r) L₁ (TateDisk.expand K r m hm a) := by
  unfold laurentExpand
  rw [IsLocalization.Away.lift_eq]
  rfl

/-- After tame Kummer pullback, a Laurent disk unit has an `m`th root in the
Laurent algebra at the ramified radius. -/
theorem exists_laurentUnit_root_under_powerCover [CompleteSpace K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hm : 0 < m) (htame : ¬ p ∣ m) (u : L₀ˣ) :
    ∃ v : L₁, IsUnit v ∧ v ^ m = laurentExpand (K := K) r m L₀ L₁ hm (u : L₀) := by
  obtain ⟨c, k, h, hh, hu⟩ := exists_laurentUnit_factorization (K := K) (r ^ m) L₀ u
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) hm
  have hbU : IsUnit b := (isUnit_pow_iff hm.ne').mp (by rw [hb]; exact c.isUnit)
  obtain ⟨v, hv, hvEq, _⟩ := exists_tame_principalUnit_root_on_disk htame hh
  let C := algebraMap K (TateDisk K r)
  let i := algebraMap (TateDisk K r) L₁
  let e := TateDisk.expand K r m hm
  let f := laurentExpand (K := K) r m L₀ L₁ hm
  let T₀ := laurentCoordinate (K := K) (r ^ m) L₀
  let T₁ := laurentCoordinate (K := K) r L₁
  have hT : Units.map f.toMonoidHom T₀ = T₁ ^ m := by
    apply Units.ext
    change f ((T₀ : L₀ˣ) : L₀) = ((T₁ ^ m : L₁ˣ) : L₁)
    simp only [T₀, T₁, f, laurentCoordinate_val, laurentExpand_algebraMap, expand_coordinate,
      map_pow, Units.val_pow_eq_pow_val]
  have hMono : (((T₁ ^ k : L₁ˣ) : L₁)) ^ m = f ((T₀ ^ k : L₀ˣ) : L₀) := by
    rw [← Units.val_pow_eq_pow_val]
    change (((T₁ ^ k) ^ m : L₁ˣ) : L₁) = ((Units.map f.toMonoidHom (T₀ ^ k) : L₁ˣ) : L₁)
    rw [map_zpow, hT, ← zpow_natCast (T₁ ^ k) m, zpow_comm, zpow_natCast]
  have hConst : (i (C b)) ^ m = i (C (c : K)) := by rw [← map_pow, ← map_pow, hb]
  have hSmall : (i (e v)) ^ m = i (e (1 + h)) := by rw [← map_pow, ← map_pow, hvEq]
  refine ⟨i (C b) * i (e v) * ((T₁ ^ k : L₁ˣ) : L₁),
    (((hbU.map C).map i).mul ((hv.map e).map i)).mul (T₁ ^ k).isUnit, ?_⟩
  rw [mul_pow, mul_pow, hConst, hSmall, hMono, hu, map_mul]
  change i (C (c : K)) * i (e (1 + h)) * _ =
    laurentExpand (K := K) r m L₀ L₁ hm
      (algebraMap (TateDisk K (r ^ m)) L₀ (algebraMap K (TateDisk K (r ^ m)) (c : K) * (1 + h))) * _
  rw [laurentExpand_algebraMap, map_mul, expand_scalar, map_mul]

/-- Tame Kummer pullback gives roots also with the polynomial logarithm
variable present. The map leaves that variable fixed. -/
theorem exists_laurentLogUnit_root_under_powerCover [CompleteSpace K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hm : 0 < m) (htame : ¬ p ∣ m) (u : L₀[X]ˣ) :
    ∃ v : L₁[X], IsUnit v ∧ v ^ m = Polynomial.map (laurentExpand (K := K) r m L₀ L₁ hm) (u : L₀[X]) := by
  let u₀ := Units.map (Polynomial.constantCoeff (R := L₀)).toMonoidHom u
  have hu : (u : L₀[X]) = Polynomial.C (u₀ : L₀) := by
    obtain ⟨c, n, h, _, hfac⟩ := exists_laurentLogUnit_factorization (K := K) (r ^ m) L₀ u
    change (u : L₀[X]) = Polynomial.C (Polynomial.constantCoeff (u : L₀[X]))
    simp [hfac, Polynomial.constantCoeff]
  obtain ⟨v, hv, he⟩ := exists_laurentUnit_root_under_powerCover (K := K) r m L₀ L₁ hm htame u₀
  refine ⟨Polynomial.C v, hv.map Polynomial.C, ?_⟩
  rw [← map_pow, he, hu, Polynomial.map_C]

end PowerCover

end TateDisk

end EValuesFactorization
