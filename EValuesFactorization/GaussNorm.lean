import EValuesFactorization.TameUnitRoots
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! The weighted Gauss norm and Kummer substitution on a fixed closed disk. -/

noncomputable section

namespace EValuesFactorization

open Polynomial IsUltrametricDist NNReal

variable {K : Type*} [NormedField K]

/-- The Gauss norm of a polynomial for a nonnegative radius `r`. -/
def gaussNNNorm (r : ℝ≥0) (p : K[X]) : ℝ≥0 :=
  p.support.sup fun i => ‖p.coeff i‖₊ * r ^ i

theorem gaussNNNorm_coeff_le (r : ℝ≥0) (p : K[X]) (i : ℕ) :
    ‖p.coeff i‖₊ * r ^ i ≤ gaussNNNorm r p := by
  by_cases hi : i ∈ p.support
  · exact Finset.le_sup (f := fun j => ‖p.coeff j‖₊ * r ^ j) hi
  · simp [Polynomial.not_mem_support_iff.mp hi]

private theorem gaussNNNorm_le_of_coeff (r : ℝ≥0) (p : K[X]) (M : ℝ≥0)
    (h : ∀ i, ‖p.coeff i‖₊ * r ^ i ≤ M) : gaussNNNorm r p ≤ M :=
  Finset.sup_le fun i _ => h i

@[simp]
theorem gaussNNNorm_zero (r : ℝ≥0) : gaussNNNorm r (0 : K[X]) = 0 := by
  simp [gaussNNNorm]

@[simp]
theorem gaussNNNorm_C (r : ℝ≥0) (c : K) : gaussNNNorm r (C c) = ‖c‖₊ := by
  apply le_antisymm
  · apply gaussNNNorm_le_of_coeff
    intro i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Polynomial.coeff_C, hi]
  · simpa using gaussNNNorm_coeff_le r (C c) 0

@[simp]
theorem gaussNNNorm_neg (r : ℝ≥0) (p : K[X]) : gaussNNNorm r (-p) = gaussNNNorm r p := by
  apply le_antisymm
  · apply gaussNNNorm_le_of_coeff
    simpa only [Polynomial.coeff_neg, nnnorm_neg] using gaussNNNorm_coeff_le r p
  · apply gaussNNNorm_le_of_coeff
    simpa only [Polynomial.coeff_neg, nnnorm_neg] using gaussNNNorm_coeff_le r (-p)

theorem gaussNNNorm_add_le_max [IsUltrametricDist K] (r : ℝ≥0) (p q : K[X]) :
    gaussNNNorm r (p + q) ≤ max (gaussNNNorm r p) (gaussNNNorm r q) := by
  apply gaussNNNorm_le_of_coeff
  intro i
  rw [Polynomial.coeff_add]
  apply (mul_le_mul' (nnnorm_add_le_max _ _) le_rfl).trans
  rw [max_mul_of_nonneg _ _ (zero_le _)]
  exact max_le_max (gaussNNNorm_coeff_le r p i) (gaussNNNorm_coeff_le r q i)

private theorem nnnorm_weighted_sum_le [IsUltrametricDist K] {ι : Type*} (s : Finset ι) (f : ι → K)
    (w M : ℝ≥0) (h : ∀ i ∈ s, ‖f i‖₊ * w ≤ M) : ‖∑ i ∈ s, f i‖₊ * w ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (mul_le_mul' (nnnorm_add_le_max _ _) le_rfl).trans
      rw [max_mul_of_nonneg _ _ (zero_le _)]
      exact max_le (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The nonarchimedean convolution bound for multiplication on the disk. -/
theorem gaussNNNorm_mul_le [IsUltrametricDist K] (r : ℝ≥0) (p q : K[X]) :
    gaussNNNorm r (p * q) ≤ gaussNNNorm r p * gaussNNNorm r q := by
  apply gaussNNNorm_le_of_coeff
  intro i
  rw [Polynomial.coeff_mul]
  apply nnnorm_weighted_sum_le
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add, nnnorm_mul, mul_mul_mul_comm]
  exact mul_le_mul' (gaussNNNorm_coeff_le r p ij.1) (gaussNNNorm_coeff_le r q ij.2)

theorem gaussNNNorm_smul_le (r : ℝ≥0) (c : K) (p : K[X]) :
    gaussNNNorm r (c • p) ≤ ‖c‖₊ * gaussNNNorm r p := by
  apply gaussNNNorm_le_of_coeff
  intro i
  rw [Polynomial.coeff_smul, smul_eq_mul, nnnorm_mul, mul_assoc]
  exact mul_le_mul' le_rfl (gaussNNNorm_coeff_le r p i)

theorem eq_zero_of_gaussNNNorm_eq_zero {r : ℝ≥0} (hr : 0 < r) {p : K[X]}
    (hp : gaussNNNorm r p = 0) : p = 0 := by
  apply Polynomial.ext
  intro i
  have h := gaussNNNorm_coeff_le r p i
  rw [hp, nonpos_iff_eq_zero, mul_eq_zero] at h
  rcases h with h | h
  · simpa using h
  · exact False.elim ((pow_pos hr i).ne' h)

private theorem least_maximal_gauss_coefficient {r : ℝ≥0} (hr : 0 < r) {p : K[X]}
    (hp : p ≠ 0) : ∃ i, ‖p.coeff i‖₊ * r ^ i = gaussNNNorm r p ∧
      ∀ j < i, ‖p.coeff j‖₊ * r ^ j < gaussNNNorm r p := by
  classical
  let S := p.support.filter fun i => ‖p.coeff i‖₊ * r ^ i = gaussNNNorm r p
  obtain ⟨i, hi, hMax⟩ := p.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
    (fun i => ‖p.coeff i‖₊ * r ^ i)
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hMax.symm⟩⟩
  let j := S.min' hne
  have hMem : j ∈ S := Finset.min'_mem S hne
  refine ⟨j, (Finset.mem_filter.mp hMem).2, ?_⟩
  intro s hs
  by_contra! hs'
  have hSame := le_antisymm (gaussNNNorm_coeff_le r p s) hs'
  have hSupport : s ∈ p.support := by
    apply Polynomial.mem_support_iff.mpr
    intro hz
    simp [hz] at hSame
    exact hp (eq_zero_of_gaussNNNorm_eq_zero hr hSame.symm)
  exact (not_le_of_gt hs) (Finset.min'_le S s (Finset.mem_filter.mpr ⟨hSupport, hSame⟩))

/-- The Gauss norm is multiplicative. At the sum of the first norm-attaining
indices there is a single leading summand, so it cannot cancel. -/
theorem gaussNNNorm_mul [IsUltrametricDist K] {r : ℝ≥0} (hr : 0 < r) (p q : K[X]) :
    gaussNNNorm r (p * q) = gaussNNNorm r p * gaussNNNorm r q := by
  classical
  apply le_antisymm (gaussNNNorm_mul_le r p q)
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hp₀ : 0 < gaussNNNorm r p := pos_iff_ne_zero.mpr ((hp ·) ∘ eq_zero_of_gaussNNNorm_eq_zero hr)
  have hq₀ : 0 < gaussNNNorm r q := pos_iff_ne_zero.mpr ((hq ·) ∘ eq_zero_of_gaussNNNorm_eq_zero hr)
  obtain ⟨i, hi, hBeforeP⟩ := least_maximal_gauss_coefficient hr hp
  obtain ⟨j, hj, hBeforeQ⟩ := least_maximal_gauss_coefficient hr hq
  let s := Finset.antidiagonal (i + j)
  let f (k : ℕ × ℕ) := p.coeff k.1 * q.coeff k.2
  let w := r ^ (i + j)
  let B := gaussNNNorm r p * gaussNNNorm r q
  have hB : 0 < B := mul_pos hp₀ hq₀
  have hm : (i, j) ∈ s := Finset.mem_antidiagonal.mpr rfl
  have hWeight (k : ℕ × ℕ) (hk : k ∈ s) : ‖f k‖₊ * w =
      (‖p.coeff k.1‖₊ * r ^ k.1) * (‖q.coeff k.2‖₊ * r ^ k.2) := by
    have h := Finset.mem_antidiagonal.mp hk
    dsimp only [f, w]
    rw [← h, pow_add, nnnorm_mul]
    ac_rfl
  have hChosen : ‖f (i, j)‖₊ * w = B := by
    rw [hWeight (i, j) hm]
    exact congrArg₂ (· * ·) hi hj
  have hOther (k : ℕ × ℕ) (hk : k ∈ s.erase (i, j)) : ‖f k‖₊ * w < B := by
    obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
    have h := Finset.mem_antidiagonal.mp hk'
    have hEarlier : k.1 < i ∨ k.2 < j := by
      by_cases hpi : k.1 < i
      · exact Or.inl hpi
      · right
        by_contra hqj
        exact hne (Prod.ext (by omega) (by omega))
    rw [hWeight k hk']
    rcases hEarlier with hpi | hqj
    · exact (mul_le_mul' le_rfl (gaussNNNorm_coeff_le r q k.2)).trans_lt
        (mul_lt_mul_of_pos_right (hBeforeP _ hpi) hq₀)
    · exact (mul_le_mul' (gaussNNNorm_coeff_le r p k.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (hBeforeQ _ hqj) hp₀)
  let S := s.erase (i, j)
  let M := S.sup (fun k => ‖f k‖₊ * w)
  have hM : M < B := (Finset.sup_lt_iff hB).mpr hOther
  have hRestWeight : ‖∑ k ∈ S, f k‖₊ * w ≤ M :=
    nnnorm_weighted_sum_le _ _ _ _ (fun _ hk => Finset.le_sup (f := fun k => ‖f k‖₊ * w) hk)
  have hRest : ‖∑ k ∈ S, f k‖₊ < ‖f (i, j)‖₊ := by
    apply lt_of_not_ge
    intro hReverse
    have hBad := mul_le_mul' hReverse (le_refl w)
    rw [hChosen] at hBad
    exact (not_le_of_gt hM) (hBad.trans hRestWeight)
  have hCoeff : ‖(p * q).coeff (i + j)‖₊ = ‖f (i, j)‖₊ := by
    rw [Polynomial.coeff_mul]
    change ‖∑ k ∈ s, f k‖₊ = _
    rw [← Finset.sum_erase_add s f hm]
    rw [nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hRest.ne, max_eq_right hRest.le]
  calc
    gaussNNNorm r p * gaussNNNorm r q = ‖f (i, j)‖₊ * w := hChosen.symm
    _ = ‖(p * q).coeff (i + j)‖₊ * r ^ (i + j) := by rw [hCoeff]
    _ ≤ gaussNNNorm r (p * q) := gaussNNNorm_coeff_le r _ _

/-- The weighted Gauss norm as a ring norm at positive radius. -/
def gaussRingNorm [IsUltrametricDist K] (r : ℝ≥0) (hr : 0 < r) : RingNorm K[X] where
  toFun p := gaussNNNorm r p
  map_zero' := by simp
  neg' p := by simp
  add_le' p q := by
    exact_mod_cast (gaussNNNorm_add_le_max r p q).trans (max_le (le_self_add) (le_add_self))
  mul_le' p q := by exact_mod_cast gaussNNNorm_mul_le r p q
  eq_zero_of_map_eq_zero' p hp := eq_zero_of_gaussNNNorm_eq_zero hr (NNReal.coe_eq_zero.mp hp)

/-- Substituting `X^m` preserves the Gauss norm when the downstairs radius
is the `m`th power of the upstairs radius. -/
theorem gaussNNNorm_expand (r : ℝ≥0) {m : ℕ} (hm : 0 < m) (p : K[X]) :
    gaussNNNorm r (expand K m p) = gaussNNNorm (r ^ m) p := by
  apply le_antisymm
  · apply gaussNNNorm_le_of_coeff
    intro i
    by_cases hi : m ∣ i
    · obtain ⟨j, rfl⟩ := hi
      rw [Polynomial.coeff_expand_mul' hm, pow_mul]
      exact gaussNNNorm_coeff_le (r ^ m) p j
    · simp [Polynomial.coeff_expand hm, hi]
  · apply gaussNNNorm_le_of_coeff
    intro i
    have h := gaussNNNorm_coeff_le r (expand K m p) (m * i)
    rwa [Polynomial.coeff_expand_mul' hm, pow_mul] at h

/-- Polynomials with the Gauss norm tagged by their disk radius. -/
def GaussPolynomial (K : Type*) [Semiring K] (_r : ℝ≥0) := K[X]

namespace GaussPolynomial

variable (K) (r : ℝ≥0)

instance : CommRing (GaussPolynomial K r) := inferInstanceAs (CommRing K[X])

instance : Algebra K (GaussPolynomial K r) := inferInstanceAs (Algebra K K[X])

variable [IsUltrametricDist K] [Fact (0 < r)]

instance : NormedCommRing (GaussPolynomial K r) where
  __ := inferInstanceAs (CommRing K[X])
  __ := (gaussRingNorm (K := K) r Fact.out).toNormedRing

instance : NormOneClass (GaussPolynomial K r) where
  norm_one := by
    change (gaussNNNorm r (1 : K[X]) : ℝ) = 1
    rw [← map_one (Polynomial.C : K →+* K[X]), gaussNNNorm_C, nnnorm_one, NNReal.coe_one]

instance : IsUltrametricDist (GaussPolynomial K r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun p q => by
    change (gaussNNNorm r (p + q : K[X]) : ℝ) ≤
      max (gaussNNNorm r (p : K[X]) : ℝ) (gaussNNNorm r (q : K[X]) : ℝ)
    exact_mod_cast gaussNNNorm_add_le_max r (p : K[X]) (q : K[X])

instance : NormedAlgebra K (GaussPolynomial K r) where
  __ := inferInstanceAs (Algebra K K[X])
  norm_smul_le c p := by
    change (gaussNNNorm r (c • (p : K[X])) : ℝ) ≤ ‖c‖ * (gaussNNNorm r (p : K[X]) : ℝ)
    exact_mod_cast gaussNNNorm_smul_le r c (p : K[X])

end GaussPolynomial

/-- The analytic algebra of the fixed closed disk, defined as the Gauss
completion of its polynomial ring. -/
abbrev TateDisk (K : Type*) [NormedField K] [IsUltrametricDist K] (r : ℝ≥0) [Fact (0 < r)] :=
  UniformSpace.Completion (GaussPolynomial K r)

namespace TateDisk

open UniformSpace.Completion

variable (K) [IsUltrametricDist K] (r : ℝ≥0) [Fact (0 < r)]

instance : NormOneClass (TateDisk K r) where
  norm_one := by
    rw [← coe_one (GaussPolynomial K r), norm_coe, norm_one]

instance : IsUltrametricDist (TateDisk K r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b => simpa only [← coe_add, norm_coe] using norm_add_le_max a b

/-- The Gauss norm remains multiplicative on the completed disk. -/
theorem norm_mul (x y : TateDisk K r) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← coe_mul, norm_coe, norm_coe, norm_coe]
    change (gaussNNNorm r (a * b : K[X]) : ℝ) =
      (gaussNNNorm r (a : K[X]) : ℝ) * (gaussNNNorm r (b : K[X]) : ℝ)
    exact_mod_cast gaussNNNorm_mul Fact.out (a : K[X]) (b : K[X])

variable (m : ℕ) [Fact (0 < r ^ m)]

/-- The polynomial map of a power cover, with the radii included in the types. -/
def polynomialExpand : GaussPolynomial K (r ^ m) →+* GaussPolynomial K r :=
  (Polynomial.expand K m).toRingHom

theorem polynomialExpand_isometry (hm : 0 < m) : Isometry (polynomialExpand K r m) := by
  apply Isometry.of_dist_eq
  intro p q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm r (Polynomial.expand K m ((p - q : GaussPolynomial K (r ^ m)) : K[X])) : ℝ) =
    (gaussNNNorm (r ^ m) ((p - q : GaussPolynomial K (r ^ m)) : K[X]) : ℝ)
  rw [gaussNNNorm_expand r hm]

/-- Substitution along the power cover extends to the complete disk algebras. -/
def expand (hm : 0 < m) : TateDisk K (r ^ m) →+* TateDisk K r :=
  mapRingHom (polynomialExpand K r m) (polynomialExpand_isometry K r m hm).continuous

theorem expand_isometry (hm : 0 < m) : Isometry (expand K r m hm) :=
  (polynomialExpand_isometry K r m hm).completion_map

end TateDisk

/-- The tame principal-unit root exists inside the Tate algebra of the
same closed disk. -/
theorem exists_tame_principalUnit_root_on_disk [IsUltrametricDist K] {r : ℝ≥0} [Fact (0 < r)]
    {p n : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (hn : ¬ p ∣ n)
    {h : TateDisk K r} (hh : ‖h‖ < 1) : ∃ u : TateDisk K r, IsUnit u ∧
    u ^ n = 1 + h ∧ ‖u - 1‖ ≤ ‖h‖ := by
  letI : NormedAlgebra ℚ_[p] (TateDisk K r) :=
    NormedAlgebra.restrictScalars ℚ_[p] K (TateDisk K r)
  exact exists_principalUnit_root_of_padic hn hh

end EValuesFactorization
