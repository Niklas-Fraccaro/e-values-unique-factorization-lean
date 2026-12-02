import EValuesFactorization.TateNearPowerSubstitution
import Mathlib.Data.Nat.Choose.Dvd

/-! The leading term of the power map dominates on generic disks above the
factorial radius. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K]

/-- The power map written in the local coordinates at `t` and `t ^ p`. -/
def frobeniusLocalCoordinate (p : ℕ) (t : K) : K[X] :=
  (X + C t) ^ p - C (t ^ p)

@[simp] theorem coeff_zero_frobeniusLocalCoordinate (p : ℕ) (t : K) :
    (frobeniusLocalCoordinate p t).coeff 0 = 0 := by
  rw [frobeniusLocalCoordinate, coeff_sub, coeff_X_add_C_pow, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, coeff_C, if_pos rfl, sub_self]

theorem coeff_frobeniusLocalCoordinate_of_ne_zero (p : ℕ) (t : K) {n : ℕ} (h₀ : n ≠ 0) :
    (frobeniusLocalCoordinate p t).coeff n = t ^ (p - n) * (p.choose n : K) := by
  rw [frobeniusLocalCoordinate, coeff_sub, coeff_C, if_neg h₀, sub_zero, coeff_X_add_C_pow]

theorem frobeniusLocalCoordinate_monic_natDegree (p : ℕ) (hp : 0 < p) (t : K) :
    (frobeniusLocalCoordinate p t).Monic ∧ (frobeniusLocalCoordinate p t).natDegree = p := by
  have hCoeff : (frobeniusLocalCoordinate p t).coeff p = 1 := by
    rw [coeff_frobeniusLocalCoordinate_of_ne_zero p t hp.ne', Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, mul_one]
  have hLe : (frobeniusLocalCoordinate p t).natDegree ≤ p := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_frobeniusLocalCoordinate_of_ne_zero p t (hp.trans hn).ne',
      Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, mul_zero]
  have hDegree := natDegree_eq_of_le_of_coeff_ne_zero hLe (by rw [hCoeff]; exact one_ne_zero)
  exact ⟨by rw [Monic, ← coeff_natDegree, hDegree, hCoeff], hDegree⟩

variable [IsUltrametricDist K]

private theorem nnnorm_choose_le_nnnorm_prime (p : ℕ) [Fact p.Prime] {n : ℕ}
    (h₀ : n ≠ 0) (hn : n < p) :
    ‖(p.choose n : K)‖₊ ≤ ‖(p : K)‖₊ := by
  obtain ⟨a, ha⟩ := (Fact.out : p.Prime).dvd_choose_self h₀ hn
  rw [ha, Nat.cast_mul, nnnorm_mul]
  exact mul_le_of_le_one_right (zero_le _) (IsUltrametricDist.nnnorm_natCast_le_one K a)

/-- For a disk of radius `s ≤ ‖t‖`, the inequality for the linear coefficient
already bounds all the nonleading terms of the local power map strictly below
its term of degree `p`. -/
theorem weighted_coeff_frobeniusLocalCoordinate_lt (p : ℕ) [Fact p.Prime]
    (t : K) {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ ‖t‖₊)
    (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    {n : ℕ} (hn : n < p) :
    ‖(frobeniusLocalCoordinate p t).coeff n‖₊ * s ^ n < s ^ p := by
  by_cases h₀ : n = 0
  · subst n
    simpa using pow_pos hs p
  let u := ‖t‖₊ / s
  have hu : 1 ≤ u := (le_div_iff₀ hs).mpr (by simpa using hst)
  have hRatio : ‖(p : K)‖₊ * u ^ (p - 1) < 1 := by
    change ‖(p : K)‖₊ * (‖t‖₊ / s) ^ (p - 1) < 1
    rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hs _)]
    exact hDominates
  have hExp : p - n ≤ p - 1 := Nat.sub_le_sub_left (Nat.pos_of_ne_zero h₀) p
  have hLower : ‖(p : K)‖₊ * u ^ (p - n) < 1 :=
    (mul_le_mul_left' (pow_le_pow_right' hu hExp) _).trans_lt hRatio
  have ht : u * s = ‖t‖₊ := div_mul_cancel₀ _ hs.ne'
  have hsPow : s ^ (p - n) * s ^ n = s ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hn.le]
  rw [coeff_frobeniusLocalCoordinate_of_ne_zero p t h₀, nnnorm_mul, nnnorm_pow]
  calc
    _ ≤ ‖t‖₊ ^ (p - n) * ‖(p : K)‖₊ * s ^ n :=
      mul_le_mul_right' (mul_le_mul_left' (nnnorm_choose_le_nnnorm_prime p h₀ hn) _) _
    _ = (‖(p : K)‖₊ * u ^ (p - n)) * s ^ p := by
      rw [← ht, mul_pow, ← hsPow]
      ring
    _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hLower (pow_pos hs p)

/-- On such a disk, the local coordinate map is a monic polynomial of degree
the cover degree with Gauss norm equal to the weight of its leading term. -/
theorem gaussNNNorm_frobeniusLocalCoordinate (p : ℕ) [Fact p.Prime] (t : K)
    {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ ‖t‖₊)
    (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1)) :
    gaussNNNorm s (frobeniusLocalCoordinate p t) = s ^ p := by
  let P := frobeniusLocalCoordinate p t
  obtain ⟨hMonic, hDegree⟩ := frobeniusLocalCoordinate_monic_natDegree p (Fact.out : p.Prime).pos t
  have hLead : P.coeff p = 1 := hDegree ▸ hMonic.coeff_natDegree
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    have hnp : n ≤ p := hDegree ▸ le_natDegree_of_mem_supp n hn
    rcases hnp.eq_or_lt with rfl | hlt
    · rw [hLead, nnnorm_one, one_mul]
    · exact (weighted_coeff_frobeniusLocalCoordinate_lt p t hs hst hDominates hlt).le
  · have h := gaussNNNorm_coeff_le s P p
    rwa [hLead, nnnorm_one, one_mul] at h

/-- The local power coordinate differs from its leading term by a strictly
smaller function in the weighted Gauss norm. -/
theorem gaussNNNorm_frobeniusLocalCoordinate_sub_X_pow_lt (p : ℕ) [Fact p.Prime] (t : K)
    {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ ‖t‖₊)
    (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1)) :
    gaussNNNorm s (frobeniusLocalCoordinate p t - X ^ p) < s ^ p := by
  let P := frobeniusLocalCoordinate p t
  obtain ⟨hMonic, hDegree⟩ := frobeniusLocalCoordinate_monic_natDegree p (Fact.out : p.Prime).pos t
  have hLead : P.coeff p = 1 := hDegree ▸ hMonic.coeff_natDegree
  apply (Finset.sup_lt_iff (pow_pos hs p)).mpr
  intro n hn
  rcases lt_trichotomy n p with hlt | heq | hgt
  · rw [coeff_sub, coeff_X_pow, if_neg (ne_of_lt hlt), sub_zero]
    exact weighted_coeff_frobeniusLocalCoordinate_lt p t hs hst hDominates hlt
  · subst n
    rw [coeff_sub, hLead, coeff_X_pow_self, sub_self, nnnorm_zero, zero_mul]
    exact pow_pos hs p
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hDegree.symm ▸ hgt),
      coeff_X_pow, if_neg (ne_of_gt hgt), sub_self, nnnorm_zero, zero_mul]
    exact pow_pos hs p

namespace TateDisk

variable {p : ℕ} [Fact p.Prime] {s : ℝ≥0} [Fact (0 < s)] [Fact (0 < s ^ p)]

/-- Pull back analytic functions along the local Frobenius power map. -/
def frobeniusLocalSubstitution (t : K) (hst : s ≤ ‖t‖₊)
    (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1)) :
    TateDisk K (s ^ p) →+* TateDisk K s :=
  nearPowerSubstitution (frobeniusLocalCoordinate p t) (Fact.out : p.Prime).pos
    (gaussNNNorm_frobeniusLocalCoordinate p t Fact.out hst hDominates)
    (gaussNNNorm_frobeniusLocalCoordinate_sub_X_pow_lt p t Fact.out hst hDominates)

/-- Above the dominance threshold the local Frobenius pullback is isometric. -/
theorem isometry_frobeniusLocalSubstitution (t : K) (hst : s ≤ ‖t‖₊)
    (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1)) :
    Isometry (frobeniusLocalSubstitution t hst hDominates) :=
  isometry_nearPowerSubstitution _ _ _ _

@[simp] theorem frobeniusLocalSubstitution_coe (t : K) (hst : s ≤ ‖t‖₊)
    (hDominates : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    (Q : GaussPolynomial K (s ^ p)) :
    frobeniusLocalSubstitution t hst hDominates (Q : TateDisk K (s ^ p)) =
      (↑(show GaussPolynomial K s from (Q : K[X]).comp (frobeniusLocalCoordinate p t)) : TateDisk K s) :=
  nearPowerSubstitution_coe _ _ _ _ Q

end TateDisk

end EValuesFactorization
