import RamifiedTwistedJet
import Stage30SolutionIndependence
import Stage38OrdinarySourceTransport

/-! Distinct fractional exponents occupy disjoint Laurent degrees after a common ramification. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem coeff_shifted_ramification (q : ℕ) (hq : q ≠ 0) (m n : ℤ) (f : K⸨X⸩) :
    (single m (1 : K) * stage38_laurentRamification q hq f).coeff ((q : ℤ) * n + m) =
      f.coeff n := by
  rw [coeff_single_mul_add, one_mul, stage38_laurentRamification_coeff]

private theorem coeff_shifted_ramification_of_distinct (q : ℕ) (hq : q ≠ 0)
    (m k n : ℤ) (h : m % (q : ℤ) ≠ k % (q : ℤ)) (f : K⸨X⸩) :
    (single m (1 : K) * stage38_laurentRamification q hq f).coeff ((q : ℤ) * n + k) = 0 := by
  rw [show (q : ℤ) * n + k = ((q : ℤ) * n + k - m) + m by omega, coeff_single_mul_add, one_mul]
  apply stage38_laurentRamification_coeff_outside
  rintro ⟨j, hj⟩
  change (q : ℤ) * j = (q : ℤ) * n + k - m at hj
  have hSum : (q : ℤ) * j + m = (q : ℤ) * n + k := by omega
  have hMod (x y : ℤ) : ((q : ℤ) * x + y) % (q : ℤ) = y % (q : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_left]
  exact h (by simpa only [hMod] using congrArg (fun x : ℤ => x % (q : ℤ)) hSum)

/-- A zero sum of ramified finite-log blocks in distinct exponent classes has
every original block zero. This uses Laurent coefficients at one congruence
class at a time and applies to arbitrary finite logarithmic degree. -/
theorem sum_ramified_logBlocks_eq_zero_iff (q : ℕ) (hq : q ≠ 0) (m : ι → ℤ)
    (hm : Function.Injective fun i => m i % (q : ℤ)) (p : ι → (K⸨X⸩)[X]) :
    (∑ i, Polynomial.C (single (m i) (1 : K)) * stage38_logRamification q hq (p i)) = 0 ↔
      ∀ i, p i = 0 := by
  constructor
  · intro h i
    apply Polynomial.ext
    intro j
    apply HahnSeries.ext
    funext n
    have hCoeff := congrArg (fun f : (K⸨X⸩)[X] => (f.coeff j).coeff ((q : ℤ) * n + m i)) h
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, stage38_logRamification_coeff,
      HahnSeries.coeff_sum, Polynomial.coeff_zero, HahnSeries.coeff_zero] at hCoeff
    rw [Finset.sum_eq_single i] at hCoeff
    · simpa only [coeff_shifted_ramification] using hCoeff
    · intro k _ hki
      exact coeff_shifted_ramification_of_distinct q hq _ _ _ (hm.ne hki) _
    · simp
  · intro hp
    simp [hp, map_zero]

variable [CharZero K]

local notation "P" => (K⸨X⸩)[X]
local notation "E" => RatFunc (LaurentSeries K)

/-- Realize a finite-log block of exponent m/q in the common ramified fraction field. -/
def ramifiedFourierLogBlock (q : ℕ) (hq : q ≠ 0) (m : ℤ) (p : P) : E :=
  stage38_logAmbient (Polynomial.C (single m (1 : K)) * stage38_logRamification q hq p)

theorem ramifiedFourierLogBlock_sum {J : Type*} (q : ℕ) (hq : q ≠ 0) (m : ℤ)
    (s : Finset J) (p : J → P) :
    ramifiedFourierLogBlock q hq m (∑ j ∈ s, p j) = ∑ j ∈ s, ramifiedFourierLogBlock q hq m (p j) := by
  simp only [ramifiedFourierLogBlock, map_sum, Finset.mul_sum]

theorem ramifiedFourierLogBlock_constant_mul (q : ℕ) (hq : q ≠ 0) (m : ℤ) (c : K) (p : P) :
    ramifiedFourierLogBlock q hq m (Polynomial.C (single (0 : ℤ) c) * p) =
      algebraMap K E c * ramifiedFourierLogBlock q hq m p := by
  have hC : (Polynomial.C (single (0 : ℤ) c) : P) = algebraMap K P c := by
    rw [Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  simp only [ramifiedFourierLogBlock, hC, map_mul, AlgHom.commutes, mul_left_comm]

/-- Separate distinct residue classes also in the common ramified fraction field. -/
theorem sum_ramifiedFourierLogBlock_eq_zero_iff (q : ℕ) (hq : q ≠ 0) (m : ι → ℤ)
    (hm : Function.Injective fun i => m i % (q : ℤ)) (p : ι → P) :
    (∑ i, ramifiedFourierLogBlock q hq (m i) (p i)) = 0 ↔ ∀ i, p i = 0 := by
  rw [← sum_ramified_logBlocks_eq_zero_iff q hq m hm p]
  simp only [ramifiedFourierLogBlock, ← map_sum, map_eq_zero_iff _ stage38_logAmbient_injective]

/-- The transformed ordinary derivative is minus the reciprocal variable
times the normalized Euler derivative after ramification. -/
def ramifiedFourierDerivation (q : ℕ) (hq : q ≠ 0) : Derivation K E E :=
  (-stage38_logAmbient (stage38_sourceCoordinate (K := K) q) : E) • formalAmbientDerivation (k := K) q hq

theorem ramifiedFourierDerivation_logBlock (q : ℕ) (hq : q ≠ 0) (m : ℤ) (a : K)
    (ha : (m : K) / (q : K) = a) (p : P) :
    ramifiedFourierDerivation q hq (ramifiedFourierLogBlock q hq m p) =
      ramifiedFourierLogBlock q hq m (-(stage38_sourceCoordinate 1 * twistedLogPolynomialEuler a p)) := by
  let t := Polynomial.C (single m (1 : K))
  let R := stage38_logRamification (K := K) q hq
  let i := stage38_logAmbient (L := K)
  change (-i (stage38_sourceCoordinate q)) * formalAmbientDerivation q hq (i (t * R p)) =
    i (t * R (-(stage38_sourceCoordinate 1 * twistedLogPolynomialEuler a p)))
  rw [stage38_logAmbient_differential, ramified_external_power_twistedEuler q hq m a ha]
  have hCoord : R (stage38_sourceCoordinate 1) = stage38_sourceCoordinate q := by
    rw [stage38_logRamification_coordinate, mul_one]
  have hImage : R (-(stage38_sourceCoordinate 1 * twistedLogPolynomialEuler a p)) =
      -(stage38_sourceCoordinate q * R (twistedLogPolynomialEuler a p)) := by
    rw [map_neg, map_mul, hCoord]
  rw [hImage]
  simp only [map_mul, map_neg]
  ring

/-- The common ramified Fourier differential field has exactly the original constants. -/
theorem ramifiedFourierDerivation_constants (q : ℕ) (hq : q ≠ 0) (x : E) :
    ramifiedFourierDerivation q hq x = 0 ↔ ∃ c : K, algebraMap K E c = x := by
  have hCoord : (stage38_sourceCoordinate (K := K) q : P) ≠ 0 := by
    intro h
    have hCoeff := congrArg (fun u : P => (u.coeff 0).coeff (q : ℤ)) h
    exact one_ne_zero (by simpa only [stage38_sourceCoordinate, Polynomial.coeff_C_zero, coeff_single_same,
      Polynomial.coeff_zero, HahnSeries.coeff_zero] using hCoeff)
  have hNonzero : -stage38_logAmbient (stage38_sourceCoordinate (K := K) q) ≠ 0 :=
    neg_ne_zero.mpr ((map_ne_zero_iff _ stage38_logAmbient_injective).mpr hCoord)
  exact stage30_scaled_formal_constants q hq _ hNonzero x

end EValuesFactorization
