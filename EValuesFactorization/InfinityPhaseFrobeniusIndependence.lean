import EValuesFactorization.InverseFourierPhaseRamification
import FrobeniusIntegerShiftIndependence

/-! Independence of the exact ramified Frobenius amplitudes in the formal phase algebra. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

local notation "B" => Polynomial (LaurentSeries K)

attribute [local instance 2500] inverseFourierPhaseGroundModule AddMonoidAlgebra.module Finsupp.module

omit [CharZero K] in
private theorem phaseRamifiedAmplitude_coeff (q : ℕ) (hq : 0 < q) (s n : ℤ) (f : B) (k : ℕ) :
    ((phaseRamifiedAmplitude q hq s f).coeff k).coeff n =
      (TateDisk.formalLaurentExpand K q hq (f.coeff k)).coeff (n - s) := by
  let e := TateDisk.formalLaurentExpand K q hq
  change ((Polynomial.C (single s (1 : K)) * f.map e).coeff k).coeff n = _
  rw [coeff_C_mul, Polynomial.coeff_map]
  simpa only [sub_add_cancel, one_mul] using
    (HahnSeries.coeff_single_mul_add (r := (1 : K)) (x := e (f.coeff k)) (a := n - s) (b := s))

private theorem phaseRamifiedFrobenius_seed_coeff (q : ℕ) (hq : 0 < q) (s : ℤ)
    (S : ℕ → K[X]) (ρ : K) (u : K[X]) (k : ℕ) :
    ((phaseRamifiedAmplitude q hq s (polynomialLogFrobeniusAmplitude S ρ u)).coeff k).coeff s = u.coeff k := by
  rw [phaseRamifiedAmplitude_coeff, sub_self]
  have h := TateDisk.formalLaurentExpand_coeff_mul q hq ((polynomialLogFrobeniusAmplitude S ρ u).coeff k) 0
  simpa only [mul_zero, polynomialLogFrobeniusAmplitude_seed_coeff] using h

private theorem phaseRamifiedFrobenius_coeff_lt_shift (q : ℕ) (hq : 0 < q) (s n : ℤ) (hn : n < s)
    (S : ℕ → K[X]) (ρ : K) (u : K[X]) (k : ℕ) :
    ((phaseRamifiedAmplitude q hq s (polynomialLogFrobeniusAmplitude S ρ u)).coeff k).coeff n = 0 := by
  rw [phaseRamifiedAmplitude_coeff]
  by_cases h : n - s ∈ Set.range (fun j : ℤ => (q : ℤ) * j)
  · obtain ⟨j, hj⟩ := h
    rw [← hj, TateDisk.formalLaurentExpand_coeff_mul]
    have hqZ : (0 : ℤ) < q := Int.ofNat_pos.mpr hq
    have hj' : j < 0 := by
      have hNeg : 0 > (q : ℤ) * j := hj.trans_lt (sub_neg.mpr hn)
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg hqZ.le h)) hNeg
    exact polynomialLogFrobeniusAmplitude_negative_coeff S ρ u j hj' k
  · exact TateDisk.formalLaurentExpand_coeff_notin_range q hq _ h

private theorem finsupp_linear_relation_at {R M ι γ : Type*} [Field R] [AddCommGroup M] [Module R M]
    [Fintype ι] (v : ι → γ →₀ M) (c : ι → R) (a : γ) (h : ∑ i, c i • v i = 0) :
    ∑ i, c i • v i a = 0 := by
  let ψ : (γ →₀ M) →ₗ[R] M := Finsupp.lapply a
  simpa only [map_sum, map_smul, map_zero, Finsupp.lapply_apply, ψ] using congrArg ψ h

omit [CharZero K] in
private theorem coeff_coeff_smul (a : K) (f : B) (k : ℕ) (n : ℤ) :
    ((a • f).coeff k).coeff n = a * (f.coeff k).coeff n := by
  rw [Algebra.smul_def, Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, coeff_C_mul]
  simpa only [add_zero] using
    (HahnSeries.coeff_single_mul_add (r := a) (x := f.coeff k) (a := n) (b := 0))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Distinct actual phases, integer shifts and logarithmic seed orders
give independent scalar solutions over the constant field. The amplitudes
may come from different exact Euler symbols. -/
theorem phaseRamifiedFrobenius_relation_eq_zero {ι ν : Type*} [Fintype ι]
    (q : ℕ) (hq : 0 < q) (phase : ι → (ν →₀ ℤ)) (shift : ι → ℤ) (seedOrder : ι → ℕ)
    (S : ι → ℕ → K[X]) (ρ : ι → K)
    (hInj : Function.Injective (fun i => (phase i, shift i, seedOrder i))) (c : ι → K)
    (hc : ∑ i, c i • (AddMonoidAlgebra.single (phase i) (phaseRamifiedAmplitude q hq (shift i)
        (polynomialLogFrobeniusAmplitude (S i) (ρ i) (Polynomial.X ^ seedOrder i))) : LaurentLattice ν B) = 0) :
    ∀ i, c i = 0 := by
  classical
  let f (i : ι) := phaseRamifiedAmplitude q hq (shift i)
    (polynomialLogFrobeniusAmplitude (S i) (ρ i) (Polynomial.X ^ seedOrder i))
  intro i
  by_contra hi
  let used := Finset.univ.filter (fun j => phase j = phase i ∧ c j ≠ 0)
  have hUsed : used.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi⟩⟩
  obtain ⟨i₀, hi₀, hLeast⟩ := Finset.exists_min_image used shift hUsed
  have hi₀' := (Finset.mem_filter.mp hi₀).2
  have hProjected := finsupp_linear_relation_at
    (fun j => (AddMonoidAlgebra.single (phase j) (f j) : LaurentLattice ν B)) c (phase i) hc
  have hz := congrArg (fun (b : B) => (b.coeff (seedOrder i₀)).coeff (shift i₀)) hProjected
  simp only [Polynomial.finset_sum_coeff, HahnSeries.coeff_sum, coeff_coeff_smul,
    Polynomial.coeff_zero, HahnSeries.coeff_zero] at hz
  have hDiagonal : (((AddMonoidAlgebra.single (phase i₀) (f i₀) : LaurentLattice ν B) (phase i)).coeff
      (seedOrder i₀)).coeff (shift i₀) = 1 := by
    rw [← hi₀'.1]
    change ((Finsupp.single (phase i₀) (f i₀) (phase i₀)).coeff (seedOrder i₀)).coeff (shift i₀) = 1
    rw [Finsupp.single_eq_same]
    simp [f, phaseRamifiedFrobenius_seed_coeff]
  have hOff (j : ι) (hj : j ≠ i₀) : (c j) *
    ((((AddMonoidAlgebra.single (phase j) (f j) : LaurentLattice ν B) (phase i)).coeff
      (seedOrder i₀)).coeff (shift i₀)) = 0 := by
    by_cases hPhase : phase j = phase i
    · by_cases hcj : c j = 0
      · simp [hcj]
      have hShift : shift i₀ ≤ shift j := hLeast j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPhase, hcj⟩)
      rw [← hPhase]
      change (c j) * (((Finsupp.single (phase j) (f j) (phase j)).coeff (seedOrder i₀)).coeff (shift i₀)) = 0
      rw [Finsupp.single_eq_same]
      by_cases hEq : shift i₀ = shift j
      · have hOrder : seedOrder j ≠ seedOrder i₀ := fun h =>
          hj (hInj (Prod.ext (hPhase.trans hi₀'.1.symm) (Prod.ext hEq.symm h)))
        rw [hEq]
        simp [f, phaseRamifiedFrobenius_seed_coeff, Polynomial.coeff_X_pow, hOrder, Ne.symm hOrder]
      · have hLt : shift i₀ < shift j := lt_of_le_of_ne hShift hEq
        dsimp only [f]
        rw [phaseRamifiedFrobenius_coeff_lt_shift q hq _ _ hLt, mul_zero]
    · change (c j) * (((Finsupp.single (phase j) (f j) (phase i)).coeff (seedOrder i₀)).coeff (shift i₀)) = 0
      rw [Finsupp.single_eq_of_ne hPhase, Polynomial.coeff_zero, HahnSeries.coeff_zero, mul_zero]
  rw [Finset.sum_eq_single i₀ (fun j _ hj => hOff j hj)
    (fun h => (h (Finset.mem_univ _)).elim), hDiagonal, mul_one] at hz
  exact hi₀'.2 hz

end EValuesFactorization
