import EValuesFactorization.InverseFourierPhaseLogOperator
import EValuesFactorization.BorelFiniteSingularityRegularity
import FourierIndicialTwistedAmplitudes

/-! The exact reciprocal phase operator written in polynomial Euler form. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "B" => Polynomial (LaurentSeries K)
local notation "wPower" n:max => Polynomial.C (HahnSeries.single (n : ℤ) (1 : K))

attribute [local instance 2500] inverseFourierPhaseSelfModule inverseFourierPhaseGroundModule

set_option maxHeartbeats 1300000

/-- The polynomial in the true Euler endomorphism contributed by one
normal-ordered Borel monomial. -/
def inverseFourierPhaseTerm (j l : ℕ) (c : K) : K[X] :=
  Polynomial.C ((-1 : K) ^ j * c) * (descPochhammer K l).comp (Polynomial.C (j : K) - X)

/-- The phase-normalized inverse Fourier operator on the actual finite-log
amplitude, with all Laurent powers unchanged. -/
def inverseFourierPhaseLogAction (r : ℕ) (p : Fin (r + 1) → K[X]) (ρ : K) (f : B) : B :=
  ∑ j : Fin (r + 1), ∑ l ∈ (p j).support,
    (inverseFourierPhaseLogDerivative ρ)^[l]
      (wPower (-(j.val : ℤ)) * (((-1 : K) ^ j.val * (p j).coeff l) • f))

private theorem inverseFourierPhaseTerm_natDegree_le (j l : ℕ) (c : K) :
    (inverseFourierPhaseTerm j l c).natDegree ≤ l := by
  have hLinear : (Polynomial.C (j : K) - X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simp
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [descPochhammer_natDegree]
  simpa only [mul_one] using Nat.mul_le_mul_left l hLinear

private theorem inverseFourierPhaseLogAction_term (ρ : K) (j l : ℕ) (c : K) (f : B) :
    (inverseFourierPhaseLogDerivative ρ)^[l]
      (wPower (-(j : ℤ)) * (((-1 : K) ^ j * c) • f)) =
      wPower ((l : ℤ) - j) * (inverseFourierPhaseEulerEval ρ (inverseFourierPhaseTerm j l c)) f := by
  rw [inverseFourierPhaseLogDerivative_iterate_wPower, Int.cast_neg, Int.cast_natCast, neg_neg,
    phaseFallingEnd_eq_inverseFourierPhaseEulerEval, inverseFourierPhaseTerm, map_mul,
    Module.End.mul_apply, inverseFourierPhaseEulerEval_C_apply, map_smul]
  rw [show -(j : ℤ) + (l : ℤ) = (l : ℤ) - j by omega]

/-- Each coefficient is a polynomial in the reciprocal variable. Its
degree-zero part is the corresponding coefficient of the local indicial face. -/
def inverseFourierPhaseEulerCoefficient (r m : ℕ) (p : Fin (r + 1) → K[X]) (i : ℕ) : K[X] :=
  ∑ j : Fin (r + 1), ∑ l ∈ (p j).support,
    Polynomial.C ((inverseFourierPhaseTerm j.val l ((p j).coeff l)).coeff i) * X ^ (l + r - (m + j.val))

private theorem monomialEulerFactor (a : K) (n : ℕ) (f : B) :
    Polynomial.C (algebraMap K[X] (LaurentSeries K) (Polynomial.C a * X ^ n)) * f =
      wPower (n : ℤ) * (a • f) := by
  let e := algebraMap K[X] (LaurentSeries K)
  have hX : e X = single (1 : ℤ) (1 : K) := by
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]
  have hC : e (Polynomial.C a) = algebraMap K (LaurentSeries K) a := by
    change algebraMap K[X] (LaurentSeries K) (Polynomial.C a) = _
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
      LaurentSeries.algebraMap_apply]
  have hPow : e (X ^ n) = single (n : ℤ) (1 : K) := by
    rw [map_pow, hX, HahnSeries.single_pow, one_pow, nsmul_one]
  rw [Algebra.smul_def, map_mul, hC, hPow, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul]
  rw [mul_comm (single (n : ℤ) (1 : K))]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The actual inverse Fourier action is a finite polynomial Euler equation
after a single Laurent monomial is factored out. No regularity of the
other phase blocks is needed for this identity. -/
theorem inverseFourierPhaseLogAction_eq_euler (r d : ℕ) (p : Fin (r + 1) → K[X])
    (hDegree : ∀ j, (p j).natDegree ≤ d) (hReg : ReciprocalRegularSingularBounds r p) (ρ : K) (f : B) :
    let m := (p (Fin.last r)).natTrailingDegree
    inverseFourierPhaseLogAction r p ρ f =
      wPower ((m : ℤ) - r) * ∑ i : Fin (d + 1),
        Polynomial.C (algebraMap K[X] (LaurentSeries K) (inverseFourierPhaseEulerCoefficient r m p i.val)) *
          (inverseFourierPhaseEuler ρ)^[i.val] f := by
  let m := (p (Fin.last r)).natTrailingDegree
  let e := algebraMap K[X] (LaurentSeries K)
  let A (j : Fin (r + 1)) (l : ℕ) := inverseFourierPhaseTerm j.val l ((p j).coeff l)
  let G (j : Fin (r + 1)) (l : ℕ) := l + r - (m + j.val)
  let E := inverseFourierPhaseEuler ρ
  have hVal (j : Fin (r + 1)) (l : ℕ) (hl : l ∈ (p j).support) : m + j.val ≤ l + r := by
    have hCoeff := Polynomial.mem_support_iff.mp hl
    have hNonzero : p j ≠ 0 := fun h => hCoeff (by simp [h])
    exact (hReg j hNonzero).trans (Nat.add_le_add_right (natTrailingDegree_le_of_ne_zero hCoeff) r)
  have hTermDegree (j : Fin (r + 1)) (l : ℕ) (hl : l ∈ (p j).support) : (A j l).natDegree ≤ d :=
    (inverseFourierPhaseTerm_natDegree_le _ _ _).trans ((le_natDegree_of_mem_supp l hl).trans (hDegree j))
  change inverseFourierPhaseLogAction r p ρ f =
    wPower ((m : ℤ) - r) * ∑ i : Fin (d + 1), Polynomial.C (e (inverseFourierPhaseEulerCoefficient r m p i.val)) * E^[i.val] f
  have hL : inverseFourierPhaseLogAction r p ρ f =
      ∑ j, ∑ l ∈ (p j).support, wPower ((l : ℤ) - j.val) * ∑ i : Fin (d + 1),
        (A j l).coeff i.val • E^[i.val] f := by
    unfold inverseFourierPhaseLogAction
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l hl
    rw [inverseFourierPhaseLogAction_term, inverseFourierPhaseEulerEval_apply_sum _ _ _ (hTermDegree j l hl)]
  let M (i : Fin (d + 1)) (j : Fin (r + 1)) (l : ℕ) : B :=
    wPower ((l : ℤ) - j.val) * ((A j l).coeff i.val • E^[i.val] f)
  have hOrder : (∑ j, ∑ l ∈ (p j).support, wPower ((l : ℤ) - j.val) * ∑ i : Fin (d + 1),
      (A j l).coeff i.val • E^[i.val] f) = ∑ i, ∑ j, ∑ l ∈ (p j).support, M i j l := by
    simp only [Finset.mul_sum]
    change (∑ j, ∑ l ∈ (p j).support, ∑ i, M i j l) = _
    calc
      _ = ∑ j, ∑ i, ∑ l ∈ (p j).support, M i j l := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hL, hOrder]
  simp only [inverseFourierPhaseEulerCoefficient, map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l hl
  change wPower ((l : ℤ) - j.val) * ((A j l).coeff i.val • E^[i.val] f) =
    wPower ((m : ℤ) - r) * (Polynomial.C (e (Polynomial.C ((A j l).coeff i.val) * X ^ G j l)) * E^[i.val] f)
  rw [monomialEulerFactor, ← mul_assoc, ← Polynomial.C_mul, HahnSeries.single_mul_single, one_mul]
  have hExponent : ((m : ℤ) - r) + (G j l : ℤ) = (l : ℤ) - j.val := by
    have h := hVal j l hl
    dsimp only [G]
    omega
  rw [hExponent]

set_option maxHeartbeats 1300000 in
/-- The constant term of each Euler coefficient recovers the exact phase
indicial face with `ρ=-ν` for the reciprocal exponent. -/
theorem inverseFourierPhaseEulerCoefficient_coeff_zero (r : ℕ) (p : Fin (r + 1) → K[X])
    (hReg : ReciprocalRegularSingularBounds r p) (i : ℕ) :
    let m := (p (Fin.last r)).natTrailingDegree
    (inverseFourierPhaseEulerCoefficient r m p i).coeff 0 =
      ((inverseFourierPhaseIndicial r m (fun j => (p j).coeff (m + j.val - r))).comp (-X)).coeff i := by
  classical
  let m := (p (Fin.last r)).natTrailingDegree
  change (inverseFourierPhaseEulerCoefficient r m p i).coeff 0 = _
  rw [inverseFourierPhaseEulerCoefficient, inverseFourierPhaseIndicial, sum_comp, finset_sum_coeff, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [finset_sum_coeff]
  have hVal (l : ℕ) (hl : l ∈ (p j).support) : m + j.val ≤ l + r := by
    have hCoeff := Polynomial.mem_support_iff.mp hl
    have hNonzero : p j ≠ 0 := fun h => hCoeff (by simp [h])
    exact (hReg j hNonzero).trans (Nat.add_le_add_right (natTrailingDegree_le_of_ne_zero hCoeff) r)
  by_cases hj : r ≤ m + j.val
  · let l₀ := m + j.val - r
    have hZeroIndex : l₀ + r - (m + j.val) = 0 := by dsimp only [l₀]; omega
    rw [if_pos hj, Finset.sum_eq_single l₀]
    · rw [hZeroIndex, pow_zero, mul_one, coeff_C_zero, mul_comp, C_comp, comp_assoc, add_comp, X_comp, C_comp]
      apply congrArg (fun q : K[X] => q.coeff i)
      change inverseFourierPhaseTerm j.val l₀ ((p j).coeff l₀) =
        Polynomial.C ((-1 : K) ^ j.val * (p j).coeff l₀) * (descPochhammer K l₀).comp (-X + Polynomial.C (j.val : K))
      rw [inverseFourierPhaseTerm, add_comm (-X), sub_eq_add_neg]
    · intro l hl hne
      rw [coeff_C_mul, coeff_X_pow]
      have hShift : l + r - (m + j.val) ≠ 0 := by
        have h := hVal l hl
        dsimp only [l₀] at hne
        omega
      simp [hShift, Ne.symm hShift]
    · intro hl
      have hCoeff : (p j).coeff l₀ = 0 := by
        exact not_not.mp (fun hn => hl (Polynomial.mem_support_iff.mpr hn))
      rw [hZeroIndex, pow_zero, mul_one, coeff_C_zero]
      simp [inverseFourierPhaseTerm, hCoeff]
  · rw [if_neg hj, zero_comp, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro l _
    rw [coeff_C_mul, coeff_X_pow]
    have hShift : l + r - (m + j.val) ≠ 0 := by omega
    simp [hShift, Ne.symm hShift]

/-- The polynomial symbols supplied to the shared Frobenius construction. -/
def inverseFourierPhaseEulerSymbols (r m d : ℕ) (p : Fin (r + 1) → K[X]) : ℕ → K[X] :=
  scalarEulerCoefficientSymbol d (fun i k => (inverseFourierPhaseEulerCoefficient r m p i.val).coeff k)

set_option maxHeartbeats 1300000 in
theorem inverseFourierPhaseEulerSymbols_zero (r d : ℕ) (p : Fin (r + 1) → K[X])
    (hDegree : ∀ j, (p j).natDegree ≤ d) (hReg : ReciprocalRegularSingularBounds r p) :
    let m := (p (Fin.last r)).natTrailingDegree
    inverseFourierPhaseEulerSymbols r m d p 0 =
      (inverseFourierPhaseIndicial r m (fun j => (p j).coeff (m + j.val - r))).comp (-X) := by
  let m := (p (Fin.last r)).natTrailingDegree
  let J := (inverseFourierPhaseIndicial r m (fun j => (p j).coeff (m + j.val - r))).comp (-X)
  change inverseFourierPhaseEulerSymbols r m d p 0 = J
  ext i
  by_cases hi : i ≤ d
  · let k : Fin (d + 1) := ⟨i, by omega⟩
    rw [show i = k.val from rfl, inverseFourierPhaseEulerSymbols, scalarEulerCoefficientSymbol_coeff_fin]
    exact inverseFourierPhaseEulerCoefficient_coeff_zero r p hReg k.val
  · have hJ : J.coeff i = 0 := by
      rw [← inverseFourierPhaseEulerCoefficient_coeff_zero r p hReg i, inverseFourierPhaseEulerCoefficient,
        finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      rw [finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro l hl
      have hn : (inverseFourierPhaseTerm j.val l ((p j).coeff l)).natDegree < i :=
        (inverseFourierPhaseTerm_natDegree_le _ _ _).trans_lt ((le_natDegree_of_mem_supp l hl).trans_lt
          ((hDegree j).trans_lt (lt_of_not_ge hi)))
      rw [coeff_eq_zero_of_natDegree_lt hn, Polynomial.C_0, zero_mul, Polynomial.coeff_zero]
    rw [hJ]
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt _ (lt_of_not_ge hi)
    unfold inverseFourierPhaseEulerSymbols scalarEulerCoefficientSymbol
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

end EValuesFactorization
