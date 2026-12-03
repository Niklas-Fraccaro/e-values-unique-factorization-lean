import EValuesFactorization.NumberFieldGalochkinDefectBudget
import WideEIntegralClosed.SubfactorialPrefixes

/-! The two prefix arithmetic classes supply the precise Bombieri budget hypotheses. -/

noncomputable section

open Filter NumberField Polynomial StrictEUnit WideEIntegralClosed
open scoped Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- Strict or broad existence of a common denominator for each cleared
connection prefix implies the corresponding budget for that same clearing. -/
theorem numberFieldConnectionDefectBudget_of_prefixArithmetic
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) :
    let clears (N D : ℕ) := ∀ n ≤ N, ∀ i j k, IsIntegral ℤ
      ((D : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)
    let budget (N : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) N,
      numberFieldConnectionDefect T U v
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ clears N D) →
      ∃ B, ∀ N, budget N ≤ B) ∧
    (HasSubfactorialPrefixDenominators clears → budget =o[atTop] fun n => Real.log (n : ℝ)) := by
  let clears (N D : ℕ) := ∀ n ≤ N, ∀ i j k, IsIntegral ℤ
    ((D : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)
  constructor
  · rintro ⟨B, hB, hPrefix⟩
    choose D hD hSize hIntegral using hPrefix
    exact (numberFieldConnectionDefectBudget_of_galochkin T hT U D hD hIntegral).1 ⟨B, hB, hSize⟩
  · intro hPrefix
    classical
    obtain ⟨_, _, hExist₀⟩ := hPrefix 1 zero_lt_one
    have hExist (N : ℕ) : ∃ D : ℕ, 0 < D ∧ clears N D := by
      obtain ⟨D, hD, _, hClears⟩ := hExist₀ N
      exact ⟨D, hD, hClears⟩
    let D (N : ℕ) := Nat.find (hExist N)
    have hD (N : ℕ) : 0 < D N := (Nat.find_spec (hExist N)).1
    have hIntegral (N : ℕ) : clears N (D N) := (Nat.find_spec (hExist N)).2
    apply (numberFieldConnectionDefectBudget_of_galochkin T hT U D hD hIntegral).2
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let η := ε / 2
    have hη : 0 < η := half_pos hε
    have hηAdd : η + η = ε := add_halves ε
    obtain ⟨B, hB, hSize⟩ := hPrefix η hη
    have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_atTop.1 (hLog.const_mul_atTop hη)) (Real.log B),
      eventually_gt_atTop (0 : ℕ)] with N hBLog hN
    obtain ⟨c, hc, hcs, hClears⟩ := hSize N
    have hMin : D N ≤ c := Nat.find_min' (hExist N) ⟨hc, hClears⟩
    have hMinReal : (D N : ℝ) ≤ c := by exact_mod_cast hMin
    have hDle : (D N : ℝ) ≤ B * (N.factorial : ℝ) ^ η := hMinReal.trans hcs
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNLog := Real.log_nonneg hN₁
    have hFLog : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    have hMainLog : Real.log (D N : ℝ) ≤ Real.log B + η * Real.log (N.factorial : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast hD N : (0 : ℝ) < D N) hDle
      rwa [Real.log_mul (zero_lt_one.trans_le hB).ne' (by positivity), Real.log_rpow (by positivity)] at h
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (mul_nonneg hNpos.le hNLog)]
    calc
      _ ≤ Real.log B + η * Real.log (N.factorial : ℝ) := hMainLog
      _ ≤ η * ((N : ℝ) * Real.log (N : ℝ)) + η * ((N : ℝ) * Real.log (N : ℝ)) := by
        apply add_le_add (hBLog.trans ?_) (mul_le_mul_of_nonneg_left hFLog hη.le)
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hNLog hN₁) hη.le
      _ = ε * ((N : ℝ) * Real.log (N : ℝ)) := by rw [← add_mul, hηAdd]

end EValuesFactorization
