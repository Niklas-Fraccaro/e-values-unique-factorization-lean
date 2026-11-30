import EValuesFactorization.StrictValueEvaluation
import WideE.Taylor
import Stage26FiniteCoefficientField
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Finsupp.Encodable

/-! Actual E-functions and E-values are countable. Nonzero polynomial ODEs
give recurrences with finite prefixes that determine the entire function. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit
open scoped BigOperators

section Recurrences

variable {K : Type*} [Field K] [CharZero K]

private def RecurrenceSolutions (r N : ℕ) (q : Fin (r + 1) → Polynomial K) : Set (ℕ → K) :=
  {a | (∀ n ≥ N, (q (Fin.last r)).eval (n : K) ≠ 0) ∧
    ∀ n ≥ N, ∑ i, (q i).eval (n : K) * a (n + i.val) = 0}

omit [CharZero K] in
private theorem recurrenceSolutions_countable [Countable K] (r N : ℕ)
    (q : Fin (r + 1) → Polynomial K) : (RecurrenceSolutions r N q).Countable := by
  let f (x : RecurrenceSolutions r N q) (i : Fin (N + r)) := x.val i
  suffices Function.Injective f from this.countable
  intro x y hxy
  apply Subtype.ext
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N + r
    · exact congrFun hxy ⟨n, hn⟩
    · have hnr : n - r + r = n := Nat.sub_add_cancel (by omega)
      have hN : N ≤ n - r := by omega
      have hx := x.property.2 (n - r) hN
      have hy := y.property.2 (n - r) hN
      rw [Fin.sum_univ_castSucc, Fin.val_last, hnr] at hx hy
      have hprefix :
          (∑ i : Fin r, (q i.castSucc).eval ((n - r : ℕ) : K) * x.val (n - r + i.castSucc.val)) =
          ∑ i : Fin r, (q i.castSucc).eval ((n - r : ℕ) : K) * y.val (n - r + i.castSucc.val) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : n - r + i.castSucc.val < n := by
          change n - r + i.val < n
          have := i.isLt
          omega
        rw [ih _ hi]
      rw [hprefix] at hx
      exact mul_left_cancel₀ (x.property.1 _ hN) (add_left_cancel (hx.trans hy.symm))

private theorem exists_recurrenceSolution (a : ℕ → K) (r : ℕ)
    (q : Fin (r + 1) → Polynomial K) (hne : ∃ i, q i ≠ 0)
    (h : ∀ n : ℕ, ∑ i, (q i).eval (n : K) * a (n + i.val) = 0) :
    ∃ (d N : ℕ) (p : Fin (d + 1) → Polynomial K), a ∈ RecurrenceSolutions d N p := by
  classical
  induction r with
  | zero =>
    have hne' : q (Fin.last 0) ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      have h : i = Fin.last 0 := Fin.ext (by simp)
      rwa [h] at hi
    obtain ⟨N, hN⟩ := stage26_polynomial_eventually_nat_nonzero _ hne'
    exact ⟨0, N, q, hN, fun n _ => h n⟩
  | succ r ih =>
    by_cases hlast : q (Fin.last (r + 1)) = 0
    · let q' : Fin (r + 1) → Polynomial K := fun i => q i.castSucc
      have hq' : ∃ i, q' i ≠ 0 := by
        obtain ⟨i, hi⟩ := hne
        refine Fin.lastCases ?_ (fun j hj => ⟨j, hj⟩) i hi
        simp [hlast]
      exact ih q' hq' fun n => by simpa [Fin.sum_univ_castSucc, hlast, q'] using h n
    · obtain ⟨N, hN⟩ := stage26_polynomial_eventually_nat_nonzero _ hlast
      exact ⟨r + 1, N, q, hN, fun n _ => h n⟩

private def AllRecurrenceSolutions (K : Type*) [Field K] [CharZero K] : Set (ℕ → K) :=
  ⋃ r : ℕ, ⋃ N : ℕ, ⋃ q : (Fin (r + 1) → Polynomial K), RecurrenceSolutions r N q

private theorem allRecurrenceSolutions_countable [Countable K] : (AllRecurrenceSolutions K).Countable := by
  let f : Polynomial K → ℕ →₀ K := Polynomial.toFinsupp
  letI : Countable (Polynomial K) :=
    (show Function.Injective f from Polynomial.toFinsupp_injective).countable
  apply Set.countable_iUnion
  intro r
  apply Set.countable_iUnion
  intro N
  exact Set.countable_iUnion (fun q => recurrenceSolutions_countable r N q)

end Recurrences

local notation "k₀" => WideE.AlgebraicComplex

theorem algebraicComplex_countable : Countable k₀ := by
  let A := {z : ℂ | IsAlgebraic ℚ z}
  letI : Countable A := Algebraic.countable ℚ ℂ
  let f (z : k₀) : A :=
    ⟨z, mem_algebraicClosure_iff.mp z.property⟩
  exact (show Function.Injective f from fun _ _ h =>
    Subtype.ext (congrArg (fun z : A => z.val) h)).countable


set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- Finite algebraic Taylor data are enough to count all actual wide E-functions. -/
theorem wideEFunctions_countable : Set.Countable {f : ℂ → ℂ | IsWideEFunction f} := by
  classical
  letI := algebraicComplex_countable
  let S : Set (ℂ → ℂ) := {f | IsWideEFunction f}
  let a (f : S) := f.property.choose
  have hd (f : S) : Differentiable ℂ f.val := f.property.choose_spec.1
  have hs (f : S) : HasFactorialExpansion f.val (a f) := f.property.choose_spec.2.1
  have ho (f : S) : HasAlgebraicPolynomialODE f.val := f.property.choose_spec.2.2.1
  let t (f : S) := subfieldEntireTaylorAlgHom algebraicSubfield (taylorRealization f.val (hd f) (hs f))
  let c (f : S) (n : ℕ) := PowerSeries.coeff k₀ n (t f)
  have hc (f : S) : c f ∈ AllRecurrenceSolutions k₀ := by
    obtain ⟨m, p, hp, hode⟩ := formal_polynomial_ode (hd f) (hs f) (ho f)
    obtain ⟨r, q, hq, hrec⟩ := stage26_finite_ode_has_recurrence m p (t f) hp hode
    obtain ⟨d, N, q', h'⟩ := exists_recurrenceSolution (c f) r q hq hrec
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨q', h'⟩⟩⟩
  letI : Countable (AllRecurrenceSolutions k₀) := allRecurrenceSolutions_countable
  let g (f : S) : AllRecurrenceSolutions k₀ := ⟨c f, hc f⟩
  suffices Function.Injective g from this.countable
  intro f f' h
  have ha : a f = a f' := by
    funext n
    have hn := congrArg (fun s : AllRecurrenceSolutions k₀ => s.val n) h
    change PowerSeries.coeff k₀ n (t f) = PowerSeries.coeff k₀ n (t f') at hn
    simp only [t, taylorRealization_coeff] at hn
    exact (div_left_inj' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hn
  apply Subtype.ext
  funext z
  exact (hs f z).unique (by simpa only [ha] using hs f' z)

/-- Both actual value rings are countable. -/
theorem wideValueSubring_countable : Countable WideE.valueSubring := by
  let S : Set (ℂ → ℂ) := {f | IsWideEFunction f}
  letI : Countable S := wideEFunctions_countable
  let f (g : S) : WideE.valueSubring := ⟨g.val 1, ⟨g.val, g.property, rfl⟩⟩
  suffices Function.Surjective f from this.countable
  intro x
  obtain ⟨g, hg, he⟩ := x.property
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

theorem strictValueSubring_countable : Countable StrictEUnit.strictEValueSubring := by
  letI := wideValueSubring_countable
  let f (x : StrictEUnit.strictEValueSubring) : WideE.valueSubring :=
    ⟨x.val, isWideEValue_of_strict x.property⟩
  exact (show Function.Injective f from fun _ _ h =>
    Subtype.ext (congrArg (fun z : WideE.valueSubring => z.val) h)).countable

/-- The Laurent E-functions in Proposition 3 form a countable set. -/
theorem widePunctured_countable : Countable WidePunctured := by
  let S : Set (ℂ → ℂ) := {f | IsWideEFunction f}
  letI : Countable S := wideEFunctions_countable
  let f (g : S × ℕ) : WidePunctured :=
    ⟨fun z => g.1.val z / (z : ℂ) ^ g.2, ⟨g.1.val, g.1.property, g.2, fun _ => rfl⟩⟩
  suffices Function.Surjective f from this.countable
  intro x
  obtain ⟨g, hg, n, h⟩ := x.property
  exact ⟨(⟨g, hg⟩, n), Subtype.ext (funext fun z => (h z).symm)⟩

end

end EValuesFactorization
