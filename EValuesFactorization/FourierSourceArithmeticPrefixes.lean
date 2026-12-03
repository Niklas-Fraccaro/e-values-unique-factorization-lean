import EValuesFactorization.RationalFourierSourceFrame
import NormalizedLogPrefixArithmetic
import WideE.Basic
import WideEIntegralClosed.SubfactorialPrefixes

/-! Joint number-field prefixes of the chosen factorial-normalized Fourier source rows. -/

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

omit [NumberField K] in
private theorem integral_of_product_multiplier {I : Type*} [Fintype I] [DecidableEq I]
    (D : I → ℕ) {x : K} (i : I) (h : IsIntegral ℤ ((D i : K) * x)) :
    IsIntegral ℤ ((↑(∏ i : I, D i) : K) * x) := by
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ i)
  rw [hc, Nat.cast_mul]
  convert (ordinaryJet_natCast_integral (K := K) c).mul h using 1
  ring

/-- In the original number field, strict or broad arithmetic of the
factorial-normalized source modes gives a joint prefix denominator. There
are only finitely many relevant log modes in the fixed Laurent rows. -/
theorem rationalFourierSourceRows_prefix_denominators
    (p : Matrix ι ι (K⸨X⸩)[X]) (w : Matrix ι ι (LaurentPolynomial K))
    (e : K →ₐ[ℚ] AlgebraicComplex) :
    let s (i j : ι) := logLaurentRowFunctional
      (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
    let a (i j : ι) (k n : ℕ) := (n.factorial : K) * ((s i j).coeff n).coeff k
    let clears (N D : ℕ) := ∀ n ≤ N, ∀ (i j : ι) (k : ℕ), IsIntegral ℤ ((D : K) * a i j k n)
    ((∀ i j k, HasStrictEArithmetic (fun n => e (a i j k n))) →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧ clears N D) ∧
    ((∀ i j k, WideE.HasWideEArithmetic (fun n => e (a i j k n))) →
      HasSubfactorialPrefixDenominators clears) := by
  classical
  let s (i j : ι) := logLaurentRowFunctional
    (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
  let a (i j : ι) (k n : ℕ) := (n.factorial : K) * ((s i j).coeff n).coeff k
  have hDegree (ij : ι × ι) := logLaurentRowFunctional_has_bounded_degree (fun l => p l ij.2) (w ij.1)
  choose d hd using hDegree
  let KLog := (Finset.univ : Finset (ι × ι)).sup d
  let I := ι × ι × Fin (KLog + 1)
  let f (α : I) : ℕ → K := a α.1 α.2.1 α.2.2
  let eℂ : K →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val.comp e
  have hIntegral (D : ℕ) (x : K) (h : IsIntegral ℤ ((D : ℂ) * (e x : ℂ))) :
      IsIntegral ℤ ((D : K) * x) := by
    apply (isIntegral_algHom_iff (eℂ.restrictScalars ℤ) eℂ.injective).mp
    change IsIntegral ℤ (eℂ ((D : K) * x))
    rw [map_mul, map_natCast]
    exact h
  have hAll (D N : ℕ) (h : ∀ α : I, ∀ n ≤ N, IsIntegral ℤ ((D : K) * f α n)) :
      ∀ n ≤ N, ∀ (i j : ι) (k : ℕ), IsIntegral ℤ ((D : K) * a i j k n) := by
    intro n hn i j k
    by_cases hk : k ≤ KLog
    · exact h ⟨i, j, ⟨k, Nat.lt_succ_of_le hk⟩⟩ n hn
    · have hD : ((s i j).coeff (n : ℤ)).natDegree ≤ KLog :=
        (hd (i, j) n).trans (Finset.le_sup (f := d) (Finset.mem_univ (i, j)))
      simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt (hD.trans_lt (lt_of_not_ge hk)), isIntegral_zero]
  change ((∀ i j k, HasStrictEArithmetic (fun n => e (a i j k n))) → _) ∧
    ((∀ i j k, WideE.HasWideEArithmetic (fun n => e (a i j k n))) → _)
  constructor
  · intro h
    have hStrict (α : I) := h α.1 α.2.1 α.2.2
    choose B hB _ D hD hSize hInt using hStrict
    have hBprod : 1 ≤ ∏ α : I, B α := by
      simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => (1 : ℝ)) (g := B)
        (fun _ _ => zero_le_one) (fun α _ => hB α))
    refine ⟨∏ α : I, B α, hBprod, fun N => ?_⟩
    refine ⟨∏ α : I, D α N, Finset.prod_pos (fun α _ => hD α N), ?_, ?_⟩
    · rw [Nat.cast_prod, ← Finset.prod_pow]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun α _ => hSize α N)
    · apply hAll
      intro α n hn
      exact integral_of_product_multiplier (fun β => D β N) α (hIntegral (D α N) (f α n) (hInt α N n hn))
  · intro h ε hε
    let t := Fintype.card I
    let η := ε / ((t : ℝ) + 1)
    have hη : 0 < η := by dsimp only [η]; positivity
    have hη₁ : η * (t : ℝ) ≤ ε := by
      calc
        _ ≤ η * ((t : ℝ) + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hWide (α : I) := h α.1 α.2.1 α.2.2 η hη
    choose B hB _ D hD hSize hInt using hWide
    have hBprod : 1 ≤ ∏ α : I, B α := by
      simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => (1 : ℝ)) (g := B)
        (fun _ _ => zero_le_one) (fun α _ => hB α))
    refine ⟨∏ α : I, B α, hBprod, fun N => ?_⟩
    refine ⟨∏ α : I, D α N, Finset.prod_pos (fun α _ => hD α N), ?_, ?_⟩
    · have hFac : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
      calc
        _ = ∏ α : I, (D α N : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ α : I, (B α * (N.factorial : ℝ) ^ η) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun α _ => hSize α N)
        _ = (∏ α : I, B α) * (N.factorial : ℝ) ^ (η * (t : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hFac hη₁)
          (zero_le_one.trans hBprod)
    · apply hAll
      intro α n hn
      exact integral_of_product_multiplier (fun β => D β N) α (hIntegral (D α N) (f α n) (hInt α N n hn))

end EValuesFactorization
