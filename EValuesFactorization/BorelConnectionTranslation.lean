import EValuesFactorization.GenericConnectionCoefficients
import WideE.ReciprocalRegularity
import RegularIndicialBinomialArithmetic

/-! Arithmetic of the same Borel companion after moving a finite point to zero. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix NumberField

namespace EValuesFactorization

variable {K : Type*} [Field K] {r : ℕ}

/-- Translation of polynomials to a finite point of the original connection. -/
def borelTranslate (a : K) : K[X] →+* K[X] := Polynomial.compRingHom (X + C a)

@[simp] theorem borelTranslate_C (a c : K) : borelTranslate a (C c) = C c := Polynomial.C_comp

@[simp] theorem borelTranslate_X (a : K) : borelTranslate a X = X + C a := Polynomial.X_comp

private theorem borelTranslate_derivative (a : K) (p : K[X]) :
    (borelTranslate a p).derivative = borelTranslate a p.derivative := by
  change (p.comp (X + C a)).derivative = _
  rw [Polynomial.derivative_comp]
  simp [borelTranslate]

private theorem polynomialConnectionSequence_borelTranslate (a : K)
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) :
    ∀ n i j, borelTranslate a (polynomialConnectionSequence T U n i j) =
      polynomialConnectionSequence (borelTranslate a T) (U.map (borelTranslate a)) n i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    simp only [polynomialConnectionSequence, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    intro i j
    rw [polynomialConnectionSequence, polynomialConnectionSequence]
    simp only [map_add, map_sub, map_mul, map_natCast, map_sum,
      ← borelTranslate_derivative, Matrix.map_apply, ih]

private theorem dividedPolynomialConnectionSequence_borelTranslate [CharZero K] (a : K)
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (n : ℕ) (i j : Fin r) :
    borelTranslate a (dividedPolynomialConnectionSequence T U n i j) =
      dividedPolynomialConnectionSequence (borelTranslate a T) (U.map (borelTranslate a)) n i j := by
  rw [dividedPolynomialConnectionSequence, dividedPolynomialConnectionSequence,
    map_mul, borelTranslate_C, polynomialConnectionSequence_borelTranslate]

variable [NumberField K]

omit [NumberField K] in
private theorem isIntegral_coeff_borelTranslate (a : K) (b d D : ℕ)
    (ha : IsIntegral ℤ ((b : K) * a)) (p : K[X]) (hD : p.natDegree ≤ D)
    (hp : ∀ l, IsIntegral ℤ ((d : K) * p.coeff l)) (l : ℕ) :
    IsIntegral ℤ ((b : K) ^ D * (d : K) * (borelTranslate a p).coeff l) := by
  classical
  let a' : 𝓞 K := ⟨(b : K) * a, ha⟩
  let Z : (𝓞 K)[X] := C (b : 𝓞 K) * X + C a'
  have hZ : Z.map (algebraMap (𝓞 K) K) = C (b : K) * (X + C a) := by
    change (C (b : 𝓞 K) * X + C a').map (algebraMap (𝓞 K) K) = _
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C,
      map_natCast, mul_add, ← C_mul]
    rfl
  have hPow (n : ℕ) : IsIntegral ℤ ((b : K) ^ n * ((X + C a) ^ n).coeff l) := by
    have h := NumberField.RingOfIntegers.isIntegral_coe ((Z ^ n).coeff l)
    rw [← Polynomial.coeff_map] at h
    rw [Polynomial.map_pow, hZ, mul_pow, ← C_pow, coeff_C_mul] at h
    exact h
  have hNat : IsIntegral ℤ (b : K) := by
    simpa only [map_natCast, Int.cast_natCast] using
      (isIntegral_algebraMap (R := ℤ) (A := K) (x := (b : ℤ)))
  have hSum : borelTranslate a p = ∑ n ∈ p.support, C (p.coeff n) * (X + C a) ^ n := by
    conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
    simp only [Polynomial.sum, map_sum, map_mul, map_pow, borelTranslate_C, borelTranslate_X]
  rw [hSum, finset_sum_coeff, Finset.mul_sum]
  apply IsIntegral.sum
  intro n hn
  have hnD := (Polynomial.le_natDegree_of_mem_supp n hn).trans hD
  have hPower : (b : K) ^ D = (b : K) ^ (D - n) * (b : K) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnD]
  rw [coeff_C_mul, hPower]
  convert ((hNat.pow (D - n)).mul (hp n)).mul (hPow n) using 1
  ring

set_option maxHeartbeats 1300000 in
/-- The selected companion's actual arithmetic clearing is stable under
translation by any element of its number field. Only a fixed exponential
factor is spent on denominators of the translating element. -/
theorem hasSubfactorialConnectionDenominators_borelTranslate (a : K)
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (h : HasSubfactorialConnectionDenominators T U) :
    HasSubfactorialConnectionDenominators (borelTranslate a T) (U.map (borelTranslate a)) := by
  let D := max T.natDegree (Finset.univ.sup (fun ij : Fin r × Fin r => (U ij.1 ij.2).natDegree))
  have hD₁ : T.natDegree ≤ D := le_max_left _ _
  have hD₂ (i j : Fin r) : (U i j).natDegree ≤ D :=
    (Finset.le_sup (f := fun ij : Fin r × Fin r => (U ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  obtain ⟨b, hb, hba⟩ := exists_positive_nat_integral_vector (fun _ : Fin 1 => a)
  intro ε hε
  obtain ⟨C₀, hC₀, hBound⟩ := h (ε / 2) (by positivity)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨C₁, hC₁, hExp⟩ := exists_exp_pow_le_factorial_rpow ((b : ℝ) ^ D)
    (ε / 2) (one_le_pow₀ hb₁) (by positivity)
  refine ⟨C₁ * C₀, one_le_mul_of_one_le_of_one_le hC₁ hC₀, fun s => ?_⟩
  obtain ⟨d, hd, hdb, hInt⟩ := hBound s
  refine ⟨b ^ (D * s) * d, mul_pos (pow_pos hb _) hd, ?_, ?_⟩
  · push_cast
    rw [pow_mul]
    calc
      _ ≤ (C₁ * (s.factorial : ℝ) ^ (ε / 2)) * (C₀ * (s.factorial : ℝ) ^ (ε / 2)) :=
        mul_le_mul (hExp s) hdb (by positivity) (by positivity)
      _ = C₁ * C₀ * (s.factorial : ℝ) ^ ε := by
        rw [show ε = ε / 2 + ε / 2 by ring, Real.rpow_add (by positivity)]
        ring
  · intro m hm i j l
    rw [Nat.cast_mul, Nat.cast_pow, ← dividedPolynomialConnectionSequence_borelTranslate]
    exact isIntegral_coeff_borelTranslate a b d (D * s) (hba 0) _
      ((natDegree_dividedPolynomialConnectionSequence_le T U D hD₁ hD₂ m i j).trans
        (Nat.mul_le_mul_left D hm)) (hInt m hm i j) l

end EValuesFactorization
