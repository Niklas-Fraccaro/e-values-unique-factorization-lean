import EValuesFactorization.FourierRamifiedForwardPrefixes
import EValuesFactorization.RationalFourierLaurentBasis
import EValuesFactorization.RationalFourierSourceFrame

/-! Forward prefix arithmetic for the actual Laurent prefactor in the Fourier quotient basis. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "L" => K⸨X⸩
local notation "P" => L[X]

/-- In the actual Laurent-supported rational basis, factorial-normalized
prefixes of the chosen source rows give common denominators for the entire
ramified Laurent Fourier prefactor. -/
theorem exists_rationalFourierLaurentBasis_forward_prefix_multiplier
    (A : Matrix ι ι (LaurentPolynomial K)) (basis : Basis ι F (RationalFourierSpace A))
    (w : Matrix ι ι (LaurentPolynomial K))
    (hw : ∀ i, basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap (w i)))
    (q : ℕ) (hq : q ≠ 0) (m : ι → ℤ) (a : ι → ℚ) (ha : ∀ j (z : ℤ), (a j : K) ≠ (z : K))
    (p : Matrix ι ι P) (V : Matrix ι ι L)
    (hEntry : ∀ (i j : ι) (v : ι → LaurentPolynomial K) (f : P),
      basis i = (LinearMap.range (rationalFourierRelation A)).mkQ (rationalLaurentVectorMap v) →
      logPolynomialToCoefficientSeries f =
        fourierLogBlockEquiv (a j : K) (ha j)
          (logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) v) →
      V i j = single (m j) (1 : K) * stage38_laurentRamification q hq (f.coeff 0)) :
    let s (i j : ι) := logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
    ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ c : ℕ, (∀ n ≤ N + r, ∀ (i j : ι) (k : ℕ),
        IsIntegral ℤ ((c : K) * ((n.factorial : K) * ((s i j).coeff n).coeff k))) →
      ∀ (i j : ι) (z : ℤ), z ≤ (N : ℤ) → IsIntegral ℤ ((D : K) * (c : K) * (V i j).coeff z) := by
  let s (i j : ι) := logLaurentRowFunctional (fun l => logPolynomialToCoefficientSeries (p l j)) (w i)
  let r := (Finset.univ : Finset ι).sup fun j => (m j).natAbs
  have hr (j : ι) : (m j).natAbs ≤ r := Finset.le_sup (f := fun j => (m j).natAbs) (Finset.mem_univ j)
  have hLocal (ij : ι × ι) : ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ c : ℕ, (∀ n ≤ N + r, ∀ k : ℕ,
        IsIntegral ℤ ((c : K) * ((n.factorial : K) * ((s ij.1 ij.2).coeff n).coeff k))) →
      ∀ z : ℤ, z ≤ (N : ℤ) → IsIntegral ℤ ((D : K) * (c : K) * (V ij.1 ij.2).coeff z) := by
    obtain ⟨d, hd⟩ := logLaurentRowFunctional_has_bounded_degree (fun l => p l ij.2) (w ij.1)
    let u := fourierLogBlockEquiv (a ij.2 : K) (ha ij.2) (s ij.1 ij.2)
    have hUniform : HasUniformLogBound u (d + 1) := by
      intro n k hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((fourierLogBlockEquiv_degree_bound _ _ _ d hd n).trans_lt (by omega))
    let f := finiteLogLaurentTranspose (d + 1) u
    have hf : logPolynomialToCoefficientSeries f = u :=
      logPolynomialToCoefficientSeries_finiteLogLaurentTranspose (d + 1) u hUniform
    have hZero : f.coeff 0 = u.map (Polynomial.lcoeff K 0) := by
      rw [show f = finiteLogLaurentTranspose (d + 1) u by rfl, finiteLogLaurentTranspose_coeff,
        if_pos (Nat.succ_pos d)]
    have hV := hEntry ij.1 ij.2 (w ij.1) f (hw ij.1) hf
    rw [hZero] at hV
    obtain ⟨B, hB, hPrefix⟩ := exists_ramified_fourierLogBlockEquiv_forward_prefix_multiplier
      q hq (m ij.2) (a ij.2) (ha ij.2) (s ij.1 ij.2) d (fun n => hd n)
    refine ⟨B, hB, fun N => ?_⟩
    obtain ⟨D, hD, hSize, hInt⟩ := hPrefix N
    refine ⟨D, hD, hSize, fun c hSource z hz => ?_⟩
    rw [hV]
    exact hInt c (fun n hn k _ => hSource n (hn.trans (Nat.add_le_add_left (hr ij.2) N)) k) z hz
  choose B hB hPrefix using hLocal
  have hBprod : 1 ≤ ∏ ij : ι × ι, B ij := by
    calc
      1 = ∏ _ : ι × ι, (1 : ℝ) := by simp
      _ ≤ ∏ ij : ι × ι, B ij :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun ij _ => hB ij)
  refine ⟨∏ ij : ι × ι, B ij, r, hBprod, fun N => ?_⟩
  choose D hD hSize hCoeff using fun ij => hPrefix ij N
  refine ⟨∏ ij : ι × ι, D ij, Finset.prod_pos (fun ij _ => hD ij), ?_, ?_⟩
  · rw [Nat.cast_prod, ← Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun ij _ => hSize ij)
  · intro c hSource i j z hz
    have hDiv : D (i, j) ∣ ∏ ij : ι × ι, D ij := Finset.dvd_prod_of_mem D (Finset.mem_univ (i, j))
    obtain ⟨E, hE⟩ := hDiv
    have h := hCoeff (i, j) c (fun n hn k => hSource n hn i j k) z hz
    convert (ordinaryJet_natCast_integral (K := K) E).mul h using 1
    rw [hE, Nat.cast_mul]
    ring

end EValuesFactorization
