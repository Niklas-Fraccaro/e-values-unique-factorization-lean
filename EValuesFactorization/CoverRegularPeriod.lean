import EValuesFactorization.CoverRegularMultiplier
import Mathlib.GroupTheory.OrderOfElement

/-! Repeated whole blocks of a cyclic lift multiply by powers of the same kernel point. -/

noncomputable section

namespace EValuesFactorization

open WideE

universe u

variable {k H A : Type u} [Field k] [CommRing H] [CommRing A] [Algebra k A] [HopfAlgebra k H]

/-- When a whole block fixes the initial regular multiplier and the group
action, the multiplier of repeated blocks is the corresponding power. -/
theorem coverRegularMultiplier_block_power
    (ρ : A ≃ₐ[k] A) (θ : H →ₐc[k] H) (σ : H →ₐ[k] A)
    {m : ℕ} (hρ : (ρ ^ m).toAlgHom.comp σ = σ)
    (hθ : ∀ p : H →ₐ[k] A, (hopfPointPrecompose θ)^[m] p = p)
    (e : ℕ) :
    letI : Group (H →ₐ[k] A) := hopfPointGroup
    coverRegularMultiplier ρ θ σ (m * e) = (coverRegularMultiplier ρ θ σ m) ^ e := by
  letI : Group (H →ₐ[k] A) := hopfPointGroup
  let τ : (H →ₐ[k] A) →* (H →ₐ[k] A) := hopfPointPrecompose θ
  let M := coverRegularMultiplier ρ θ σ
  have hStep (n : ℕ) : M (n + 1) = ((ρ ^ n).toAlgHom.comp σ) * τ (M n) := rfl
  have hPower (r : ℕ) : (ρ ^ (m * r)).toAlgHom.comp σ = σ := by
    induction r with
    | zero => rfl
    | succ r hr =>
        apply AlgHom.ext
        intro x
        change (ρ ^ (m * (r + 1))) (σ x) = σ x
        rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply,
          show (ρ ^ m) (σ x) = σ x from AlgHom.congr_fun hρ x]
        exact AlgHom.congr_fun hr x
  have hShift (r s : ℕ) (hr : (ρ ^ r).toAlgHom.comp σ = σ) : M (r + s) = M s * τ^[s] (M r) := by
    induction s with
    | zero =>
        change M r = 1 * M r
        rw [one_mul]
    | succ s hs =>
        have hCoeff : (ρ ^ (r + s)).toAlgHom.comp σ = (ρ ^ s).toAlgHom.comp σ := by
          apply AlgHom.ext
          intro x
          change (ρ ^ (r + s)) (σ x) = (ρ ^ s) (σ x)
          rw [add_comm r s, pow_add, AlgEquiv.mul_apply,
            show (ρ ^ r) (σ x) = σ x from AlgHom.congr_fun hr x]
        rw [Nat.add_succ, hStep, hs, map_mul, hCoeff, hStep, Function.iterate_succ_apply', mul_assoc]
  change M (m * e) = M m ^ e
  induction e with
  | zero => rfl
  | succ e he =>
      rw [Nat.mul_succ, hShift (m * e) m (hPower e)]
      change M m * (hopfPointPrecompose θ)^[m] (M (m * e)) = M m ^ (e + 1)
      rw [hθ, he, pow_succ']

variable {Q : Type u} [CommRing Q] [HopfAlgebra k Q]

/-- A point in the kernel of an étale central morphism has finite order. -/
theorem exists_positive_coverKernelPoint_pow_eq_one [IsAlgClosed k]
    (j : Q →ₐc[k] H)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra; Algebra.Etale Q H)
    (z : H →ₐ[k] k) (hz : hopfPointPrecompose j z = hopfPointOne) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    ∃ e : ℕ, 0 < e ∧ z ^ e = 1 := by
  let J := hopfKernelIdeal j
  let K := H ⧸ J
  let hJ := hopfKernelIdeal_isHopf j
  letI : HopfAlgebra k K := hJ.quotientHopf
  let π := hJ.quotientBialgHom
  letI : Algebra.Etale k K := coverKernel_etale_of_etale j hEtale
  letI : Finite (K →ₐ[k] k) := finite_etalePoints
  letI : Group (K →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k J
  have hKer : RingHom.ker (π : H →ₐ[k] K).toRingHom = J := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨a, ha⟩ := exists_hopfPoint_in_kernel_of_trivial_image j π hπ hKer z hz
  refine ⟨Nat.card (K →ₐ[k] k), Nat.card_pos, ?_⟩
  rw [← ha, ← map_pow, pow_card_eq_one', map_one]

end EValuesFactorization
