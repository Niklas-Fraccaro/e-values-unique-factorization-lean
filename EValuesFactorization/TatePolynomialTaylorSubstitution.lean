import EValuesFactorization.TateDiskUnits
import EValuesFactorization.TateDiskTaylor
import EValuesFactorization.TateNearPowerSubstitution
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Trunc

/-! Compatibility of analytic polynomial pullback with formal substitution. -/

noncomputable section

open Polynomial
open scoped NNReal PowerSeries

namespace EValuesFactorization

section Formal

variable {K : Type*} [Field K]

private theorem formalPolynomial_hasSubst (P : K[X]) (hP : P.coeff 0 = 0) :
    MvPowerSeries.HasSubst (fun _ : Unit => (P : K⟦X⟧)) := by
  constructor
  · intro j
    change IsNilpotent (PowerSeries.constantCoeff K (P : K⟦X⟧))
    rw [Polynomial.constantCoeff_coe, hP]
    exact IsNilpotent.zero
  · intro d
    exact Set.toFinite _

/-- Formal substitution by a polynomial with zero constant coefficient. -/
def formalPolynomialSubstitution (P : K[X]) (hP : P.coeff 0 = 0) :
    K⟦X⟧ →ₐ[K] K⟦X⟧ :=
  MvPowerSeries.substAlgHom (formalPolynomial_hasSubst P hP)

@[simp] theorem formalPolynomialSubstitution_X (P : K[X]) (hP : P.coeff 0 = 0) :
    formalPolynomialSubstitution P hP PowerSeries.X = (P : K⟦X⟧) :=
  MvPowerSeries.substAlgHom_X _ ()

@[simp] theorem constantCoeff_formalPolynomialSubstitution (P : K[X]) (hP : P.coeff 0 = 0)
    (f : K⟦X⟧) :
    PowerSeries.constantCoeff K (formalPolynomialSubstitution P hP f) = PowerSeries.constantCoeff K f := by
  let c := PowerSeries.constantCoeff K f
  let φ := formalPolynomialSubstitution P hP
  have hdiv : (PowerSeries.X : K⟦X⟧) ∣ f - PowerSeries.C K c := PowerSeries.X_dvd_iff.mpr (by simp [c])
  obtain ⟨g, hg⟩ := hdiv
  have h := congrArg (fun F => PowerSeries.constantCoeff K (φ F)) hg
  change PowerSeries.constantCoeff K (φ (f - PowerSeries.C K c)) =
    PowerSeries.constantCoeff K (φ (PowerSeries.X * g)) at h
  have hC : φ (PowerSeries.C K c) = PowerSeries.C K c := φ.commutes c
  rw [map_sub, hC, map_sub, PowerSeries.constantCoeff_C, map_mul, map_mul,
    show φ PowerSeries.X = (P : K⟦X⟧) from formalPolynomialSubstitution_X P hP,
    Polynomial.constantCoeff_coe, hP, zero_mul] at h
  exact sub_eq_zero.mp h

@[simp] theorem formalPolynomialSubstitution_coe (P Q : K[X]) (hP : P.coeff 0 = 0) :
    formalPolynomialSubstitution P hP (Q : K⟦X⟧) = (Q.comp P : K[X]) := by
  let e : K[X] →ₐ[K] K⟦X⟧ := Polynomial.coeToPowerSeries.algHom K
  have he (f : K[X]) : e f = (f : K⟦X⟧) := by
    simp [e, Polynomial.coeToPowerSeries.algHom_apply]
  have h : (formalPolynomialSubstitution P hP).comp e = e.comp (Polynomial.aeval P) := by
    apply Polynomial.algHom_ext
    simp [AlgHom.comp_apply, he, formalPolynomialSubstitution_X]
  have hQ := DFunLike.congr_fun h Q
  change formalPolynomialSubstitution P hP (e Q) = e (Polynomial.aeval P Q) at hQ
  rw [he, he] at hQ
  exact hQ

/-- If the substituted parameter is nonzero, formal substitution is injective. -/
theorem formalPolynomialSubstitution_injective (P : K[X]) (h₀ : P.coeff 0 = 0) (hP : P ≠ 0) :
    Function.Injective (formalPolynomialSubstitution P h₀) := by
  let φ := formalPolynomialSubstitution P h₀
  have hZero (f : K⟦X⟧) (hf : φ f = 0) : f = 0 := by
    by_contra hNe
    let g := PowerSeries.divXPowOrder f
    have hg : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hNe))
    have hFact : PowerSeries.X ^ f.order.toNat * g = f := PowerSeries.X_pow_order_mul_divXPowOrder
    have hPX : φ PowerSeries.X ≠ 0 := by
      change formalPolynomialSubstitution P h₀ PowerSeries.X ≠ 0
      rw [formalPolynomialSubstitution_X]
      exact fun hz => hP (Polynomial.coe_eq_zero_iff.mp hz)
    rw [← hFact, map_mul, map_pow] at hf
    exact (mul_ne_zero (pow_ne_zero _ hPX) (hg.map φ).ne_zero) hf
  intro a b hab
  apply sub_eq_zero.mp (hZero (a - b) ?_)
  rw [map_sub, hab, sub_self]

end Formal

namespace TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {r : ℝ≥0} [Fact (0 < r)]

theorem taylor_coordinate :
    taylor r (coordinate (K := K) r) = PowerSeries.X :=
  (taylor_coe r (show GaussPolynomial K r from Polynomial.X)).trans Polynomial.coe_X

/-- A zero Taylor prefix gives divisibility by the same power of the
analytic coordinate. -/
theorem coordinate_pow_dvd_of_taylorCoeff_zero (n : ℕ) (a : TateDisk K r)
    (ha : ∀ i < n, PowerSeries.coeff K i (taylor r a) = 0) : coordinate r ^ n ∣ a := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact one_dvd a
  | succ n ih =>
    have h₀ : evalAtZero r a = 0 := by
      rw [← constantCoeff_taylor, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact ha 0 n.succ_pos
    obtain ⟨b, hb⟩ := (coordinate_dvd_iff_evalAtZero r a).mpr h₀
    have hB (i : ℕ) (hi : i < n) : PowerSeries.coeff K i (taylor r b) = 0 := by
      rw [← PowerSeries.coeff_succ_X_mul, ← taylor_coordinate (K := K) (r := r),
        ← map_mul, ← hb]
      exact ha (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨c, hc⟩ := ih b hB
    refine ⟨c, ?_⟩
    rw [hb, hc, pow_succ', mul_assoc]

variable {m : ℕ} [Fact (0 < r ^ m)]

set_option maxHeartbeats 1300000 in
/-- The Taylor series of the analytic pullback agrees with formal
substitution. Each coefficient can be checked on a finite truncation. -/
theorem taylor_nearPowerSubstitution (P : K[X]) (hm : 0 < m)
    (hP : gaussNNNorm r P = r ^ m) (hClose : gaussNNNorm r (P - X ^ m) < r ^ m)
    (h₀ : P.coeff 0 = 0) (a : TateDisk K (r ^ m)) :
    taylor r (nearPowerSubstitution P hm hP hClose a) =
      formalPolynomialSubstitution P h₀ (taylor (r ^ m) a) := by
  let F := nearPowerSubstitution P hm hP hClose
  let ψ := (taylor r).comp F
  let τ := taylor (K := K) (r ^ m)
  let χ := formalPolynomialSubstitution P h₀
  have hP₀ : PowerSeries.X ∣ (P : K⟦X⟧) := by
    rw [← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.X_pow_dvd_iff]
    intro i hi
    have h : i = 0 := Nat.lt_one_iff.mp hi
    simpa only [h, Polynomial.coeff_coe] using h₀
  have hΨPoly (Q : GaussPolynomial K (r ^ m)) :
      ψ (Q : TateDisk K (r ^ m)) = χ (τ (Q : TateDisk K (r ^ m))) := by
    change taylor r (nearPowerSubstitution P hm hP hClose (Q : TateDisk K (r ^ m))) =
      formalPolynomialSubstitution P h₀ (taylor (r ^ m) (Q : TateDisk K (r ^ m)))
    rw [nearPowerSubstitution_coe, taylor_coe, taylor_coe, formalPolynomialSubstitution_coe]
  have hΨX : ψ (coordinate (K := K) (r ^ m)) = (P : K⟦X⟧) := by
    have h := hΨPoly (show GaussPolynomial K (r ^ m) from Polynomial.X)
    change ψ (coordinate (K := K) (r ^ m)) =
      χ (τ (coordinate (K := K) (r ^ m))) at h
    rw [h, taylor_coordinate (K := K) (r := r ^ m), formalPolynomialSubstitution_X]
  apply PowerSeries.ext
  intro n
  let Q : GaussPolynomial K (r ^ m) := PowerSeries.trunc (n + 1) (τ a)
  let b : TateDisk K (r ^ m) := Q
  have hTrunc (j : ℕ) (hj : j < n + 1) : PowerSeries.coeff K j (τ (a - b)) = 0 := by
    rw [map_sub, map_sub]
    change PowerSeries.coeff K j (τ a) -
      PowerSeries.coeff K j (taylor (r ^ m) (Q : TateDisk K (r ^ m))) = 0
    rw [taylor_coe, Polynomial.coeff_coe]
    change PowerSeries.coeff K j (τ a) - (PowerSeries.trunc (n + 1) (τ a)).coeff j = 0
    rw [PowerSeries.coeff_trunc, if_pos hj, sub_self]
  obtain ⟨c, hc⟩ := coordinate_pow_dvd_of_taylorCoeff_zero (n + 1) (a - b) hTrunc
  have hKill (w : K⟦X⟧) : PowerSeries.coeff K n ((P : K⟦X⟧) ^ (n + 1) * w) = 0 := by
    have hDvd : (PowerSeries.X : K⟦X⟧) ^ (n + 1) ∣ (P : K⟦X⟧) ^ (n + 1) * w :=
      (pow_dvd_pow_of_dvd hP₀ _).trans (dvd_mul_right _ _)
    exact PowerSeries.X_pow_dvd_iff.mp hDvd n (Nat.lt_succ_self n)
  have hA : PowerSeries.coeff K n (ψ a) = PowerSeries.coeff K n (ψ b) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, hc, map_mul, map_pow, hΨX]
    exact hKill _
  have hB : PowerSeries.coeff K n (χ (τ a)) = PowerSeries.coeff K n (χ (τ b)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, ← map_sub, hc, map_mul, map_pow,
      taylor_coordinate (K := K) (r := r ^ m), map_mul, map_pow,
      formalPolynomialSubstitution_X]
    exact hKill _
  exact hA.trans ((congrArg (PowerSeries.coeff K n) (hΨPoly Q)).trans hB.symm)

end TateDisk
end EValuesFactorization
