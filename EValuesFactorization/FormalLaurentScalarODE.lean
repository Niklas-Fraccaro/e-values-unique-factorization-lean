import EValuesFactorization.FormalEFunctionRealization
import LaurentOrdinaryDerivation
import IntegralRationalMatrixClearing
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Polynomial scalar ODEs from finite-dimensional formal differential spans. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries BigOperators Classical

variable {K : Type*} [Field K]

local notation "L" => LaurentSeries K
local notation "R" => RatFunc K

/-- A power series in a finite rational differential span satisfies a nonzero
polynomial scalar ordinary differential equation. -/
theorem exists_formalScalarODE_of_laurentDifferentialSpan (W : Submodule R L)
    [FiniteDimensional R W]
    (hW : ∀ x ∈ W, laurentOrdinaryDerivation x ∈ W)
    (f : PowerSeries K) (hf : ofPowerSeries ℤ K f ∈ W) :
    ∃ m : ℕ, ∃ p : Fin (m + 1) → Polynomial K, (∃ i, p i ≠ 0) ∧
      (∑ i, (p i : PowerSeries K) * (PowerSeries.derivative K)^[i.val] f) = 0 := by
  let m := Module.finrank R W
  let D : L → L := laurentOrdinaryDerivation
  have hIter (n : ℕ) : D^[n] (ofPowerSeries ℤ K f) ∈ W := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hW _ ih
  let v (i : Fin (m + 1)) : W := ⟨_, hIter i.val⟩
  have hDep : ¬ LinearIndependent R v := by
    intro hIndep
    have h := hIndep.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact Nat.not_succ_le_self m h
  obtain ⟨b, hb, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hDep
  obtain ⟨T, hT, P, hP⟩ := exists_polynomial_matrix_clearing K (m + 1) (fun i _ => b i)
  let p (i : Fin (m + 1)) := P i 0
  refine ⟨m, p, ⟨i₀, ?_⟩, ?_⟩
  · intro h0
    have he := hP i₀ 0
    change algebraMap (Polynomial K) R (p i₀) = algebraMap (Polynomial K) R T * b i₀ at he
    rw [h0, map_zero] at he
    exact mul_ne_zero (fun h => hT ((RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm))) hi₀
      he.symm
  · have hSum : (∑ i, b i • D^[i.val] (ofPowerSeries ℤ K f)) = 0 := by
      simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply, v] using
        congrArg (W.subtype : W →ₗ[R] L) hb
    have hP' (i : Fin (m + 1)) : ofPowerSeries ℤ K (p i : PowerSeries K) =
        (algebraMap (Polynomial K) R T : L) * (b i : L) := by
      rw [← RatFunc.coe_mul]
      exact (RatFunc.coe_coe (p i)).trans (congrArg ((↑) : R → L) (hP i 0))
    apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    rw [map_zero, map_sum]
    simp only [map_mul, hP', D, ← laurentOrdinaryDerivation_iterate_ofPowerSeries, mul_assoc,
      ← Finset.mul_sum]
    change (algebraMap (Polynomial K) R T : L) *
      (∑ i, b i • D^[i.val] (ofPowerSeries ℤ K f)) = 0
    rw [hSum, mul_zero]

/-- A finite rational differential span can be obtained from any finite family
whose differentiated entries already lie in their rational span. -/
theorem laurentOrdinaryDerivation_mem_span {ι : Type*}
    (y : ι → L) (hy : ∀ i, laurentOrdinaryDerivation (y i) ∈ Submodule.span R (Set.range y))
    {f : L} (hf : f ∈ Submodule.span R (Set.range y)) :
    laurentOrdinaryDerivation f ∈ Submodule.span R (Set.range y) := by
  let W := Submodule.span R (Set.range y)
  refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x z _ _ hx hz => ?_)
    (fun c x hx' hx => ?_) hf
  · obtain ⟨i, rfl⟩ := hx
    exact hy i
  · rw [map_add]
    exact W.add_mem hx hz
  · have hRat (c : R) : laurentOrdinaryDerivation (c : L) =
        (stage14_rationalOrdinaryDerivation c : R) := by
      have hPoly (p : Polynomial K) :
          laurentOrdinaryDerivation ((algebraMap (Polynomial K) R p : R) : L) =
            ((algebraMap (Polynomial K) R p.derivative : R) : L) := by
        change laurentOrdinaryDerivation ((p : R) : L) = ((p.derivative : R) : L)
        rw [← RatFunc.coe_coe p, laurentOrdinaryDerivation_ofPowerSeries, PowerSeries.derivative_coe]
        exact RatFunc.coe_coe p.derivative
      induction c using RatFunc.induction_on
      rename_i p q hq
      have hInv (c : R) : ((c⁻¹ : R) : L) = (c : L)⁻¹ :=
        map_inv₀ (RatFunc.coeAlgHom K) c
      simp only [RatFunc.coe_div, Derivation.leibniz_div, RatFunc.coe_mul, RatFunc.coe_sub,
        RatFunc.coe_pow, hInv, smul_eq_mul,
        stage14_rationalOrdinaryDerivation_polynomial, hPoly]
    change laurentOrdinaryDerivation ((c : L) * x) ∈ W
    rw [Derivation.leibniz, hRat, smul_eq_mul, smul_eq_mul, mul_comm x]
    exact W.add_mem (W.smul_mem c hx) (W.smul_mem (stage14_rationalOrdinaryDerivation c) hx')

/-- Map a polynomial ODE over the coefficient field to the factorial series
over the algebraic complex numbers. -/
theorem hasFormalFactorialODE_of_powerSeries {K : Type*} [Field K]
    (e : K →+* WideE.AlgebraicComplex) (f : PowerSeries K)
    (m : ℕ) (p : Fin (m + 1) → Polynomial K) (hp : ∃ i, p i ≠ 0)
    (h : (∑ i, (p i : PowerSeries K) * (PowerSeries.derivative K)^[i.val] f) = 0) :
    HasFormalFactorialODE (fun n => e ((n.factorial : K) * PowerSeries.coeff K n f)) := by
  let eC := (algebraicClosure ℚ ℂ).val.toRingHom.comp e
  have hSeries : PowerSeries.map eC f =
      factorialFormalSeries (fun n => e ((n.factorial : K) * PowerSeries.coeff K n f)) := by
    ext n
    rw [PowerSeries.coeff_map, factorialFormalSeries, PowerSeries.coeff_mk]
    change eC (PowerSeries.coeff K n f) =
      eC ((n.factorial : K) * PowerSeries.coeff K n f) / (n.factorial : ℂ)
    rw [map_mul, map_natCast, mul_comm]
    exact (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).symm
  have hIter (n : ℕ) : PowerSeries.map eC ((PowerSeries.derivative K)^[n] f) =
      (PowerSeries.derivative ℂ)^[n] (PowerSeries.map eC f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ordinaryBorel_map_derivative, ih]
  obtain ⟨i₀, hi₀⟩ := hp
  refine ⟨m, fun i => (p i).map e, ⟨i₀, ?_⟩, ?_⟩
  · exact fun hz => hi₀ ((Polynomial.map_injective e e.injective) (hz.trans (Polynomial.map_zero _).symm))
  · have hC := congrArg (PowerSeries.map eC) h
    simp only [map_sum, map_mul, map_zero, hIter, ← Polynomial.polynomial_map_coe] at hC
    change (∑ i, (((p i).map e).map (algebraicClosure ℚ ℂ).val.toRingHom : PowerSeries ℂ) *
      (PowerSeries.derivative ℂ)^[i.val]
        (factorialFormalSeries (fun n => e ((n.factorial : K) * PowerSeries.coeff K n f)))) = 0
    rw [← hSeries]
    simpa only [eC, Polynomial.map_map] using hC

end EValuesFactorization
