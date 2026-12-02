import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The cyclic vector argument for a finite differential connection. -/

noncomputable section

open Polynomial Matrix

namespace EValuesFactorization

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

/-- The action of the differential connection on row vectors. -/
def differentialConnectionRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (v : Fin d → F) : Fin d → F := fun j => D (v j) + (v ᵥ* A) j

/-- Successive derivatives of a row under the given differential connection. -/
def differentialCyclicGaugeMatrix (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (v : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  fun i j => (differentialConnectionRow D A)^[i.val] v j

private def derivationCoefficients (D : Derivation k F F) (P : F[X]) : F[X] :=
  PolynomialModule.equivPolynomial (D.mapCoeffs P)

private def polynomialConnectionRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F) :
    (Fin d → F[X]) →+ (Fin d → F[X]) where
  toFun u j := derivationCoefficients D (u j) + (u j).derivative + (u ᵥ* A.map Polynomial.C) j
  map_zero' := by funext j; simp [derivationCoefficients]
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, derivationCoefficients, map_add, Matrix.add_vecMul]
    abel

private theorem coeff_polynomialConnectionRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (u : Fin d → F[X]) (m : ℕ) (j : Fin d) :
    ((polynomialConnectionRow D A) u j).coeff m =
      (u j).coeff (m + 1) * (m + 1) + differentialConnectionRow D A (fun k => (u k).coeff m) j := by
  change (derivationCoefficients D (u j) + (u j).derivative + (u ᵥ* A.map Polynomial.C) j).coeff m = _
  rw [coeff_add, coeff_add, coeff_derivative]
  simp only [differentialConnectionRow, Matrix.vecMul, dotProduct, Matrix.map_apply, finset_sum_coeff, coeff_mul_C]
  change D ((u j).coeff m) + _ + _ = _
  abel

private theorem differentialConnectionRow_zero (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F) :
    differentialConnectionRow D A 0 = 0 := by
  funext j
  simp [differentialConnectionRow]

variable [CharZero F]


private theorem coeff_iterate_normalizedMonomial (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (n l : ℕ) (u : Fin d → F) (m : ℕ) (j : Fin d) (hm : m + l ≤ n) :
    (((polynomialConnectionRow D A)^[l] (fun k => monomial n (u k / (n.factorial : F)))) j).coeff m =
      if m + l = n then u j / (m.factorial : F) else 0 := by
  induction l generalizing m j with
  | zero =>
    simp only [Function.iterate_zero_apply, add_zero, coeff_monomial]
    by_cases h : m = n
    · subst n; simp
    · simp [h, Ne.symm h]
  | succ l ih =>
    rw [Function.iterate_succ_apply', coeff_polynomialConnectionRow]
    have hLow (k : Fin d) :
        (((polynomialConnectionRow D A)^[l] (fun k => monomial n (u k / (n.factorial : F)))) k).coeff m = 0 := by
      rw [ih m k (by omega), if_neg (by omega)]
    rw [show (fun k => (((polynomialConnectionRow D A)^[l]
      (fun k => monomial n (u k / (n.factorial : F)))) k).coeff m) = (0 : Fin d → F) from
      funext hLow, differentialConnectionRow_zero, Pi.zero_apply, add_zero]
    rw [ih (m + 1) j (by omega)]
    by_cases he : m + (l + 1) = n
    · rw [if_pos he, if_pos (by omega : m + 1 + l = n)]
      have hF : (m.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hM : ((m : F) + 1) ≠ 0 := by
        simpa only [Nat.cast_succ] using (Nat.cast_ne_zero.mpr m.succ_ne_zero : (m.succ : F) ≠ 0)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp [hF, hM]
      exact mul_assoc _ _ _
    · rw [if_neg he, if_neg (by omega : m + 1 + l ≠ n), zero_mul]

private def cyclicPolynomialRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F) :
    ℕ → Fin d → F[X]
  | 0 => 0
  | n + 1 => fun j =>
    cyclicPolynomialRow D A n j + monomial n
      (((if (j : ℕ) = n then 1 else 0) -
        (((polynomialConnectionRow D A)^[n] (cyclicPolynomialRow D A n)) j).coeff 0) / (n.factorial : F))

private theorem coeff_iterate_cyclicPolynomialRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (n i : ℕ) (hi : i < n) (j : Fin d) :
    (((polynomialConnectionRow D A)^[i] (cyclicPolynomialRow D A n)) j).coeff 0 =
      if (j : ℕ) = i then 1 else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    let c (k : Fin d) : F := (if (k : ℕ) = n then 1 else 0) -
      (((polynomialConnectionRow D A)^[n] (cyclicPolynomialRow D A n)) k).coeff 0
    have hSplit : cyclicPolynomialRow D A (n + 1) = cyclicPolynomialRow D A n +
        (fun k => monomial n (c k / (n.factorial : F))) := rfl
    rw [hSplit, iterate_map_add, Pi.add_apply, coeff_add,
      coeff_iterate_normalizedMonomial D A n i c 0 j (by omega), zero_add]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [if_neg hlt.ne, add_zero]
      exact ih hlt
    · simp [c, add_sub_cancel]

omit [CharZero F] in
private theorem eval_polynomialConnectionRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (u : Fin d → F[X]) (t : F) (ht : D t = 1) (j : Fin d) :
    ((polynomialConnectionRow D A) u j).eval t =
      differentialConnectionRow D A (fun k => (u k).eval t) j := by
  have hEval (q : PolynomialModule F F) :
      (PolynomialModule.equivPolynomial q).eval t = PolynomialModule.eval t q := by
    rw [← Polynomial.coe_aeval_eq_eval, PolynomialModule.aeval_equivPolynomial, PolynomialModule.eval_map']
    rfl
  have h := D.apply_eval_eq t (u j)
  rw [ht, smul_eq_mul, mul_one, ← hEval] at h
  change (derivationCoefficients D (u j) + (u j).derivative + (u ᵥ* A.map Polynomial.C) j).eval t = _
  rw [eval_add, eval_add, derivationCoefficients, ← h]
  simp [differentialConnectionRow, Matrix.vecMul, dotProduct, eval_finset_sum]

omit [CharZero F] in
private theorem eval_iterate_polynomialConnectionRow (D : Derivation k F F) (A : Matrix (Fin d) (Fin d) F)
    (u : Fin d → F[X]) (t : F) (ht : D t = 1)
    (n : ℕ) (j : Fin d) :
    (((polynomialConnectionRow D A)^[n] u) j).eval t =
      (differentialConnectionRow D A)^[n] (fun k => (u k).eval t) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eval_polynomialConnectionRow D A _ t ht]
    rw [funext ih]

/-- A differential connection over a field of characteristic zero admits a cyclic
row if the constant field is infinite and an element has derivative one. -/
theorem exists_isUnit_differentialCyclicGaugeMatrix [Infinite k] (D : Derivation k F F)
    (t₀ : F) (ht₀ : D t₀ = 1) (A : Matrix (Fin d) (Fin d) F) :
    ∃ v, IsUnit (differentialCyclicGaugeMatrix D A v) := by
  classical
  let u := cyclicPolynomialRow D A d
  let M : Matrix (Fin d) (Fin d) F[X] := fun i j => (polynomialConnectionRow D A)^[i.val] u j
  have hZero : (evalRingHom 0).mapMatrix M = 1 := by
    ext i j : 1
    change (M i j).eval 0 = _
    rw [← coeff_zero_eq_eval_zero]
    change (((polynomialConnectionRow D A)^[i.val] (cyclicPolynomialRow D A d)) j).coeff 0 = _
    rw [coeff_iterate_cyclicPolynomialRow D A d i.val i.isLt j, Matrix.one_apply]
    have h : (j : ℕ) = (i : ℕ) ↔ i = j := by
      exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    simp only [h]
  have hP : M.det ≠ 0 := by
    intro he
    have h := (evalRingHom (0 : F)).map_det M
    rw [he, map_zero, hZero, Matrix.det_one] at h
    exact zero_ne_one h
  let t (a : k) := t₀ - algebraMap k F a
  have ht (a : k) : D (t a) = 1 := by
    change D (t₀ - algebraMap k F a) = 1
    rw [map_sub, Derivation.map_algebraMap, sub_zero, ht₀]
  have htInj : Function.Injective t := by
    intro a b hab
    simp only [t, sub_eq_add_neg] at hab
    exact (algebraMap k F).injective (neg_injective (add_left_cancel hab))
  have hExists : ∃ a : k, M.det.eval (t a) ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have hInf : (Set.range t).Infinite := Set.infinite_range_of_injective htInj
    apply hInf
    apply (M.det.roots.toFinset.finite_toSet).subset
    rintro _ ⟨a, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (not_ne_iff.mp fun he => hn ⟨a, he⟩))
  obtain ⟨a, ha⟩ := hExists
  let v (k : Fin d) := (u k).eval (t a)
  have hEval : (evalRingHom (t a)).mapMatrix M = differentialCyclicGaugeMatrix D A v := by
    ext i j : 1
    change ((polynomialConnectionRow D A)^[i.val] u j).eval (t a) = _
    exact eval_iterate_polynomialConnectionRow D A u (t a) (ht a) i.val j
  refine ⟨v, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  rw [← hEval, ← RingHom.map_det]
  exact ha

end EValuesFactorization
