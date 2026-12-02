import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NoncommRing

/-! Polynomial unit gauges eliminate off-diagonal entries through a prescribed jet. -/

noncomputable section

open Polynomial
open scoped PowerSeries

namespace EValuesFactorization

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem stdBasisMatrix_mul_entry (i j k l : ι) (a : R) (W : Matrix ι ι R) :
    (Matrix.stdBasisMatrix i j a * W) k l = if i = k then a * W j l else 0 := by
  by_cases hik : i = k
  · subst k
    simp only [Matrix.mul_apply, Matrix.stdBasisMatrix, Matrix.of_apply, true_and, true_implies,
      if_pos, ite_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  · simp [Matrix.mul_apply, Matrix.stdBasisMatrix, hik]

private def offDiagonalJetUnit (i j : ι) (hij : i ≠ j) (a : R) : (Matrix ι ι R)ˣ := by
  let e := Matrix.stdBasisMatrix i j a
  have he : e * e = 0 := by
    ext k l : 1
    rw [Matrix.zero_apply, stdBasisMatrix_mul_entry]
    simp [e, Matrix.stdBasisMatrix, hij]
  exact ⟨1 - e, 1 + e,
    by simp only [sub_mul, mul_add, mul_one, one_mul, he, sub_zero, sub_add_cancel],
    by simp only [mul_sub, add_mul, one_mul, mul_one, he, add_zero, add_sub_cancel_right]⟩

variable {K : Type*} [Field K]

private theorem coeff_offDiagonalJetUnit_mul
    (Y : Matrix ι ι K⟦X⟧) (hY : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    {n m : ℕ} (hmn : m ≤ n) (i j k l : ι) (hij : i ≠ j) (a : K) :
    let U := offDiagonalJetUnit i j hij (Polynomial.C a * Polynomial.X ^ n)
    PowerSeries.coeff K m
      ((Polynomial.coeToPowerSeries.ringHom.mapMatrix (U : Matrix ι ι K[X]) * Y) k l) =
        PowerSeries.coeff K m (Y k l) - if m = n ∧ i = k ∧ j = l then a else 0 := by
  let f := (Polynomial.coeToPowerSeries.ringHom : K[X] →+* K⟦X⟧)
  let A := Matrix.stdBasisMatrix i j (Polynomial.C a * (Polynomial.X : K[X]) ^ n)
  change PowerSeries.coeff K m (((f.mapMatrix (1 - A) : Matrix ι ι K⟦X⟧) * Y) k l) = _
  have hMon : f (Polynomial.C a * Polynomial.X ^ n) = PowerSeries.C K a * PowerSeries.X ^ n := by
    rw [map_mul, map_pow]
    rw [show f (Polynomial.C a) = PowerSeries.C K a from Polynomial.coe_C a,
      show f Polynomial.X = PowerSeries.X from Polynomial.coe_X]
  have hA : f.mapMatrix A = Matrix.stdBasisMatrix i j (PowerSeries.C K a * PowerSeries.X ^ n) := by
    change (Matrix.stdBasisMatrix i j _).map f = _
    rw [Matrix.map_stdBasisMatrix, hMon]
  have hConst (u v : ι) : PowerSeries.coeff K 0 (Y u v) = if u = v then 1 else 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix ι ι K => M u v) hY
  rw [map_sub, map_one, sub_mul, one_mul, Matrix.sub_apply, map_sub, hA, stdBasisMatrix_mul_entry]
  by_cases hik : i = k
  · simp only [hik, if_true, true_and, and_true]
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rcases lt_or_eq_of_le hmn with h | rfl
    · simp [h.ne, not_le_of_gt h]
    · simp [hConst, mul_ite]
  · simp [hik]

private theorem evalZero_offDiagonalJetUnit {n : ℕ} (hn : 0 < n) (i j : ι) (hij : i ≠ j) (a : K) :
    (Polynomial.evalRingHom (0 : K)).mapMatrix
      (offDiagonalJetUnit i j hij (Polynomial.C a * Polynomial.X ^ n) : Matrix ι ι K[X]) = 1 := by
  change (Polynomial.evalRingHom (0 : K)).mapMatrix
    (1 - Matrix.stdBasisMatrix i j (Polynomial.C a * Polynomial.X ^ n)) = 1
  rw [map_sub, map_one]
  change 1 - (Matrix.stdBasisMatrix i j _).map (Polynomial.evalRingHom (0 : K)) = 1
  rw [Matrix.map_stdBasisMatrix]
  simp [zero_pow hn.ne']

/-- Every normalized formal reduction has a globally invertible polynomial
gauge that makes the reduction diagonal to any prescribed finite order. -/
theorem exists_polynomialUnit_offDiagonalJet_eq_zero
    (Y : Matrix ι ι K⟦X⟧) (hY : (PowerSeries.constantCoeff K).mapMatrix Y = 1) (N : ℕ) :
    ∃ U : (Matrix ι ι K[X])ˣ,
      (Polynomial.evalRingHom (0 : K)).mapMatrix (U : Matrix ι ι K[X]) = 1 ∧
      ∀ i j : ι, i ≠ j → ∀ n ≤ N, PowerSeries.coeff K n
        ((Polynomial.coeToPowerSeries.ringHom.mapMatrix (U : Matrix ι ι K[X]) * Y) i j) = 0 := by
  let f := (Polynomial.coeToPowerSeries.ringHom : K[X] →+* K⟦X⟧)
  let e := Polynomial.evalRingHom (0 : K)
  have hZero (U : Matrix ι ι K[X]) (hU : e.mapMatrix U = 1) :
      (PowerSeries.constantCoeff K).mapMatrix (f.mapMatrix U * Y) = 1 := by
    rw [map_mul, hY, mul_one, ← hU]
    ext i j : 1
    change PowerSeries.constantCoeff K (↑(U i j) : K⟦X⟧) = Polynomial.eval 0 (U i j)
    exact (Polynomial.constantCoeff_coe (U i j)).trans (Polynomial.coeff_zero_eq_eval_zero (U i j))
  induction N with
  | zero =>
      refine ⟨1, map_one _, fun i j hij n hn => ?_⟩
      have hn₀ := Nat.eq_zero_of_le_zero hn
      subst n
      simp only [Units.val_one, map_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (congrArg (fun M : Matrix ι ι K => M i j) hY).trans (Matrix.one_apply_ne hij)
  | succ N ih =>
      let n := N + 1
      obtain ⟨U, hU, hLower⟩ := ih
      have hStep (S : Finset (ι × ι)) :
          ∃ V : (Matrix ι ι K[X])ˣ, e.mapMatrix (V : Matrix ι ι K[X]) = 1 ∧
            (∀ i j : ι, i ≠ j → ∀ m ≤ N,
              PowerSeries.coeff K m ((f.mapMatrix (V : Matrix ι ι K[X]) * Y) i j) = 0) ∧
            ∀ i j : ι, (i, j) ∈ S → i ≠ j →
              PowerSeries.coeff K n ((f.mapMatrix (V : Matrix ι ι K[X]) * Y) i j) = 0 := by
        induction S using Finset.induction_on with
        | empty => exact ⟨U, hU, hLower, by simp⟩
        | @insert ij S hijS ihS =>
            obtain ⟨V, hV, hLow, hHigh⟩ := ihS
            rcases ij with ⟨i, j⟩
            by_cases hij : i = j
            · refine ⟨V, hV, hLow, fun k l hmem hkl => ?_⟩
              rcases Finset.mem_insert.mp hmem with he | hmem
              · exact (hkl (by simpa only [Prod.mk.injEq] using
                  (congrArg Prod.fst he).trans (hij.trans (congrArg Prod.snd he).symm))).elim
              · exact hHigh k l hmem hkl
            let W := f.mapMatrix (V : Matrix ι ι K[X]) * Y
            let a := PowerSeries.coeff K n (W i j)
            let J := offDiagonalJetUnit i j hij (Polynomial.C a * Polynomial.X ^ n)
            have hJ : e.mapMatrix (J : Matrix ι ι K[X]) = 1 :=
              evalZero_offDiagonalJetUnit (Nat.succ_pos N) i j hij a
            have hCoeff (m : ℕ) (hm : m ≤ n) (k l : ι) :
                PowerSeries.coeff K m ((f.mapMatrix (↑(J * V) : Matrix ι ι K[X]) * Y) k l) =
                  PowerSeries.coeff K m (W k l) - if m = n ∧ i = k ∧ j = l then a else 0 := by
              rw [Units.val_mul, map_mul, mul_assoc]
              exact coeff_offDiagonalJetUnit_mul W (hZero V hV) hm i j k l hij a
            refine ⟨J * V, by rw [Units.val_mul, map_mul, hJ, hV, one_mul], ?_, ?_⟩
            · intro k l hkl m hm
              rw [hCoeff m (hm.trans (Nat.le_succ N)) k l]
              have hmn : m ≠ n := (hm.trans_lt (Nat.lt_succ_self N)).ne
              rw [if_neg (fun h => hmn h.1), sub_zero]
              exact hLow k l hkl m hm
            · intro k l hmem hkl
              rw [hCoeff n le_rfl k l]
              rcases Finset.mem_insert.mp hmem with he | hmem
              · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
                simp [a]
              · have hne : ¬ (i = k ∧ j = l) := by
                  rintro ⟨rfl, rfl⟩
                  exact hijS hmem
                simp only [true_and, hne, if_false, sub_zero]
                exact hHigh k l hmem hkl
      obtain ⟨V, hV, hLow, hHigh⟩ := hStep Finset.univ
      refine ⟨V, hV, fun i j hij m hm => ?_⟩
      rcases lt_or_eq_of_le hm with h | rfl
      · exact hLow i j hij m (Nat.lt_succ_iff.mp h)
      · exact hHigh i j (Finset.mem_univ _) hij

end EValuesFactorization
