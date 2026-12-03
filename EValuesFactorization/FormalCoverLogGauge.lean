import EValuesFactorization.FormalCoverDifferential
import FiniteLogMatrixExponential
import FundamentalMatrixConstants

/-! Polynomial logarithmic solutions have a constant nilpotent log generator. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial

variable {k : Type*} [Field k] [CharZero k]

local notation "B" => (k⸨X⸩)[X]

local instance (priority := 2500) formalLogGaugeSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) formalLogGaugeGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

omit [CharZero k] in
private theorem formalLogGauge_algebraMap (c : k) : algebraMap k B c = Polynomial.C (single (0 : ℤ) c) := by
  rw [Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

omit [CharZero k] in
theorem formalLaurentLogDerivation_commutes_logDerivative (q : ℕ) (f : B) :
    formalLaurentLogDerivation q f.derivative = (formalLaurentLogDerivation q f).derivative := by
  have hCoeff : coefficientEuler f.derivative = (coefficientEuler f).derivative := by
    apply Polynomial.ext
    intro n
    rw [coefficientEuler_coeff, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      coefficientEuler_coeff]
    change laurentEulerDerivation (k := k) (f.coeff (n + 1) * (n + 1 : k⸨X⸩)) =
      laurentEulerDerivation (k := k) (f.coeff (n + 1)) * (n + 1 : k⸨X⸩)
    have hn : laurentEulerDerivation (k := k) ((n : k⸨X⸩) + 1) = 0 := by
      simp only [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
    rw [Derivation.leibniz, hn, smul_zero, zero_add, smul_eq_mul, mul_comm]
  change algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) f.derivative =
    (algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) f).derivative
  rw [Polynomial.derivative_mul, formalLogGauge_algebraMap, Polynomial.derivative_C, zero_mul, zero_add]
  congr 1
  unfold logPolynomialEuler
  rw [Polynomial.derivative_add, hCoeff, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]

omit [CharZero k] in
private theorem iterated_logDerivative_eq_right_mul_pow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι B) (N : Matrix ι ι k)
    (hFactor : Y.map Polynomial.derivative = Y * N.map (algebraMap k B)) (n : ℕ) :
    Y.map (fun p => Polynomial.derivative^[n] p) = Y * (N.map (algebraMap k B)) ^ n := by
  let J := N.map (algebraMap k B)
  have hPowerDerivative (d : ℕ) (i j : ι) : ((J ^ d) i j).derivative = 0 := by
    change ((((algebraMap k B).mapMatrix N) ^ d) i j).derivative = 0
    rw [← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply, formalLogGauge_algebraMap,
      Polynomial.derivative_C]
  change Y.map (fun p => Polynomial.derivative^[n] p) = Y * J ^ n
  induction n with
  | zero => simp [Function.iterate_zero]
  | succ n hn =>
      have hStep : Y.map (fun p => Polynomial.derivative^[n + 1] p) =
          (Y.map (fun p => Polynomial.derivative^[n] p)).map Polynomial.derivative := by
        apply Matrix.ext
        intro i j
        exact Function.iterate_succ_apply' _ _ _
      rw [hStep, hn]
      have hProduct : (Y * J ^ n).map Polynomial.derivative = Y.map Polynomial.derivative * J ^ n := by
        apply Matrix.ext
        intro i j
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Polynomial.derivative_mul,
          hPowerDerivative, mul_zero, add_zero]
      rw [hProduct, hFactor, mul_assoc, pow_succ']

/-- A fundamental solution matrix polynomial in the logarithm has a constant
nilpotent matrix generating its logarithmic derivative. The connection matrix
may have Laurent-series entries and has no logarithmic dependence. -/
theorem exists_nilpotentLogGenerator_of_formalCoverFrame
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (hq : q ≠ 0)
    (A : Matrix ι ι k⸨X⸩) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val = A.map Polynomial.C * Y.val) :
    ∃ N : Matrix ι ι k, IsNilpotent N ∧
      Y.val.map Polynomial.derivative = Y.val * N.map (algebraMap k B) := by
  let D := formalLaurentLogDerivation (k := k) q
  let Z := Y.val.map Polynomial.derivative
  have hZ : matrixDerivative D Z = A.map Polynomial.C * Z := by
    apply Matrix.ext
    intro i j
    have h := congrArg (fun M : Matrix ι ι B => (M i j).derivative) hY
    change (D (Y.val i j)).derivative = ((A.map Polynomial.C * Y.val) i j).derivative at h
    rw [← formalLaurentLogDerivation_commutes_logDerivative q] at h
    simpa only [matrixDerivative_apply, Z, Matrix.map_apply, Matrix.mul_apply, map_sum,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add] using h
  let M := (Y⁻¹).val * Z
  have hM : matrixDerivative D M = 0 :=
    fundamental_matrix_transition_constant D (A.map Polynomial.C) Y Z hY hZ
  have hConst (i j : ι) : ∃ c : k, M i j = algebraMap k B c := by
    have h := congrArg (fun V : Matrix ι ι B => V i j) hM
    change algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) (M i j) = 0 at h
    have hq' : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hInv : algebraMap k B ((q : k)⁻¹) ≠ 0 := (map_ne_zero (algebraMap k B)).mpr (inv_ne_zero hq')
    obtain ⟨c, hc⟩ := (logPolynomialEuler_eq_zero_iff_exists_scalar (q : k) hq' (M i j)).mp
      ((mul_eq_zero.mp h).resolve_left hInv)
    exact ⟨c, hc.trans (formalLogGauge_algebraMap c).symm⟩
  choose entries hN using hConst
  let N : Matrix ι ι k := entries
  let J := N.map (algebraMap k B)
  have hJ : M = J := Matrix.ext hN
  have hFactor : Z = Y.val * J := by
    rw [← hJ, show M = (Y⁻¹).val * Z from rfl, ← mul_assoc, Y.mul_inv, one_mul]
  have hIter (n : ℕ) : Y.val.map (fun p => Polynomial.derivative^[n] p) = Y.val * J ^ n := by
    exact iterated_logDerivative_eq_right_mul_pow Y.val N hFactor n
  let d := Finset.univ.sup (fun ij : ι × ι => (Y.val ij.1 ij.2).natDegree) + 1
  have hZero : Y.val.map (fun p => Polynomial.derivative^[d] p) = 0 := by
    apply Matrix.ext
    intro i j
    have hdeg : (Y.val i j).natDegree < d :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : ι × ι => (Y.val ij.1 ij.2).natDegree)
        (Finset.mem_univ (i, j)))
    exact Polynomial.iterate_derivative_eq_zero hdeg
  have hJD : J ^ d = 0 := Y.isUnit.mul_left_cancel (by rw [← hIter, hZero, mul_zero])
  refine ⟨N, ⟨d, ?_⟩, hFactor⟩
  apply Matrix.map_injective (algebraMap k B).injective
  change (algebraMap k B).mapMatrix (N ^ d) = (algebraMap k B).mapMatrix 0
  rw [map_pow, map_zero]
  exact hJD

local instance : CharZero k⸨X⸩ :=
  charZero_of_injective_algebraMap (algebraMap k k⸨X⸩).injective

/-- A formal fundamental frame on the Laurent–log polynomial ring is a
Laurent unit matrix times the finite exponential of its nilpotent log
generator. The Laurent matrix is evaluation at log zero. -/
theorem exists_formalCoverLogPrefactor
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (hq : q ≠ 0)
    (A : Matrix ι ι k⸨X⸩) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val = A.map Polynomial.C * Y.val) :
    ∃ (N : Matrix ι ι k) (P : (Matrix ι ι k⸨X⸩)ˣ), IsNilpotent N ∧
      Y.val = P.val.map Polynomial.C * finiteLogMatrixExponential (N.map (algebraMap k k⸨X⸩)) := by
  obtain ⟨N, hN, hFactor⟩ := exists_nilpotentLogGenerator_of_formalCoverFrame q hq A Y hY
  let e := Polynomial.constantCoeff (R := k⸨X⸩)
  let f := algebraMap k k⸨X⸩
  let M := f.mapMatrix N
  let P := Units.map e.mapMatrix.toMonoidHom Y
  have hM : IsNilpotent M := hN.map f.mapMatrix
  have hEval (n : ℕ) : e.mapMatrix (Y.val * (N.map (algebraMap k B)) ^ n) = P.val * M ^ n := by
    rw [map_mul, map_pow]
    change P.val * (e.mapMatrix ((algebraMap k B).mapMatrix N)) ^ n = _
    congr 2
    apply Matrix.ext
    intro i j
    change e (algebraMap k B (N i j)) = algebraMap k k⸨X⸩ (N i j)
    unfold e
    rw [formalLogGauge_algebraMap, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  refine ⟨N, P, hN, ?_⟩
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro n
  have hScale : (n.factorial : k⸨X⸩) * (Y.val i j).coeff n = (P.val * M ^ n) i j := by
    have h := (congrArg e.mapMatrix (iterated_logDerivative_eq_right_mul_pow Y.val N hFactor n)).trans
      (hEval n)
    have hc := congrArg (fun W : Matrix ι ι k⸨X⸩ => W i j) h
    change Polynomial.constantCoeff (Polynomial.derivative^[n] (Y.val i j)) = _ at hc
    simpa only [Polynomial.constantCoeff_apply, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul] using hc
  change (Y.val i j).coeff n = ((P.val.map Polynomial.C * finiteLogMatrixExponential M) i j).coeff n
  rw [Matrix.mul_apply, Polynomial.finset_sum_coeff]
  simp only [Matrix.map_apply, Polynomial.coeff_C_mul, finiteLogMatrixExponential_coeff M hM]
  calc
    (Y.val i j).coeff n = (n.factorial : k⸨X⸩)⁻¹ * (P.val * M ^ n) i j := by
      rw [← hScale, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
    _ = _ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact mul_left_comm _ _ _

end EValuesFactorization
