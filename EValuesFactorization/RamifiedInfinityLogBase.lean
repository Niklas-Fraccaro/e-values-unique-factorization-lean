import EValuesFactorization.InfinityLaurentDifferential
import Stage17RamifiedLaurentCoefficients

/-! The original ramified Laurent–logarithmic base in the reciprocal chart. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {k α : Type*} [Field k]

local notation "Q" => LaurentLogBase k
local notation "B" => (LaurentSeries k)[X]
local notation "P" => LaurentLattice α B

private theorem coeff_comp_negX {A : Type*} [CommRing A] (p : A[X]) (j : ℕ) :
    (p.comp (-X)).coeff j = (-1 : A) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [add_comp, Polynomial.coeff_add, hp, hr, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    have hX : -(X : A[X]) = Polynomial.C (-1 : A) * X := by simp
    rw [monomial_comp, hX, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst j
      exact mul_comm _ _
    · rw [mul_zero]

/-- Inverting the Laurent variable changes the sign of its logarithm. -/
def reciprocalLaurentLog : Q →ₐ[k] Q :=
  ((Polynomial.algEquivAevalNegX (R := LaurentPolynomial k)).toAlgHom.restrictScalars k).comp
    ((Polynomial.mapAlgEquiv (LaurentPolynomial.invert (R := k))).toAlgHom)

private theorem reciprocalLaurentLog_coeff (p : Q) (j : ℕ) (n : ℤ) :
    ((reciprocalLaurentLog p).coeff j) n = (-1 : k) ^ j * (p.coeff j) (-n) := by
  change (((p.map (LaurentPolynomial.invert (R := k)).toRingHom).comp (-X)).coeff j) n = _
  rw [coeff_comp_negX, coeff_map]
  have h : (-1 : LaurentPolynomial k) ^ j = LaurentPolynomial.C ((-1 : k) ^ j) := by
    rw [map_pow, map_neg, map_one]
  rw [h, LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def]
  change (-1 : k) ^ j * (LaurentPolynomial.invert (p.coeff j)) n = _
  rw [LaurentPolynomial.invert_apply]

set_option maxHeartbeats 850000 in
theorem manuscriptBaseDerivation_reciprocal (N : ℕ) (p : Q) :
    manuscriptBaseDerivation N (reciprocalLaurentLog p) =
      -reciprocalLaurentLog (manuscriptBaseDerivation N p) := by
  apply Polynomial.ext
  intro j
  apply Finsupp.ext
  intro n
  rw [manuscriptBaseDerivation_coeff, reciprocalLaurentLog_coeff, reciprocalLaurentLog_coeff]
  rw [Polynomial.coeff_neg, Finsupp.neg_apply]
  rw [reciprocalLaurentLog_coeff, manuscriptBaseDerivation_coeff, pow_succ, Int.cast_neg]
  ring

private def laurentLogToSeriesAlgHom : Q →ₐ[k] B :=
  Polynomial.mapAlgHom laurentPolynomialToSeries

/-- Substitute the reciprocal ramified coordinate in the stored base,
including the sign of the logarithm. -/
def ramifiedInfinityLogEvaluation (m : ℕ) (hm : 0 < m) : Q →ₐ[k] B :=
  (stage38_logRamification m hm.ne').comp (laurentLogToSeriesAlgHom.comp reciprocalLaurentLog)

theorem ramifiedInfinityLogEvaluation_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (ramifiedInfinityLogEvaluation (k := k) m hm) :=
  (stage38_logRamification_injective m hm.ne').comp
    (laurentLogToSeriesPolynomial_injective.comp
      ((Polynomial.algEquivAevalNegX (R := LaurentPolynomial k)).injective.comp
        (Polynomial.mapAlgEquiv (LaurentPolynomial.invert (R := k))).injective))

@[simp] theorem reciprocalLaurentLog_C (p : LaurentPolynomial k) :
    reciprocalLaurentLog (Polynomial.C p) = Polynomial.C (LaurentPolynomial.invert p) := by
  change ((Polynomial.C p).map (LaurentPolynomial.invert (R := k)).toRingHom).comp (-X) = _
  rw [Polynomial.map_C, Polynomial.C_comp]
  rfl

@[simp] theorem ramifiedInfinityLogEvaluation_C (m : ℕ) (hm : 0 < m) (p : LaurentPolynomial k) :
    ramifiedInfinityLogEvaluation m hm (Polynomial.C p) = Polynomial.C (infinityLaurentEvaluation m hm p) := by
  change stage38_logRamification m hm.ne' (laurentLogToSeriesAlgHom (reciprocalLaurentLog (Polynomial.C p))) = _
  rw [reciprocalLaurentLog_C]
  have hC : laurentLogToSeriesAlgHom (Polynomial.C (LaurentPolynomial.invert p)) =
      Polynomial.C (laurentPolynomialToSeries (LaurentPolynomial.invert p)) := by
    exact Polynomial.map_C _
  rw [hC]
  change (Polynomial.C (laurentPolynomialToSeries (LaurentPolynomial.invert p))).map
    (TateDisk.formalLaurentExpand k m hm) = _
  rw [Polynomial.map_C]
  rfl

set_option maxHeartbeats 850000 in
/-- The same original Laurent system is evaluated at the product ramification. -/
theorem ramifiedInfinityLogEvaluation_pullback (N m : ℕ) (hN : 0 < N) (hm : 0 < m)
    (p : LaurentPolynomial k) :
    ramifiedInfinityLogEvaluation m hm (stage17_laurentBasePullback k N p) =
      Polynomial.C (infinityLaurentEvaluation (N * m) (Nat.mul_pos hN hm) p) := by
  let f := (ramifiedInfinityLogEvaluation (k := k) m hm).toRingHom.comp (stage17_laurentBasePullback k N)
  let g := (Polynomial.C : LaurentSeries k →+* B).comp
    (infinityLaurentEvaluation (K := k) (N * m) (Nat.mul_pos hN hm))
  have hC (a : k) : f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a) := by
    change ramifiedInfinityLogEvaluation m hm
      (Polynomial.C (LaurentPolynomial.eval₂ LaurentPolynomial.C (stage17_laurentCoordinateUnit k ^ N)
        (LaurentPolynomial.C a))) = _
    rw [LaurentPolynomial.eval₂_C, ramifiedInfinityLogEvaluation_C, infinityLaurentEvaluation_C]
    change _ = Polynomial.C (infinityLaurentEvaluation (N * m) (Nat.mul_pos hN hm) (LaurentPolynomial.C a))
    rw [infinityLaurentEvaluation_C]
  have hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1) := by
    change ramifiedInfinityLogEvaluation m hm
      (Polynomial.C (LaurentPolynomial.eval₂ LaurentPolynomial.C (stage17_laurentCoordinateUnit k ^ N)
        (LaurentPolynomial.T (1 : ℕ)))) =
      Polynomial.C (infinityLaurentEvaluation (N * m) (Nat.mul_pos hN hm) (LaurentPolynomial.T 1))
    rw [LaurentPolynomial.eval₂_T_n, pow_one, Units.val_pow_eq_pow_val, stage17_laurentCoordinateUnit_val,
      LaurentPolynomial.T_pow, mul_one, ramifiedInfinityLogEvaluation_C,
      infinityLaurentEvaluation_T, infinityLaurentEvaluation_T, mul_one, Nat.cast_mul]
    congr 2
    ring
  have hInv : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
    have hProd : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : LaurentPolynomial k) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have hf : f (LaurentPolynomial.T (-1)) * g (LaurentPolynomial.T 1) = 1 := by
      rw [← hT, ← map_mul, hProd, map_one]
    have hg : g (LaurentPolynomial.T (-1)) * g (LaurentPolynomial.T 1) = 1 := by
      rw [← map_mul, hProd, map_one]
    exact ((LaurentPolynomial.isUnit_T (R := k) 1).map g).mul_right_cancel (hf.trans hg.symm)
  change f p = g p
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hr => simpa only [map_add, hp, hr]
  | h_C_mul_T n a ih => rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul f, map_mul g, ih, hT]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul f, map_mul g, ih, hInv]

set_option maxHeartbeats 850000 in
/-- The reflected base pulls the original Euler derivation back to the
negative Euler derivation in the reciprocal coordinate. -/
theorem ramifiedInfinityLogEvaluation_euler [CharZero k] (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (p : Q) :
    formalLaurentLogDerivation (N * m) (ramifiedInfinityLogEvaluation m hm p) =
      -ramifiedInfinityLogEvaluation m hm (manuscriptBaseDerivation N p) := by
  let e := stage38_logRamification (K := k) m hm.ne'
  let b := laurentLogToSeriesAlgHom (k := k)
  let u := reciprocalLaurentLog p
  have hb (u : Q) : formalLaurentLogDerivation N (b u) = b (manuscriptBaseDerivation N u) := by
    change algebraMap k B ((N : k)⁻¹) * logPolynomialEuler (N : k) (laurentLogToSeriesPolynomial u) =
      laurentLogToSeriesPolynomial (manuscriptBaseDerivation N u)
    rw [formalLaurentLog_algebraMap, laurentLogToSeriesPolynomial_derivation N hN.ne']
  change formalLaurentLogDerivation (N * m) (e (b u)) =
    -e (b (reciprocalLaurentLog (manuscriptBaseDerivation N p)))
  rw [formalLaurentLogDerivation_powerCover N m hm, hb,
    show manuscriptBaseDerivation N u = -reciprocalLaurentLog (manuscriptBaseDerivation N p)
      from manuscriptBaseDerivation_reciprocal N p,
    map_neg b, map_neg e]

/-- The reciprocal Laurent–logarithmic base lies in the zero phase. -/
def ramifiedInfinityPhaseBase (m : ℕ) (hm : 0 < m) : Q →ₐ[k] P :=
  AddMonoidAlgebra.singleZeroAlgHom.comp (ramifiedInfinityLogEvaluation m hm)

theorem ramifiedInfinityPhaseBase_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (ramifiedInfinityPhaseBase (k := k) (α := α) m hm) :=
  (Finsupp.single_injective 0).comp (ramifiedInfinityLogEvaluation_injective m hm)

/-- On the marked ramified base, the ordinary derivative divides the
original Euler derivative by the original Laurent coordinate. -/
theorem ramifiedInfinityPhaseBase_differential [CharZero k] (N m : ℕ) (hN : 0 < N) (hm : 0 < m)
    (w : (α →₀ ℤ) →+ k) (p : Q) :
    phaseDerivation (formalInfinityLaurentLogDerivation (N * m)) w (ramifiedInfinityPhaseBase m hm p) =
      ramifiedInfinityPhaseBase m hm
        (stage17_laurentBasePullback k N (LaurentPolynomial.T (-1)) * manuscriptBaseDerivation N p) := by
  let e := ramifiedInfinityLogEvaluation (k := k) m hm
  change phaseDerivation (formalInfinityLaurentLogDerivation (N * m)) w (AddMonoidAlgebra.single 0 (e p)) =
    AddMonoidAlgebra.single 0 (e (_ * _))
  rw [phaseDerivation_single, map_zero]
  simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, map_mul]
  change AddMonoidAlgebra.single 0
      (-Polynomial.C (single ((N * m : ℕ) : ℤ) (1 : k)) *
        formalLaurentLogDerivation (N * m) (e p)) =
    AddMonoidAlgebra.single 0 (e (stage17_laurentBasePullback k N (LaurentPolynomial.T (-1))) * _)
  rw [ramifiedInfinityLogEvaluation_euler N m hN hm]
  have hz : e (stage17_laurentBasePullback k N (LaurentPolynomial.T (-1))) =
      Polynomial.C (single ((N * m : ℕ) : ℤ) (1 : k)) := by
    rw [ramifiedInfinityLogEvaluation_pullback N m hN hm, infinityLaurentEvaluation_T, neg_mul_neg, mul_one]
  rw [hz]
  let a : B := Polynomial.C (single ((N * m : ℕ) : ℤ) (1 : k))
  let c := e (manuscriptBaseDerivation N p)
  change AddMonoidAlgebra.single 0 (-a * -c) = AddMonoidAlgebra.single 0 (a * c)
  exact congrArg (AddMonoidAlgebra.single 0) (neg_mul_neg a c)

end EValuesFactorization
