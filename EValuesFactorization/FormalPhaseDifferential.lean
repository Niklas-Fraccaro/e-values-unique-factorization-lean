import EValuesFactorization.FormalInfinityCover
import EValuesFactorization.FormalCoverDifferential
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Differential transport through the formal Laurent and phase power cover. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial

universe u

variable {k : Type u} {C ι : Type*} [Field k] [CommRing C] [Algebra k C]

private def phaseDerivativeLinear (D : Derivation k C C) (w : (ι →₀ ℤ) →+ k) :
    LaurentLattice ι C →ₗ[k] LaurentLattice ι C :=
  Finsupp.lsum k fun e => (Finsupp.lsingle e).comp (D.toLinearMap + w e • LinearMap.id)

private theorem phaseDerivativeLinear_single
    (D : Derivation k C C) (w : (ι →₀ ℤ) →+ k) (e : ι →₀ ℤ) (c : C) :
    phaseDerivativeLinear D w (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single e (D c + w e • c) := by
  change Finsupp.lsum k _ (Finsupp.single e c) = _
  rw [Finsupp.lsum_single]
  rfl

/-- In the phase algebra a monomial of weight w(e) is an exponential
with derivative w(e) times itself. -/
def phaseDerivation (D : Derivation k C C) (w : (ι →₀ ℤ) →+ k) :
    Derivation k (LaurentLattice ι C) (LaurentLattice ι C) := by
  refine Derivation.mk' (phaseDerivativeLinear D w) ?_
  intro a b
  change phaseDerivativeLinear D w (a * b) =
    a * phaseDerivativeLinear D w b + b * phaseDerivativeLinear D w a
  induction a using Finsupp.induction_linear generalizing b with
  | zero => simp
  | add a x ha hx =>
    simp only [add_mul, mul_add, map_add, ha, hx]
    abel
  | single e a =>
    change phaseDerivativeLinear D w (AddMonoidAlgebra.single e a * b) =
      AddMonoidAlgebra.single e a * phaseDerivativeLinear D w b +
        b * phaseDerivativeLinear D w (AddMonoidAlgebra.single e a)
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b x hb hx =>
      simp only [add_mul, mul_add, map_add, hb, hx]
      abel
    | single f b =>
      change phaseDerivativeLinear D w (AddMonoidAlgebra.single e a * AddMonoidAlgebra.single f b) =
        AddMonoidAlgebra.single e a * phaseDerivativeLinear D w (AddMonoidAlgebra.single f b) +
          AddMonoidAlgebra.single f b * phaseDerivativeLinear D w (AddMonoidAlgebra.single e a)
      simp only [AddMonoidAlgebra.single_mul_single, phaseDerivativeLinear_single]
      rw [add_comm f e, ← AddMonoidAlgebra.single_add, D.leibniz, w.map_add]
      congr 1
      simp only [smul_eq_mul, Algebra.smul_def, map_add]
      ring

@[simp] theorem phaseDerivation_single
    (D : Derivation k C C) (w : (ι →₀ ℤ) →+ k) (e : ι →₀ ℤ) (c : C) :
    phaseDerivation D w (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single e (D c + w e • c) :=
  phaseDerivativeLinear_single D w e c

/-- Taking a phase coefficient extracts differentiation with the
corresponding constant exponential weight. -/
theorem phaseDerivation_apply (D : Derivation k C C) (w : (ι →₀ ℤ) →+ k)
    (p : LaurentLattice ι C) (a : ι →₀ ℤ) :
    (phaseDerivation D w p) a = D (p a) + w a • p a := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p v hp hv =>
      rw [map_add]
      change phaseDerivation D w p a + phaseDerivation D w v a =
        D (p a + v a) + w a • (p a + v a)
      rw [hp, hv, map_add, smul_add, add_add_add_comm]
  | single e c =>
      change phaseDerivation D w (AddMonoidAlgebra.single e c) a =
        D (Finsupp.single e c a) + w a • Finsupp.single e c a
      rw [phaseDerivation_single]
      by_cases h : e = a
      · subst e
        change Finsupp.single a (D c + w a • c) a = D (Finsupp.single a c a) + w a • Finsupp.single a c a
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · change Finsupp.single e (D c + w e • c) a = _
        rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, map_zero, smul_zero, zero_add]

/-- Every phase coefficient matrix of a horizontal frame satisfies the
connection with that constant exponential phase removed. -/
theorem phaseMatrixCoefficient_equation
    {I : Type*} [Fintype I] (D : Derivation k C C) (w : (ι →₀ ℤ) →+ k)
    (A : Matrix I I C) (Y : Matrix I I (LaurentLattice ι C))
    (hY : matrixDerivative (phaseDerivation D w) Y =
      A.map (AddMonoidAlgebra.singleZeroRingHom : C →+* LaurentLattice ι C) * Y) (a : ι →₀ ℤ) :
    matrixDerivative D (Y.map (fun p => p a)) + w a • Y.map (fun p => p a) =
      A * Y.map (fun p => p a) := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix I I (LaurentLattice ι C) => (M i j) a) hY
  change phaseDerivation D w (Y i j) a =
    ((A.map (AddMonoidAlgebra.singleZeroRingHom : C →+* LaurentLattice ι C) * Y) i j) a at h
  rw [phaseDerivation_apply, Matrix.mul_apply, Finsupp.finset_sum_apply] at h
  simpa only [matrixDerivative_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.mul_apply, AddMonoidAlgebra.singleZeroRingHom_apply, AddMonoidAlgebra.single_zero_mul_apply] using h

local notation "B" => (k⸨X⸩)[X]

local instance (priority := 2500) formalPhaseSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) formalPhaseGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

/-- Dividing the phase weights by the cover degree preserves the phase
derivation when the coefficient power map is differential. -/
theorem formalPhasePowerCover_differential
    {m : ℕ} (hm : 0 < m) (D D' : Derivation k B B) (w w' : (ι →₀ ℤ) →+ k)
    (hw : ∀ a, w' (m • a) = w a)
    (hD : ∀ b, D' (b.map (TateDisk.formalLaurentExpand k m hm)) =
      (D b).map (TateDisk.formalLaurentExpand k m hm)) (p : LaurentLattice ι B) :
    phaseDerivation D' w' (formalPhasePowerCover m hm p) =
      formalPhasePowerCover m hm (phaseDerivation D w p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p v hp hv => simp only [map_add, hp, hv]
  | single a b =>
    change phaseDerivation D' w' (formalPhasePowerCover m hm (AddMonoidAlgebra.single a b)) =
      formalPhasePowerCover m hm (phaseDerivation D w (AddMonoidAlgebra.single a b))
    rw [formalPhasePowerCover_single, phaseDerivation_single, phaseDerivation_single,
      formalPhasePowerCover_single, hD, hw]
    have hβ (c : B) : c.map (TateDisk.formalLaurentExpand k m hm) =
      stage38_logRamification m hm.ne' c := rfl
    rw [hβ, hβ, hβ, map_add, map_smul]

section AtInfinity

variable [CharZero k]

private def leftMultiplyDerivation (a : C) (D : Derivation k C C) : Derivation k C C := by
  refine Derivation.mk' ((LinearMap.mulLeft k a).comp D.toLinearMap) ?_
  intro x y
  change a * D (x * y) = x * (a * D y) + y * (a * D x)
  rw [D.leibniz]
  simp only [smul_eq_mul]
  ring

/-- In the coordinate w = 1/z, differentiation in z is minus w times
the normalized Euler derivation for w. -/
def formalInfinityLaurentLogDerivation (q : ℕ) : Derivation k B B :=
  leftMultiplyDerivation (-Polynomial.C (single (q : ℤ) (1 : k)))
    (formalLaurentLogDerivation (k := k) q)

theorem formalInfinityLaurentLogDerivation_powerCover
    (q m : ℕ) (hm : 0 < m) (b : B) :
    formalInfinityLaurentLogDerivation (q * m) (b.map (TateDisk.formalLaurentExpand k m hm)) =
      (formalInfinityLaurentLogDerivation q b).map (TateDisk.formalLaurentExpand k m hm) := by
  let e := TateDisk.formalLaurentExpand k m hm
  have h (c : B) : c.map e = stage38_logRamification m hm.ne' c := rfl
  have hC : e (single (q : ℤ) (1 : k)) = single ((q * m : ℕ) : ℤ) 1 := by
    change TateDisk.formalLaurentExpand k m hm (single (q : ℤ) (1 : k)) = _
    have hE : TateDisk.formalLaurentExpand k m hm (single (q : ℤ) (1 : k)) =
        single ((m : ℤ) * (q : ℤ)) 1 := HahnSeries.embDomain_single
    rw [hE, Nat.cast_mul, mul_comm (m : ℤ) (q : ℤ)]
  change (-Polynomial.C (single ((q * m : ℕ) : ℤ) (1 : k))) *
      formalLaurentLogDerivation (q * m) (b.map e) =
    ((-Polynomial.C (single (q : ℤ) (1 : k))) * formalLaurentLogDerivation q b).map e
  rw [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C, hC, h b, h,
    formalLaurentLogDerivation_powerCover q m hm]

/-- The phase algebra at infinity is differentially compatible with the
simultaneous power cover, in the original differentiation variable. -/
theorem formalPhasePowerCover_differential_atInfinity (q : ℕ) {m : ℕ} (hm : 0 < m)
    (w : (ι →₀ ℤ) →+ k) (p : LaurentLattice ι B) :
    phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : k)⁻¹ • w)
      (formalPhasePowerCover m hm p) =
    formalPhasePowerCover m hm (phaseDerivation (formalInfinityLaurentLogDerivation q) w p) := by
  apply formalPhasePowerCover_differential hm _ _ _ _
  · intro a
    change (m : k)⁻¹ * w (m • a) = w a
    rw [map_nsmul, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]
  · exact formalInfinityLaurentLogDerivation_powerCover q m hm

/-- The phase section of the finite abelian étale lift is horizontal for
ordinary differentiation in the original variable. -/
theorem exists_formalDifferentialPhaseSection_under_powerCover [IsAlgClosed k]
    {H : Type u} {S : Type*} [CommRing H] [CommRing S]
    [Algebra k S] [Algebra (LaurentLattice ι B) S]
    [IsScalarTower k (LaurentLattice ι B) S] [HopfAlgebra k H] [Module.Finite k H]
    [Algebra.FormallyUnramified (LaurentLattice ι B) S]
    (T : WideE.AffineHopfTorsor k (LaurentLattice ι B) S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, WideE.hopfPointMul a b = WideE.hopfPointMul b a)
    (q : ℕ) {m : ℕ} (hm : 0 < m) (hDegree : Module.finrank k H ∣ m)
    (w : (ι →₀ ℤ) →+ k) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap (LaurentLattice ι B) S a) =
      algebraMap (LaurentLattice ι B) S (phaseDerivation (formalInfinityLaurentLogDerivation q) w a)) :
    ∃ s : S →+* LaurentLattice ι B, s.comp (algebraMap (LaurentLattice ι B) S) =
      formalPhasePowerCover m hm ∧
      ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : k)⁻¹ • w) (s a) =
        s (D a) := by
  obtain ⟨s, hs⟩ := exists_formalPhaseSection_under_powerCover T hAbelian hm hDegree
  refine ⟨s, hs, ?_⟩
  let R := LaurentLattice ι B
  let δ := phaseDerivation (formalInfinityLaurentLogDerivation q) w
  let d := phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) ((m : k)⁻¹ • w)
  let β : R →+* R := formalPhasePowerCover m hm
  have hLower (a : R) : d (β a) = β (δ a) := formalPhasePowerCover_differential_atInfinity q hm w a
  exact commutes_derivation_of_unramified_extension (R := R) (S := S) (E := R) δ D d β s hs hD hLower

end AtInfinity

end EValuesFactorization
