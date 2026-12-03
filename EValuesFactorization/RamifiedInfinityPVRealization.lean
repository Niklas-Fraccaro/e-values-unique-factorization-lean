import EValuesFactorization.RamifiedInfinityLogBase
import EValuesFactorization.FormalInfinityPhaseFractionConstants
import EValuesFactorization.MixedPVRealization

/-! Compare the stored ramified Euler system with its ordinary infinity frame. -/

noncomputable section

open StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {k α E R n : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [LinearOrder α] [Field E] [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain (LaurentLattice α ((LaurentSeries k)[X]))]
  [Algebra (LaurentLattice α ((LaurentSeries k)[X])) E]
  [IsFractionRing (LaurentLattice α ((LaurentSeries k)[X])) E]
  [Algebra k E] [IsScalarTower k (LaurentLattice α ((LaurentSeries k)[X])) E]
  [Algebra k R] [Algebra (LaurentLogBase k) R] [IsScalarTower k (LaurentLogBase k) R]

local notation "Q" => LaurentLogBase k
local notation "P" => LaurentLattice α ((LaurentSeries k)[X])

include E in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The infinity frame realizes the same ramified Laurent–logarithmic matrix
algebra with its actual original base map. -/
theorem exists_ramifiedInfinityPVRealization
    (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (w : (α →₀ ℤ) →+ k) (hw : Function.Injective w)
    (δ : Derivation k R R) (hBase : Function.Injective (algebraMap Q R))
    (hδ : ∀ b, δ (algebraMap Q R b) = algebraMap Q R (manuscriptBaseDerivation N b))
    (A : Matrix n n (LaurentPolynomial k)) (U : (Matrix n n P)ˣ) (Y : (Matrix n n R)ˣ)
    (hU : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation (k := k) (N * m)) w)
        U.val =
      (((LaurentPolynomial.T (-1) : LaurentPolynomial k) • A).map
        (infinityPhaseBaseEvaluation (k := k) (α := α) (N * m) (Nat.mul_pos hN hm))) *
        U.val)
    (hY : matrixDerivative δ (Y : Matrix n n R) =
      ((algebraMap Q R).comp (stage17_laurentBasePullback k N)).mapMatrix A * (Y : Matrix n n R))
    (hgen : Algebra.adjoin Q
      (insert (Matrix.det (↑Y⁻¹ : Matrix n n R))
        (Set.range (fun ij : n × n => (Y : Matrix n n R) ij.1 ij.2))) = ⊤) :
    ∃ (f : R →ₐ[k] P) (G : (Matrix n n k)ˣ),
      (∀ a, phaseDerivation (formalInfinityLaurentLogDerivation (N * m)) w (f a) =
        f (algebraMap Q R (stage17_laurentBasePullback k N (LaurentPolynomial.T (-1))) * δ a)) ∧
      (∀ b, f (algebraMap Q R b) = ramifiedInfinityPhaseBase (k := k) (α := α) m hm b) ∧
      Units.map f.toRingHom.mapMatrix.toMonoidHom Y =
        U * Units.map (algebraMap k P).mapMatrix.toMonoidHom G := by
  let t := stage17_laurentBasePullback k N
  let z := t (LaurentPolynomial.T (-1))
  let dQ : Derivation k Q Q := z • manuscriptBaseDerivation N
  let dR : Derivation k R R := (algebraMap Q R z) • δ
  let d := phaseDerivation (formalInfinityLaurentLogDerivation (N * m)) w
  let dE := derivationFractionField (F := E) d
  let i := IsScalarTower.toAlgHom k P E
  let b := ramifiedInfinityPhaseBase (k := k) (α := α) m hm
  let A₁ := t.mapMatrix ((LaurentPolynomial.T (-1) : LaurentPolynomial k) • A)
  have hR (a : Q) : dR (algebraMap Q R a) = algebraMap Q R (dQ a) := by
    change algebraMap Q R z * δ (algebraMap Q R a) = algebraMap Q R (z * manuscriptBaseDerivation N a)
    rw [hδ, map_mul]
  have hP (a : Q) : d (b a) = b (dQ a) :=
    ramifiedInfinityPhaseBase_differential N m hN hm w a
  have hU₁ : matrixDerivative d U.val = b.toRingHom.mapMatrix A₁ * U.val := by
    have hMatrix : b.toRingHom.mapMatrix A₁ =
        (((LaurentPolynomial.T (-1) : LaurentPolynomial k) • A).map
          (infinityPhaseBaseEvaluation (k := k) (α := α) (N * m) (Nat.mul_pos hN hm))) := by
      apply Matrix.ext
      intro a c
      change AddMonoidAlgebra.single 0
          (ramifiedInfinityLogEvaluation m hm (t (((LaurentPolynomial.T (-1) : LaurentPolynomial k) • A) a c))) =
        AddMonoidAlgebra.single 0
          (Polynomial.C (infinityLaurentEvaluation (N * m) (Nat.mul_pos hN hm)
            (((LaurentPolynomial.T (-1) : LaurentPolynomial k) • A) a c)))
      rw [ramifiedInfinityLogEvaluation_pullback N m hN hm]
    rw [hMatrix]
    exact hU
  have hY₁ : matrixDerivative dR Y.val = (algebraMap Q R).mapMatrix A₁ * Y.val := by
    apply Matrix.ext
    intro a c
    have h := congrArg (fun M : Matrix n n R => M a c) hY
    change δ (Y.val a c) = ∑ j, algebraMap Q R (t (A a j)) * Y.val j c at h
    change algebraMap Q R z * δ (Y.val a c) =
      ∑ j, algebraMap Q R (t (((LaurentPolynomial.T (-1) : LaurentPolynomial k) • A) a j)) *
        Y.val j c
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, mul_assoc]
  have hconst (f : E) (hf : dE f = 0) : ∃ c : k, algebraMap k E c = f := by
    obtain ⟨c, hc⟩ :=
      exists_scalar_of_formalInfinityPhaseFractionDerivation_eq_zero (N * m) (Nat.mul_pos hN hm) w hw f hf
    exact ⟨c, hc.symm⟩
  exact exists_mixedPVRealization_of_baseMap (E := E) dQ d dE dR b
    (ramifiedInfinityPhaseBase_injective m hm) hP hBase hR i (IsFractionRing.injective P E)
    (derivationFractionField_algebraMap d) hconst A₁ U Y hU₁ hY₁ hgen

end EValuesFactorization
