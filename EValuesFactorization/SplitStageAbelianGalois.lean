import EValuesFactorization.SplitTensorDivisorTransitions
import EValuesFactorization.MaximalAbelianRadicalClosure
import EValuesFactorization.InitialLaurentPrimes
import EValuesFactorization.ValueCountability
import WideE.StrictCorollary

/-! The abelian Galois conclusion of Theorem 12 from factorial split stages. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex
local notation "A[" H "]" => exponentialSubgroupAlgebra H

local instance galoisDivisorStageAlgebra (H : AddSubgroup k) :
    Algebra k A[H] := (exponentialSubgroupAlgebra H).algebra

local instance galoisDivisorStageModule (H : AddSubgroup k) :
    Module k A[H] := (exponentialSubgroupAlgebra H).algebra.toModule

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 550000 in
/-- A realization of one adjacent stage map as a lattice transition and a split
geometric tensor enlargement. -/
structure SplitValueStageChart {R : Type*} [CommRing R] (X Y : Subring R) (hXY : X ≤ Y) where
  H : AddSubgroup k
  J : AddSubgroup k
  lattice_le : H ≤ J
  upper_fg : J.FG
  C : Type
  D : Type
  [ringC : CommRing C]
  [ringD : CommRing D]
  [algebraC : Algebra k C]
  [algebraD : Algebra k D]
  [domainC : IsDomain C]
  [domainD : IsDomain D]
  lower : X ≃+* (A[H] ⊗[k] C)
  upper : Y ≃+* (A[J] ⊗[k] (C ⊗[k] D))
  compatible : ∀ x : X, upper (Subring.inclusion hXY x) =
    splitValueStageTransition lattice_le C D (lower x)

attribute [instance] SplitValueStageChart.ringC SplitValueStageChart.ringD
  SplitValueStageChart.algebraC SplitValueStageChart.algebraD
  SplitValueStageChart.domainC SplitValueStageChart.domainD

private theorem divisorInputs_of_ringModels
    {X Y L U : Type*} [CommRing X] [CommRing Y] [CommRing L] [CommRing U]
    (eL : X ≃+* L) (eU : Y ≃+* U) (f : X →+* Y) (g : L →+* U)
    (hcompat : ∀ x, eU (f x) = g (eL x))
    (hunit : ∀ p : L, Irreducible p → ¬ IsUnit (g p))
    (hsq : ∀ p : L, Irreducible p → Squarefree (g p))
    (hcommon : ∀ {p q : L} {r : U}, Irreducible p → Irreducible q → Irreducible r →
      r ∣ g p → r ∣ g q → Associated p q) :
    (∀ p : X, Irreducible p → ¬ IsUnit (f p)) ∧
      (∀ p : X, Irreducible p → Squarefree (f p)) ∧
        ∀ {p q : X} {r : Y}, Irreducible p → Irreducible q → Irreducible r →
          r ∣ f p → r ∣ f q → Associated p q := by
  constructor
  · intro p hp hu
    apply hunit (eL p) ((MulEquiv.irreducible_iff eL.toMulEquiv).mpr hp)
    rw [← hcompat]
    exact hu.map eU
  constructor
  · intro p hp d hd
    have hs := hsq (eL p) ((MulEquiv.irreducible_iff eL.toMulEquiv).mpr hp)
    have hd' : eU d * eU d ∣ g (eL p) := by
      rw [← map_mul, ← hcompat]
      exact map_dvd eU hd
    have hu := hs (eU d) hd'
    simpa only [eU.symm_apply_apply] using hu.map eU.symm
  · intro p q r hp hq hr hpr hqr
    have hpr' := map_dvd eU hpr
    have hqr' := map_dvd eU hqr
    rw [hcompat] at hpr' hqr'
    have h := hcommon ((MulEquiv.irreducible_iff eL.toMulEquiv).mpr hp)
      ((MulEquiv.irreducible_iff eL.toMulEquiv).mpr hq)
      ((MulEquiv.irreducible_iff eU.toMulEquiv).mpr hr) hpr' hqr'
    obtain ⟨u, hu⟩ := h
    refine ⟨Units.map eL.symm.toMonoidHom u, ?_⟩
    change p * eL.symm (u : L) = q
    have he := congrArg eL.symm hu
    change eL.symm (eL p * (u : L)) = eL.symm (eL q) at he
    simpa only [map_mul, eL.symm_apply_apply] using he



section Chart

variable {R : Type*} [CommRing R] [IsDomain R]
  {X Y : Subring R} {hXY : X ≤ Y}
  (c : SplitValueStageChart X Y hXY)
  [UniqueFactorizationMonoid X] [UniqueFactorizationMonoid Y]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
include c in
/-- The modeled prime factor behavior transfers to the actual inclusions by the charts. -/
theorem SplitValueStageChart.divisorInputs :
    (∀ p : X, Irreducible p → ¬ IsUnit (Subring.inclusion hXY p)) ∧
      (∀ p : X, Irreducible p → Squarefree (Subring.inclusion hXY p)) ∧
        ∀ {p q : X} {r : Y}, Irreducible p → Irreducible q → Irreducible r →
          r ∣ Subring.inclusion hXY p → r ∣ Subring.inclusion hXY q → Associated p q := by
  letI : CommRing c.C := c.ringC
  letI : CommRing c.D := c.ringD
  letI : Algebra k c.C := c.algebraC
  letI : Algebra k c.D := c.algebraD
  let L : Type := A[c.H] ⊗[k] c.C
  let U : Type := A[c.J] ⊗[k] (c.C ⊗[k] c.D)
  let eL : X ≃+* L := c.lower
  let eU : Y ≃+* U := c.upper
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : IsDomain c.C := c.domainC
  letI : IsDomain c.D := c.domainD
  letI : IsDomain (c.C ⊗[k] c.D) :=
    tensorProduct_isDomain_of_isAlgClosed (k := k) (A := c.C) (C := c.D)
  letI : IsDomain L :=
    tensorProduct_isDomain_of_isAlgClosed (k := k) (A := A[c.H]) (C := c.C)
  letI : IsDomain U :=
    tensorProduct_isDomain_of_isAlgClosed (k := k) (A := A[c.J]) (C := c.C ⊗[k] c.D)
  letI : UniqueFactorizationMonoid L :=
    eL.toMulEquiv.uniqueFactorizationMonoid inferInstance
  letI : UniqueFactorizationMonoid U :=
    eU.toMulEquiv.uniqueFactorizationMonoid inferInstance
  obtain ⟨hunit, hsq, hcommon⟩ :=
    splitValueStageTransition_divisorInputs c.lattice_le c.C c.D c.upper_fg
  exact divisorInputs_of_ringModels eL eU (Subring.inclusion hXY)
    (splitValueStageTransition c.lattice_le c.C c.D).toRingHom c.compatible hunit hsq hcommon



end Chart

/-- The global data needed for Theorem 12(v): cofinal factorial stages, compatible
split coordinate charts, and the initial one-variable Laurent stage. -/
structure SplitValueStageExhaustion (R : Type*) [CommRing R] [IsDomain R] where
  stage : ℕ → Subring R
  monotone : Monotone stage
  cover : ∀ x : R, ∃ n, x ∈ stage n
  [factorial : ∀ n, UniqueFactorizationMonoid (stage n)]
  adjacent : ∀ n, SplitValueStageChart (stage n) (stage (n + 1)) (monotone (Nat.le_succ n))
  initial : LaurentPolynomial k ≃+* stage 0

attribute [instance] SplitValueStageExhaustion.factorial

/-- The ambient fraction-unit quotient has a countably infinite integral basis. -/
theorem SplitValueStageExhaustion.fractionUnitQuotientEquivNat {R : Type*}
    [CommRing R] [IsDomain R] [Countable R] (e : SplitValueStageExhaustion R)
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] :
    Nonempty (FractionUnitQuotient R F ≃+ (ℕ →₀ ℤ)) := by
  letI : Infinite (PrimeAssociates (e.stage 0)) :=
    infinite_primeAssociates_of_laurentPolynomialEquiv e.initial
  letI (n : ℕ) : Countable (PrimeAssociates (e.stage n)) := by
    letI : Countable (e.stage n) :=
      (show Function.Injective (fun a : e.stage n => (a : R)) from Subtype.val_injective).countable
    infer_instance
  exact nonempty_nestedFractionUnitQuotientEquivNat e.stage e.monotone F e.cover
    (fun n => (e.adjacent n).divisorInputs.1)
    (fun n => (e.adjacent n).divisorInputs.2.1)
    (fun n => (e.adjacent n).divisorInputs.2.2)

/-- The broad value-field conclusion of Theorem 12(v) from factorial split stages. -/
theorem wideMaximalAbelianContinuousEquiv_of_splitStages
    (e : SplitValueStageExhaustion WideE.valueSubring) :
    let F := FractionRing WideE.valueSubring
    let A := maximalAbelianSubfield F (AlgebraicClosure F)
    Nonempty ((A ≃ₐ[F] A) ≃ₜ* Multiplicative (ℕ → ProfiniteInteger)) := by
  letI : Countable WideE.valueSubring := wideValueSubring_countable
  exact wideMaximalAbelianContinuousEquiv
    (e.fractionUnitQuotientEquivNat (FractionRing WideE.valueSubring))

/-- The same abelian Galois conclusion for the strict value field, from its own stages. -/
theorem strictMaximalAbelianContinuousEquiv_of_splitStages
    (e : SplitValueStageExhaustion StrictEUnit.strictEValueSubring) :
    let F := FractionRing StrictEUnit.strictEValueSubring
    let A := maximalAbelianSubfield F (AlgebraicClosure F)
    Nonempty ((A ≃ₐ[F] A) ≃ₜ* Multiplicative (ℕ → ProfiniteInteger)) := by
  letI : Countable StrictEUnit.strictEValueSubring := strictValueSubring_countable
  obtain ⟨q⟩ := e.fractionUnitQuotientEquivNat (FractionRing StrictEUnit.strictEValueSubring)
  exact subringComplex_fraction_maximalAbelianContinuousEquiv StrictEUnit.strictEValueSubring
    exponentialAlgebra_le_strict WideE.isUnit_strictEValueSubring_iff_algebraicScalarExp q

end EValuesFactorization

