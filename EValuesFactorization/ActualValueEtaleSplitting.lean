import EValuesFactorization.ActualScalarUnitRoots
import EValuesFactorization.ActualValueSplitStages
import EValuesFactorization.EtaleBigCellUnitRoots
import EValuesFactorization.ExponentialStageBigCell
import EValuesFactorization.NormalStageUnion

/-! Splitting finite étale algebras over the actual strict and broad value rings. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

set_option maxHeartbeats 1500000 in
/-- A finite étale algebra descended from a Laurent chart splits if the
fraction field of the base contains roots of the chart's units. -/
private theorem splitFiniteEtale_of_stageUnitRoots
    {k A E C D : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] [Algebra k A]
    [CommRing E] [IsDomain E] [IsIntegrallyClosed E] [Algebra A E]
    [CommRing C] [Algebra A C] [Module.Finite A C] [Algebra.Etale A C]
    [CommRing D] [Algebra E D] [Module.Finite E D] [Algebra.Etale E D]
    (hBigCell : HasLaurentBigCell k A) (hInj : Function.Injective (algebraMap A E))
    (hRoots : ∀ (m : ℕ), 0 < m → ∀ u : Aˣ, ∃ w : E, w ^ m = algebraMap A E (u : A))
    (e : (E ⊗[A] C) ≃ₐ[E] D) :
    ∃ q : ℕ, Nonempty (D ≃ₐ[E] (Fin q → E)) := by
  letI : Module.Flat A C := etale_flat_of_isNoetherianRing
  letI : Module.Flat E D := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  let F := FractionRing A
  let K := FractionRing E
  have hj : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A E K]
    exact (IsFractionRing.injective E K).comp hInj
  letI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hj
  letI : Algebra F K := FractionRing.liftAlgebra A K
  letI : IsScalarTower A F K := FractionRing.isScalarTower_liftAlgebra A K
  obtain ⟨ι, finite, ⟨f⟩⟩ := hBigCell.finiteEtale_splitGeneric_of_unitRoots (D := C) (F := F)
    (fun m hm u => by
      obtain ⟨w, hw⟩ := hRoots m hm u
      exact ⟨algebraMap E K w, (map_pow _ _ _).symm.trans (congrArg (algebraMap E K) hw)⟩)
  letI : Fintype ι := finite
  let a := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm
  let b := Algebra.TensorProduct.cancelBaseChange A E K K C
  let c : (ι → K) ≃ₐ[K] (Fin (Fintype.card ι) → K) :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.piCongrLeft' (fun _ : ι => K) (Fintype.equivFin ι))
      (fun _ => rfl)
  exact ⟨Fintype.card ι, ⟨splitFiniteEtaleOfGenericFiber_of_flat (a.trans (b.trans (f.trans c)))⟩⟩

private theorem exists_finiteEtale_model
    {E D : Type} [CommRing E] [CommRing D] [Algebra E D] [Module.Finite E D] [Algebra.Etale E D]
    (U : ℕ → Subring E) (hMono : Monotone U) (hUnion : (⨆ n, U n) = ⊤)
    (hFlat : ∀ n, Module.FaithfullyFlat (U n) E) :
    ∃ (n : ℕ) (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (scalars : Algebra (U n) C),
        letI : Algebra (U n) C := scalars
        Module.Finite (U n) C ∧ Algebra.Etale (U n) C ∧ Nonempty ((E ⊗[U n] C) ≃ₐ[E] D) := by
  obtain ⟨n, _, _, rel, hFinite, hEtale, e⟩ := exists_finiteEtale_algebra_stage U hMono hUnion hFlat D
  exact ⟨n, algebraOfPolynomialRelations rel, inferInstance, inferInstance, hFinite, hEtale, e⟩

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualEtaleSplitCoefficients : Algebra k B := exponentialAlgebra.algebra
local instance actualEtaleSplitGroundClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- Every finite étale algebra over the actual value ring is a finite
product of copies of that ring. -/
theorem HasActualValueStageTower.finiteEtale_split
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB)
    (hUnits : ∀ u : Eˣ, IsAlgebraicScalarExp ((u : E) : ℂ))
    (D : Type) [CommRing D] [Algebra E D] [Module.Finite E D] [Algebra.Etale E D] :
    ∃ q : ℕ, Nonempty (D ≃ₐ[E] (Fin q → E)) := by
  letI : Algebra B E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Countable k := algebraicComplex_countable
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let hF := V.factors.factor_geometricallyFactorial
  let U := T.splitExhaustion hF
  have hUnion : (⨆ n, U.stage n) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ := U.cover x
    exact (le_iSup U.stage n) hn
  letI : IsIntegrallyClosed E :=
    isIntegrallyClosed_of_subring_exhaustion U.stage U.monotone U.cover fun _ =>
      UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨n, C, ring, scalars, hFinite, hEtale, ⟨e⟩⟩ :=
    exists_finiteEtale_model U.stage U.monotone hUnion U.faithfullyFlat (D := D)
  let A := U.stage n
  letI : CommRing C := ring
  letI : Algebra A C := scalars
  letI : Algebra k A := (T.stage n).algebra
  letI : Algebra.FiniteType k A := T.stage_finiteType hF n
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : Module.Finite A C := hFinite
  letI : Algebra.Etale A C := hEtale
  have hRoots (m : ℕ) (hm : 0 < m) (u : Aˣ) : ∃ w : E, w ^ m = algebraMap A E (u : A) :=
    exists_actualValue_pow_eq_of_scalarUnits hB hUnits m hm (Units.map (algebraMap A E).toMonoidHom u)
  have hc : HasLaurentBigCell k A := T.stage_hasLaurentBigCell n
  exact splitFiniteEtale_of_stageUnitRoots (C := C) hc Subtype.val_injective hRoots e

set_option synthInstance.maxHeartbeats 165000 in
/-- Every finite étale algebra over the strict E-value ring splits. -/
theorem strict_finiteEtale_split
    (D : Type) [CommRing D] [Algebra strictNumericalValueAlgebra D]
    [Module.Finite strictNumericalValueAlgebra D] [Algebra.Etale strictNumericalValueAlgebra D] :
    ∃ q : ℕ, Nonempty (D ≃ₐ[strictNumericalValueAlgebra] (Fin q → strictNumericalValueAlgebra)) :=
  strict_valueStageTower.finiteEtale_split
    (fun u => (isUnit_strictEValueSubring_iff_algebraicScalarExp
      (u : strictNumericalValueAlgebra)).mp u.isUnit) D

set_option synthInstance.maxHeartbeats 165000 in
/-- Every finite étale algebra over the broad E-value ring splits. -/
theorem wide_finiteEtale_split
    (D : Type) [CommRing D] [Algebra wideNumericalValueAlgebra D]
    [Module.Finite wideNumericalValueAlgebra D] [Algebra.Etale wideNumericalValueAlgebra D] :
    ∃ q : ℕ, Nonempty (D ≃ₐ[wideNumericalValueAlgebra] (Fin q → wideNumericalValueAlgebra)) :=
  wide_valueStageTower.finiteEtale_split
    (fun u => (isUnit_valueSubring_iff_algebraicScalarExp
      (u : wideNumericalValueAlgebra)).mp u.isUnit) D

end

end EValuesFactorization
