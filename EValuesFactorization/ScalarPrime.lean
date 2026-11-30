import EValuesFactorization.Lattice
import EValuesFactorization.LaurentLattice
import EValuesFactorization.LocalizedFactorial
import EValuesFactorization.Stages
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The prime-element argument for the exponential coefficient algebra. -/

noncomputable section

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex
local instance (H : AddSubgroup k) : Algebra k (exponentialSubgroupAlgebra H) :=
  (exponentialSubgroupAlgebra H).algebra

/-- A finite exponent lattice algebra is a localization of a polynomial UFD. -/
theorem exponentialSubgroup_factorial (hindep : ExponentialIndependence)
    (H : AddSubgroup k) (hH : H.FG) : UniqueFactorizationMonoid (exponentialSubgroupAlgebra H) := by
  obtain ⟨n, ⟨e⟩⟩ := exponentialSubgroup_exists_integer_exponent_model H hH hindep
  letI := laurentLattice_isDomain (ι := Fin n) (R := k)
  exact e.toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_of_isLocalization (laurentMonomialDenominators (Fin n) k))

private theorem stage_reflects_unit (hindep : ExponentialIndependence)
    (classify : ∀ z : exponentialAlgebra, IsUnit z → WideE.IsAlgebraicScalarExp (z : ℂ))
    (H : AddSubgroup k) (x : exponentialSubgroupAlgebra H)
    (hu : IsUnit (⟨(x : ℂ), exponentialSubgroupAlgebra_le H x.property⟩ : exponentialAlgebra)) :
    IsUnit x := by
  classical
  obtain ⟨a, b, ha, ha0, hb, hval⟩ := classify _ hu
  let α : k := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let β : k := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  obtain ⟨p, hp⟩ := x.property
  let q := AddMonoidAlgebra.mapDomainAlgHom k k H.subtype p
  have hq : q = AddMonoidAlgebra.single β α := by
    apply exponentialEval_injective hindep
    rw [exponentialEval_single]
    exact hp.trans hval
  have hsupport : β ∈ (AddMonoidAlgebra.single β α).support := by
    apply Finsupp.mem_support_iff.mpr
    simpa using (show α ≠ 0 from fun h => ha0 (congrArg Subtype.val h))
  have hsub : β ∈ H :=
    (mem_addSubgroupAlgebra_iff H q).mp ⟨p, rfl⟩ (show β ∈ q.support by rw [hq]; exact hsupport)
  let γ : H := ⟨-β, H.neg_mem hsub⟩
  let y : exponentialSubgroupAlgebra H := ⟨a⁻¹ * Complex.exp (-b),
    ⟨AddMonoidAlgebra.single γ α⁻¹, by
      change exponentialEval (Finsupp.mapDomain H.subtype (Finsupp.single γ α⁻¹)) = _
      rw [Finsupp.mapDomain_single]
      change exponentialEval (AddMonoidAlgebra.single (γ : k) α⁻¹) = _
      rw [exponentialEval_single]
      rfl⟩⟩
  apply isUnit_of_mul_eq_one x y
  apply Subtype.ext
  change (x : ℂ) * (a⁻¹ * Complex.exp (-b)) = 1
  change (x : ℂ) = a * Complex.exp b at hval
  rw [hval, Complex.exp_neg, mul_mul_mul_comm, mul_inv_cancel₀ ha0,
    mul_inv_cancel₀ (Complex.exp_ne_zero b), one_mul]

private def exponentialStage (H : AddSubgroup k) : Subring exponentialAlgebra :=
  (exponentialSubgroupAlgebra H).toSubring.comap exponentialAlgebra.toSubring.subtype

private def exponentialStageEquiv (H : AddSubgroup k) :
    exponentialSubgroupAlgebra H ≃+* exponentialStage H where
  toFun x := ⟨⟨x.val, exponentialSubgroupAlgebra_le H x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

set_option synthInstance.maxHeartbeats 120000 in
/-- The scalar prime assertion once exponential independence and factoriality
of the finite Laurent lattice stages have been proved. -/
theorem prime_of_irreducible_exponential_of_factorial_stages
    (hindep : ExponentialIndependence)
    (classify : ∀ z : exponentialAlgebra, IsUnit z → WideE.IsAlgebraicScalarExp (z : ℂ))
    (factorial : ∀ H : AddSubgroup k, H.FG → UniqueFactorizationMonoid (exponentialSubgroupAlgebra H))
    {x : exponentialAlgebra} (hx : Irreducible x) : Prime x := by
  let A (H : {H : AddSubgroup k // H.FG}) := exponentialStage H.val
  apply prime_of_irreducible_of_factorialStages A _ _ _ hx
  · intro s
    obtain ⟨H, hH, hmem⟩ := exists_fg_exponentialSubgroupAlgebra
      (fun z : {z // z ∈ s} => z.val)
    exact ⟨⟨H, hH⟩, fun z hz => hmem ⟨z, hz⟩⟩
  · intro H
    exact (exponentialStageEquiv H.val).toMulEquiv.uniqueFactorizationMonoid
      (factorial H.val H.property)
  · intro H z hz
    let e := exponentialStageEquiv H.val
    exact (stage_reflects_unit hindep classify H.val (e.symm z) hz).map e

/-- With exponential independence and the unit classification, irreducibles in B are prime. -/
theorem prime_of_irreducible_exponential (hindep : ExponentialIndependence)
    (classify : ∀ z : exponentialAlgebra, IsUnit z → WideE.IsAlgebraicScalarExp (z : ℂ))
    {x : exponentialAlgebra} (hx : Irreducible x) : Prime x :=
  prime_of_irreducible_exponential_of_factorial_stages hindep classify
    (exponentialSubgroup_factorial hindep) hx

end EValuesFactorization
