import EValuesFactorization.BigCellFactorTranslations

/-! Torus translation on the chart follows from conjugation inside the
first factor. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H A B D C K : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D]
  [CommRing C] [HopfAlgebra k C] [Field K] [Algebra k K]

local notation "T" => ((A ⊗[k] D) ⊗[k] C)

set_option maxHeartbeats 1300000 in
/-- The first-factor conjugation identity implies a lift of the prescribed
torus translation on the extended chart's function field. -/
theorem torusFactor_mem_liftedTranslations_of_factorConjugation
    [IsDomain T] [Algebra T K] [IsScalarTower k T K] [IsFractionRing T K]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐc[k] D) (p : D →ₐ[k] k) (α : A ≃ₐ[k] A) :
    let c := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D)) (AlgHom.id k C)
    let P := c.comp (tripleHopfProduct πL πD πU)
    let p₀ := (p.comp (i : B →ₐ[k] D)).comp (πD : H →ₐ[k] B)
    let pA := (Algebra.ofId k A).comp p₀
    letI : Group (H →ₐ[k] A) := hopfPointGroup
    α.toAlgHom.comp (πL : H →ₐ[k] A) = pA * (πL : H →ₐ[k] A) * pA⁻¹ →
    p₀ ∈ subgroupOfLiftedTranslations ((IsScalarTower.toAlgHom k T K).comp P) := by
  intro c P p₀ pA
  letI : Group (H →ₐ[k] A) := hopfPointGroup
  intro hα
  apply torusFactor_mem_liftedTranslations (K := K) πL πD πU i p α
  letI : Group (H →ₐ[k] T) := hopfPointGroup (k := k) (H := H) (A := T)
  let l : A →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let pT := (Algebra.ofId k T).comp p₀
  let u : H →ₐ[k] A := πL
  let L : (H →ₐ[k] A) →* (H →ₐ[k] T) := {
    toFun := l.comp
    map_one' := hopfPointOne_postcompose (k := k) (H := H) l
    map_mul' := fun a b => hopfPointMul_postcompose (k := k) (H := H) (A := A) (B := T) l a b }
  have hConst : L pA = pT := AlgHom.ext fun x => l.commutes (p₀ x)
  have h := congrArg L hα
  rw [map_mul L, map_mul L, map_inv L, hConst] at h
  change L (α.toAlgHom.comp u) * pT = pT * L u
  rw [h, mul_assoc (pT * L u) pT⁻¹ pT, inv_mul_cancel, mul_one]

end EValuesFactorization
