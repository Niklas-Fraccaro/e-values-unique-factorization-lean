import EValuesFactorization.FractionGaussRootMap

/-! Field-valued Gauss updates act on the covering function field. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Polynomial TensorProduct

variable {k H A B C W K : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing C] [HopfAlgebra k C] [AddCommGroup W] [Field K] [Algebra k K]

local notation "D" => AddMonoidAlgebra k W
local notation "S" => ((A ⊗[k] D) ⊗[k] C)

set_option maxHeartbeats 1500000 in
/-- A Gauss update valid on the enlarged chart over the coefficient field
gives lifts of the entire polynomial root family on the covering fraction field. -/
theorem rootPolynomial_le_liftedTranslations_of_gaussUpdate
    {H' : Type*} [CommRing H'] [IsDomain S]
    [Algebra H H'] [Algebra H' S] [Algebra.IsIntegral H' S]
    [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]
    (d : H) [IsLocalization.Away d H'] (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐ[k] D) (chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    (ξ : A) (hξ : Bialgebra.counitAlgHom k A ξ = 0) (ν : W →+ ℤ) (γ : C →ₐ[k] k[X])
    (hAdd : let x (t : k) := ((Polynomial.aeval t).comp γ).comp (πU : H →ₐ[k] C)
      ∀ a b, hopfPointMul (x a) (x b) = x (a + b))
    (hZero : ((Polynomial.aeval (0 : k)).comp γ).comp (πU : H →ₐ[k] C) = hopfPointOne)
    (hUpdate : ∀ (L : A →ₐ[k] K) (M : D →ₐ[k] K) (R : C →ₐ[k] K) (a : K) (v : Kˣ),
      (v : K) = 1 + a * L ξ →
      ∃ (L' : A →ₐ[k] K) (R' : C →ₐ[k] K), L' ξ = L ξ / ↑v ∧
        hopfPointMul (((Polynomial.aeval a).comp γ).comp (πU : H →ₐ[k] C))
          ((tripleChartPoint L (M.comp i) R).comp (tripleHopfProduct πL πD πU)) =
        (tripleChartPoint L' ((hopfPointMul (latticeCorootPoint ν v) M).comp i) R').comp
          (tripleHopfProduct πL πD πU)) :
    let c := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)
    let P := c.comp (tripleHopfProduct πL πD πU)
    let j₀ := (IsScalarTower.toAlgHom k S K).comp P
    (∀ y : H, algebraMap H' S (algebraMap H H' y) = P y) → Injective j₀ →
    Set.range (fun t : k => ((Polynomial.aeval t).comp γ).comp (πU : H →ₐ[k] C)) ⊆
      (subgroupOfLiftedTranslations j₀ : Set (H →ₐ[k] k)) := by
  intro c P j₀ hAlgebra hInj
  let j := IsScalarTower.toAlgHom k S K
  let x (t : k) := ((Polynomial.aeval t).comp γ).comp (πU : H →ₐ[k] C)
  let l : A →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let m : D →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let r : C →ₐ[k] S := Algebra.TensorProduct.includeRight
  let L := j.comp l
  let M := j.comp m
  let R := j.comp r
  have hTensor : tripleChartPoint L M R = j := tripleChartPoint_of_algHom j
  have hGeneric : (tripleChartPoint L (M.comp i) R).comp (tripleHopfProduct πL πD πU) = j₀ := by
    rw [← tripleChartPoint_comp_middle, hTensor, AlgHom.comp_assoc] <;> rfl
  refine rootFamily_le_subgroupOfLiftedTranslations d πL πD πU i chart hChart ξ hξ ν x hAdd hZero
    hAlgebra hInj ?_
  intro a v hv
  obtain ⟨L', R', hL', h⟩ := hUpdate L M R (algebraMap k K a) v hv
  have hx : (Algebra.ofId k K).comp (x a) =
      ((Polynomial.aeval (algebraMap k K a)).comp γ).comp (πU : H →ₐ[k] C) := by
    change (Algebra.ofId k K).comp (((Polynomial.aeval a).comp γ).comp (πU : H →ₐ[k] C)) = _
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← Polynomial.aeval_algHom] <;> rfl
  refine ⟨L', R', hL', ?_⟩
  change hopfPointMul ((Algebra.ofId k K).comp (x a)) j₀ =
    (tripleChartPoint L' ((hopfPointMul (latticeCorootPoint ν v) M).comp i) R').comp
      (tripleHopfProduct πL πD πU)
  rw [hx, ← hGeneric]
  exact h

end

end EValuesFactorization
