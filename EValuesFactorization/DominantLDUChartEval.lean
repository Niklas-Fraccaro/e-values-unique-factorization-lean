import EValuesFactorization.DominantLDUChart

/-! The leading-minor chart is compatible with the original multiplication map. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix

variable {k A B ι β : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Fintype ι] [DecidableEq ι] [LinearOrder β]

/-- The chart restricts to the original multiplication map on unlocalized coordinates. -/
theorem dominantLDUChart_algebraMap
    (w : ι → β) (f : A →ₐ[k] B) (hf : Injective f) (M : (Matrix ι ι A)ˣ)
    (L D U : (Matrix ι ι B)ˣ)
    (hM : M.val.map f = L.val * D.val * U.val)
    (hL : L.val.BlockTriangular (OrderDual.toDual ∘ w))
    (hL₁ : ∀ i j, w i = w j → L.val i j = (1 : Matrix ι ι B) i j)
    (hD : ∀ i j, w i ≠ w j → D.val i j = 0)
    (hU : U.val.BlockTriangular w)
    (hU₁ : ∀ i j, w i = w j → U.val i j = (1 : Matrix ι ι B) i j)
    (hGen : ∀ S : Subalgebra k B, (∀ i j, L.val i j ∈ S) → (∀ i j, D.val i j ∈ S) →
      (∀ i j, D.val⁻¹ i j ∈ S) → (∀ i j, U.val i j ∈ S) → S = ⊤)
    (x : A) :
    dominantLDUChart w f hf M L D U hM hL hL₁ hD hU hU₁ hGen
      (algebraMap A (Localization.Away (blockLeadingDetProduct w M.val)) x) = f x := by
  simp only [dominantLDUChart, AlgEquiv.ofBijective_apply, localizationAwayUnitEval_algebraMap]

end

end EValuesFactorization
