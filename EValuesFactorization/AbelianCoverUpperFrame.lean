import EValuesFactorization.ActualUpperTorsor
import EValuesFactorization.AffineCoverKernelTorsor

/-! Compatible differential frames for equivariant covers with finite abelian kernel. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k

set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- The literal equivariant cover supplies the same upper fundamental
frame for its original group and for the finite abelian covering kernel. -/
theorem ActualUpperTorsorData.nonempty_of_equivariantCover
    {A S J G : Type} [CommRing A] [CommRing S] [CommRing J] [CommRing G]
    [Algebra k A] [Algebra k S] [Algebra R A] [Algebra R S]
    [IsScalarTower k R A] [IsScalarTower k R S] [IsAlgClosed k]
    [HopfAlgebra k J] [HopfAlgebra k G]
    (T : AffineHopfTorsor k R A J) (U : AffineHopfTorsor k R S G)
    (i : A →ₐ[R] S) (j : J →ₐc[k] G)
    (hEquiv : ∀ a, U.coaction (i a) =
      Algebra.TensorProduct.map (i.restrictScalars k) (j : J →ₐ[k] G) (T.coaction a))
    (hFlat : letI : Algebra A S := i.toAlgebra; Module.FaithfullyFlat A S)
    (D : Derivation k S S) (hD : ∀ a, tensorDerivation D (U.coaction a) = U.coaction (D a))
    (hFinite : Module.Finite k (G ⧸ hopfKernelIdeal j))
    (hAbelian :
      let K := G ⧸ hopfKernelIdeal j
      letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
      ∀ a b : K →ₐ[k] k, hopfPointMul a b = hopfPointMul b a) :
    letI : Algebra A S := i.toAlgebra
    letI : IsScalarTower k A S := IsScalarTower.of_algHom (i.restrictScalars k)
    Nonempty (ActualUpperTorsorData (A := A) D (U.coaction.restrictScalars k)) := by
  let K := G ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : Module.Finite k K := hFinite
  letI : Algebra A S := i.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom (i.restrictScalars k)
  letI : Algebra.FiniteType k G := U.group_finiteType
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing k
  obtain ⟨V, hV⟩ := exists_affineCoverKernelTorsor T U i j hEquiv hFlat
  let π := Ideal.Quotient.mkₐ k (hopfKernelIdeal j)
  let ρ := U.coaction.restrictScalars k
  let ρK := V.coaction.restrictScalars k
  have hK (a : S) : Algebra.TensorProduct.map (AlgHom.id k S) π (ρ a) = ρK a := (hV a).symm
  have hDₖ := coverCoaction_restrict_differential D ρ hD π ρK hK
  have hρ (a : S) : Algebra.TensorProduct.map (AlgHom.id k S) (AlgHom.id k G) (ρ a) = ρ a := by
    rw [Algebra.TensorProduct.map_id]
    rfl
  obtain ⟨d, Z, W, Y, C, _, hGen, hDY, hY, hWY⟩ :=
    exists_absoluteCoverFrame_on_both_restrictions U D hD π (Ideal.Quotient.mkₐ_surjective k _)
      (AlgHom.id k G) Function.surjective_id ρK ρ hK hρ
  exact ActualUpperTorsorData.nonempty_of_compatibleFrame D ρ V hAbelian hDₖ Y C Z W hGen hDY hY hWY

end

end EValuesFactorization
