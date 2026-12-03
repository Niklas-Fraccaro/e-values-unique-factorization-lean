import EValuesFactorization.CentralKummerDifferential

/-! The connected coaction on the central Kummer product is differential. -/

noncomputable section

namespace EValuesFactorization

open WideE StrictEUnit
open scoped TensorProduct

/-- Right translation of the constant group factor of a product. -/
def productConstantCoaction (k B H : Type*) [CommRing k] [CommRing B] [CommRing H]
    [Algebra k B] [HopfAlgebra k H] : B ⊗[k] H →ₐ[k] (B ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k B H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k H))

@[simp] theorem productConstantCoaction_tmul {k B H : Type*} [CommRing k] [CommRing B] [CommRing H]
    [Algebra k B] [HopfAlgebra k H] (a : B) (b : H) :
    productConstantCoaction k B H (a ⊗ₜ[k] b) = (Algebra.TensorProduct.assoc k B H H).symm
      (a ⊗ₜ[k] Bialgebra.comulAlgHom k H b) := by
  rw [productConstantCoaction, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

/-- A product map with a Hopf map in its second component respects the
connected right translation. -/
theorem productConstantCoaction_natural
    {k B C H J : Type*} [CommRing k] [CommRing B] [CommRing C] [CommRing H] [CommRing J]
    [Algebra k B] [Algebra k C] [HopfAlgebra k H] [HopfAlgebra k J]
    (g : B →ₐ[k] C) (j : H →ₐc[k] J) (z : B ⊗[k] H) :
    productConstantCoaction k C J (Algebra.TensorProduct.map g (j : H →ₐ[k] J) z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map g (j : H →ₐ[k] J)) (j : H →ₐ[k] J)
        (productConstantCoaction k B H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a h =>
    rw [Algebra.TensorProduct.map_tmul, productConstantCoaction_tmul, productConstantCoaction_tmul]
    have hΔ : Bialgebra.comulAlgHom k J ((j : H →ₐ[k] J) h) =
        Algebra.TensorProduct.map (j : H →ₐ[k] J) (j : H →ₐ[k] J) (Bialgebra.comulAlgHom k H h) := by
      exact AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom j).symm h
    rw [hΔ]
    generalize Bialgebra.comulAlgHom k H h = v
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
    | tmul b c =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.assoc_symm_tmul]

local notation "k₀" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k₀

set_option maxHeartbeats 2400000 in
/-- The unique differential lift on the central Kummer product remains
invariant under right translation by its connected group. -/
theorem centralKummerProduct_coaction_differential
    {Q H : Type} [CommRing Q] [CommRing H] [HopfAlgebra k₀ Q] [HopfAlgebra k₀ H]
    [Algebra Q H] [IsScalarTower k₀ Q H] [Module.Finite Q H] [Algebra.Etale Q H]
    (j : Q →ₐc[k₀] H) (hj : (j : Q →ₐ[k₀] H) = IsScalarTower.toAlgHom k₀ Q H)
    (q e : ℕ) (he : 0 < e)
    (δ : Derivation k₀ (R ⊗[k₀] Q) (R ⊗[k₀] Q)) (D : Derivation k₀ (R ⊗[k₀] H) (R ⊗[k₀] H))
    (hδ : ∀ a, tensorDerivation δ (productConstantCoaction k₀ R Q a) =
      productConstantCoaction k₀ R Q (δ a))
    (hD : ∀ a, D (Algebra.TensorProduct.map (kummerAlgHom k₀ e) (j : Q →ₐ[k₀] H) a) =
      Algebra.TensorProduct.map (kummerAlgHom k₀ e) (j : Q →ₐ[k₀] H) (δ a)) :
    ∀ a, tensorDerivation D (productConstantCoaction k₀ R H a) = productConstantCoaction k₀ R H (D a) := by
  let T := R ⊗[k₀] Q
  let S := R ⊗[k₀] H
  let g := kummerAlgHom k₀ e
  let f := Algebra.TensorProduct.map g (IsScalarTower.toAlgHom k₀ Q H)
  letI : Algebra T S := f.toAlgebra
  letI : IsScalarTower k₀ T S := IsScalarTower.of_algHom f
  letI : Algebra.Etale T S := (centralKummerProduct_finiteEtale (A := Q) (B := H) q e he).2
  refine differential_coverCoaction_of_equivariant_unramified_lift («R» := T) (S := S)
    (productConstantCoaction k₀ R Q) (productConstantCoaction k₀ R H) (j : Q →ₐ[k₀] H) δ D ?_ hδ ?_
  · intro a
    change D (f a) = f (δ a)
    simpa only [hj] using hD a
  · intro a
    change productConstantCoaction k₀ R H (f a) = Algebra.TensorProduct.map f (j : Q →ₐ[k₀] H)
      (productConstantCoaction k₀ R Q a)
    simpa only [hj] using productConstantCoaction_natural g j a

end EValuesFactorization
