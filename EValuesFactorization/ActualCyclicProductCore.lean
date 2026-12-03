import EValuesFactorization.MarkedKummerComponentChart
import EValuesFactorization.MarkedComponentResidualProduct
import EValuesFactorization.MarkedProductComponents
import WideE.Basic

/-! The marked finite semidirect quotient over the Laurent line is the
product of its original Kummer component and its connected factor. -/

open scoped TensorProduct WideE

namespace EValuesFactorization

open WideE LaurentPolynomial

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

variable {S H D ι : Type} [CommRing S] [CommRing H] [CommRing D] [Fintype ι] [DecidableEq ι]
  [Algebra κ S] [Algebra R S] [IsScalarTower κ R S]
  [HopfAlgebra κ H] [HopfAlgebra κ D] [Algebra.Smooth κ D]
  [ConnectedSpace (PrimeSpectrum D)] [IsAlgClosed κ] {q : ℕ}

local notation "Q" => KummerExtension κ q

set_option maxHeartbeats 1300000 in
/-- The Kummer generator fixes the component map, and Pianzola's section
trivializes the connected residual torsor over that exact component.
The product uses the prescribed connected-group projection. -/
theorem exists_actualCyclicResidualProduct_of_pianzola
    (hPianzola : PianzolaForKummerAlgebras κ)
    (T : AffineHopfTorsor κ R S H) (u : H ≃ₐ[κ] (ι → D))
    (ix : ι ≃ Fin q) (i : ι) (π : H →ₐc[κ] D) (hπ : ∀ a, π a = u a i)
    (f : Q →ₐ[R] S) (hf : Function.Injective f)
    (hq : 0 < q) (ζ : κ) (hζ : IsPrimitiveRoot ζ q)
    (hβ : letI := T.group_finiteType
      T.coaction (f (KummerExtension.power κ q 1)) =
        f (KummerExtension.power κ q 1) ⊗ₜ[κ]
          (productComponentHopfPresentation u).inclusion (fun j => ζ ^ (ix j).val)) :
    ∃ e : S ≃ₐ[κ] Q ⊗[κ] D,
      (∀ a, e (f a) = a ⊗ₜ[κ] (1 : D)) ∧
      ∀ a, productConstantCoaction κ Q D (e a) =
        Algebra.TensorProduct.map e.toAlgHom (π : H →ₐ[κ] D) (T.coaction a) := by
  letI := T.group_finiteType
  let G := productComponentHopfPresentation u
  let J := G.IdentityComponent
  letI : HopfAlgebra κ J := G.identityHopf
  obtain ⟨c, hc⟩ := exists_equiv_markedKummerComponentQuotient T G ix f hf hq ζ hζ hβ
  obtain ⟨v, hv⟩ := exists_equiv_productIdentityComponent u i π hπ
  have hSmooth : Algebra.Smooth κ J := Algebra.Smooth.of_equiv v.symm.toAlgEquiv
  obtain ⟨g, hg⟩ := exists_markedComponentResidualProduct hPianzola hq T G hSmooth f c hc
  let e := g.trans (Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[κ] Q) v.toAlgEquiv)
  let w : Q ⊗[κ] J →ₐ[κ] Q ⊗[κ] D :=
    Algebra.TensorProduct.map (AlgHom.id κ Q) v.toAlgEquiv.toAlgHom
  refine ⟨e, ?_, ?_⟩
  · intro a
    change w (g (f a)) = a ⊗ₜ[κ] (1 : D)
    rw [hg.1, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  · intro a
    change productConstantCoaction κ Q D (w (g a)) =
      Algebra.TensorProduct.map (w.comp g.toAlgHom) (π : H →ₐ[κ] D) (T.coaction a)
    have hMap : (Algebra.TensorProduct.map w v.toAlgEquiv.toAlgHom).comp
        (Algebra.TensorProduct.map g.toAlgHom G.identityQuotient) =
        Algebra.TensorProduct.map (w.comp g.toAlgHom) (π : H →ₐ[κ] D) := by
      rw [← Algebra.TensorProduct.map_comp, show v.toAlgEquiv.toAlgHom.comp G.identityQuotient =
        (π : H →ₐ[κ] D) from AlgHom.ext hv]
    calc
      _ = Algebra.TensorProduct.map w v.toAlgEquiv.toAlgHom (productConstantCoaction κ Q J (g a)) :=
        productConstantCoaction_natural (AlgHom.id κ Q) v.toBialgHom (g a)
      _ = _ := by
        rw [hg.2 a]
        exact DFunLike.congr_fun hMap (T.coaction a)

end EValuesFactorization
