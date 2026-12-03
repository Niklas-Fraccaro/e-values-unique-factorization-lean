import EValuesFactorization.CoverBaseChangeEquivalence
import EValuesFactorization.MarkedKummerResidualProduct
import WideE.ResidualConnectedReduction

/-! The residual section is over the very same marked component algebra. -/

open scoped TensorProduct WideE

namespace EValuesFactorization

open WideE LaurentPolynomial

universe u
attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

variable {k S H : Type u} [Field k] [IsAlgClosed k] [CommRing S] [CommRing H]
  [Algebra k S] [Algebra (LaurentPolynomial k) S] [IsScalarTower k (LaurentPolynomial k) S] [HopfAlgebra k H]
  {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => KummerExtension k q

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The marked component model selects the actual split residual product,
preserving both its base coordinates and its prescribed connected action. -/
theorem exists_markedComponentResidualProduct
    (hPianzola : PianzolaForKummerAlgebras k) (hq : 0 < q)
    (T : AffineHopfTorsor k R S H) (G : ComponentHopfPresentation k H)
    (hSmooth : letI := T.group_finiteType
      let J := G.IdentityComponent
      letI : HopfAlgebra k J := G.identityHopf
      Algebra.Smooth k J)
    (f : Q →ₐ[R] S) (c : Q ≃ₐ[R] componentTorsorQuotient T G)
    (hc : (componentTorsorQuotient T G).val.comp c.toAlgHom = f) :
    letI := T.group_finiteType
    let J := G.IdentityComponent
    letI := G.identityHopf
    ∃ e : S ≃ₐ[k] Q ⊗[k] J,
      (∀ a, e (f a) = a ⊗ₜ[k] (1 : J)) ∧
      ∀ a, productConstantCoaction k Q J (e a) =
        Algebra.TensorProduct.map e.toAlgHom G.identityQuotient (T.coaction a) := by
  letI := T.group_finiteType
  intro J
  letI : HopfAlgebra k J := G.identityHopf
  letI : Algebra.Smooth k J := hSmooth
  letI : ConnectedSpace (PrimeSpectrum J) := G.identityComponent_connected
  let L := componentTorsorQuotient T G
  letI : IsScalarTower k L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let U := identityComponentTorsor T G
  let b : L ≃ₐ[k] Q := c.symm.restrictScalars k
  letI : Algebra L Q := b.toRingHom.toAlgebra
  letI : IsScalarTower k L Q := IsScalarTower.of_algHom b.toAlgHom
  let V := U.baseChange (A := Q)
  obtain ⟨r, hr, hCo⟩ := affineCover_baseChange_equivalence U b
  obtain ⟨p, hp⟩ := exists_markedKummerResidualProduct hPianzola hq V
  let e := r.symm.trans (p.restrictScalars k)
  refine ⟨e, ?_, ?_⟩
  · intro a
    have hf : f a = (c a : S) := (DFunLike.congr_fun hc a).symm
    have hIncl : r.symm (f a) = (1 : Q) ⊗ₜ[L] (c a : S) := by
      rw [hf]
      exact DFunLike.congr_fun hr (c a : S)
    have hBal : b (c a) ⊗ₜ[L] (1 : S) = (1 : Q) ⊗ₜ[L] (c a : S) := by
      simpa only [Algebra.smul_def, mul_one] using
        (TensorProduct.smul_tmul («R» := L) (c a) (1 : Q) (1 : S))
    have hC : b (c a) = a := c.symm_apply_apply a
    rw [hC] at hBal
    change p (r.symm (f a)) = _
    rw [hIncl, ← hBal]
    exact p.commutes a
  · intro a
    have hu : U.coaction a = Algebra.TensorProduct.map (AlgHom.id k S) G.identityQuotient
        (T.coaction a) := rfl
    have hCo' : V.coaction (r.symm a) = Algebra.TensorProduct.map r.symm.toAlgHom (AlgHom.id k J)
        (U.coaction a) := by
      change V.coaction (r.symm.toAlgHom a) = _
      rw [hr]
      exact hCo a
    change productConstantCoaction k Q J (p (r.symm a)) =
      Algebra.TensorProduct.map e.toAlgHom G.identityQuotient (T.coaction a)
    rw [hp, hCo', hu, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp,
      AlgHom.id_comp]
    rfl

end EValuesFactorization
