import EValuesFactorization.CentralProductCoaction
import EValuesFactorization.KernelTorsorProduct
import WideE.PianzolaReduction

/-! Pianzola's section with the original component map and right coaction. -/

open scoped TensorProduct WideE

namespace EValuesFactorization

open WideE

section Section

universe u

variable {k B S H : Type u} [Field k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]

set_option maxHeartbeats 850000 in
/-- The product chart from a section respects the original right coaction. -/
theorem affineTorsorSectionProduct_equivariant (T : AffineHopfTorsor k B S H)
    (p : S →ₐ[B] B) (a : S) :
    let e := affineTorsorSectionProduct T p
    productConstantCoaction k B H (e a) =
      Algebra.TensorProduct.map (e.toAlgHom.restrictScalars k) (AlgHom.id k H) (T.coaction a) := by
  intro e
  let g := p.restrictScalars k
  let F : S ⊗[k] H →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.map g (AlgHom.id k H)
  let ρ := T.coaction.restrictScalars k
  have hE : e.toAlgHom.restrictScalars k = F.comp ρ := AlgHom.ext
    (affineTorsorSectionProduct_apply T p)
  have hCo : productConstantCoaction k S H (T.coaction a) =
      Algebra.TensorProduct.map ρ (AlgHom.id k H) (T.coaction a) := by
    apply (Algebra.TensorProduct.assoc k S H H).injective
    change (Algebra.TensorProduct.assoc k S H H)
      ((Algebra.TensorProduct.assoc k S H H).symm
        (Algebra.TensorProduct.map (AlgHom.id k S) (Bialgebra.comulAlgHom k H) (T.coaction a))) = _
    rw [AlgEquiv.apply_symm_apply]
    exact (T.coassociative a).symm
  have hNat : productConstantCoaction k B H (F (T.coaction a)) =
      Algebra.TensorProduct.map F (AlgHom.id k H) (productConstantCoaction k S H (T.coaction a)) :=
    productConstantCoaction_natural g (BialgHom.id k H) (T.coaction a)
  change productConstantCoaction k B H ((e.toAlgHom.restrictScalars k) a) =
    Algebra.TensorProduct.map (e.toAlgHom.restrictScalars k) (AlgHom.id k H) (T.coaction a)
  rw [hE, AlgHom.comp_apply]
  change productConstantCoaction k B H (F (T.coaction a)) = _
  rw [hNat, hCo, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

end Section

section Marked

universe u

variable {k S H : Type u} [Field k] [CommRing S] [CommRing H] [Algebra k S] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The connected residual torsor trivializes on the exact marked Kummer
base, keeping its section chart over that base and its original coaction. -/
theorem exists_markedKummerResidualProduct {q : ℕ}
    [Algebra (KummerExtension k q) S] [IsScalarTower k (KummerExtension k q) S]
    (hPianzola : PianzolaForKummerAlgebras k) (hq : 0 < q)
    (T : AffineHopfTorsor k (KummerExtension k q) S H) :
    ∃ e : S ≃ₐ[KummerExtension k q] KummerExtension k q ⊗[k] H,
      ∀ a, productConstantCoaction k (KummerExtension k q) H (e a) =
        Algebra.TensorProduct.map (e.toAlgHom.restrictScalars k)
          (AlgHom.id k H) (T.coaction a) := by
  obtain ⟨p⟩ := hPianzola q hq H S T
  exact ⟨affineTorsorSectionProduct T p, affineTorsorSectionProduct_equivariant T p⟩

end Marked

end EValuesFactorization
