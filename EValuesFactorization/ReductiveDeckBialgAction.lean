import EValuesFactorization.ReductiveQuotientCharacteristicPoints

/-! The literal deck automorphisms act regularly on the same actual
reductive quotient. -/

noncomputable section

open Function WideE

namespace EValuesFactorization

universe u v

variable {k H : Type u} {C : Type v} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H] [Group C]

omit [CharZero k] [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
/-- The differential of the identity affine group map is the identity. -/
theorem hopfInvariantDerivationsMap_id_apply (x : hopfInvariantDerivations k H) :
    hopfInvariantDerivationsMap (BialgHom.id k H) x = x := by
  apply hopfInvariantDerivations_ext
  intro a
  exact hopfInvariantDerivationsMap_counit (BialgHom.id k H) x a

omit [CharZero k] [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
/-- Every real deck step has bijective Lie differential, as seen by
applying the differential to the two inverse deck steps. -/
theorem bijective_hopfDeck_differential
    (B : C → H →ₐc[k] H) (hOne : B 1 = BialgHom.id k H)
    (hMul : ∀ a b, B (a * b) = (B b).comp (B a)) (c : C) :
    Bijective (hopfInvariantDerivationsMap (B c)) := by
  let g (t : C) := hopfInvariantDerivationsMap (B t)
  have hInv (a b : C) (h : a * b = 1) (x : hopfInvariantDerivations k H) : g a (g b x) = x := by
    change hopfInvariantDerivationsMap (B a) (hopfInvariantDerivationsMap (B b) x) = x
    rw [← hopfInvariantDerivationsMap_comp_apply, ← hMul, h, hOne]
    exact hopfInvariantDerivationsMap_id_apply x
  have hl : LeftInverse (g c⁻¹) (g c) := hInv c⁻¹ c (inv_mul_cancel c)
  exact ⟨hl.injective, fun x => ⟨g c⁻¹ x, hInv c c⁻¹ (mul_inv_cancel c) x⟩⟩

set_option maxHeartbeats 1300000 in
/-- The original deck pullback descends through the actual reductive
quotient and preserves its inverse and composition laws. -/
theorem exists_reductiveDeckBialgAction
    (Q : UnitriangularKernelQuotient k H) (hQ : Q.HasReductiveMatrixData)
    (B : C → H →ₐc[k] H) (hOne : B 1 = BialgHom.id k H)
    (hMul : ∀ a b, B (a * b) = (B b).comp (B a)) :
    letI := Q.isHopf.hopfAlgebra
    ∃ B' : C → Q.base →ₐc[k] Q.base,
      (∀ a, Q.projection.comp (B' a) = (B a).comp Q.projection) ∧
      B' 1 = BialgHom.id k Q.base ∧ ∀ a b, B' (a * b) = (B' b).comp (B' a) := by
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  choose B' hB using fun a => Q.exists_reductiveQuotientBialgMap hQ (B a)
    (bijective_hopfDeck_differential B hOne hMul a).surjective
  have hCancel {f g : Q.base →ₐc[k] Q.base} (h : Q.projection.comp f = Q.projection.comp g) : f = g :=
    BialgHom.ext fun x => Q.projection_injective (DFunLike.congr_fun h x)
  refine ⟨B', hB, ?_, ?_⟩
  · apply hCancel
    rw [hB, hOne, BialgHom.id_comp, BialgHom.comp_id]
  · intro a b
    apply hCancel
    rw [hB, hMul, BialgHom.comp_assoc (B b), ← hB a, ← BialgHom.comp_assoc (B b), ← hB b,
      BialgHom.comp_assoc]

end EValuesFactorization
