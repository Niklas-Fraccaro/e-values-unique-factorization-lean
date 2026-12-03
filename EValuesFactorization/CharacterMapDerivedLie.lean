import EValuesFactorization.TorusCharacterRestriction
import EValuesFactorization.HopfInvariantDifferentialTransport
import EValuesFactorization.MultiplicativeTorusCoordinates

/-! A character map kills the actual derived Lie ideal of its domain
group, including the marked character tori. -/

noncomputable section

open LieAlgebra WideE

namespace EValuesFactorization

variable {k C H : Type*} [Field k] [CommRing C] [HopfAlgebra k C] [CommRing H] [HopfAlgebra k H]

/-- A Hopf coordinate algebra that is linearly spanned by its
grouplike units has an abelian invariant Lie algebra. -/
theorem hopfInvariantDerivations_lie_eq_zero_of_character_span
    (hSpan : Submodule.span k (Set.range fun u : normalizedGrouplikeUnits (k := k) (H := C) =>
      (u.val : C)) = ⊤)
    (x y : hopfInvariantDerivations k C) : ⁅x, y⁆ = 0 := by
  let d : C →ₗ[k] k :=
    (Bialgebra.counitAlgHom k C).toLinearMap.comp ((⁅x, y⁆ : hopfInvariantDerivations k C).val.toLinearMap)
  have h : (⊤ : Submodule k C) ≤ LinearMap.ker d := by
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro a ⟨u, rfl⟩
    exact LinearMap.mem_ker.mpr (characterDifferential_lie k u x y)
  apply hopfInvariantDerivations_ext
  intro a
  have hD := LinearMap.mem_ker.mp (h (show a ∈ (⊤ : Submodule k C) from Submodule.mem_top))
  change d a = Bialgebra.counitAlgHom k C ((0 : hopfInvariantDerivations k C).val a)
  rw [hD, show (0 : hopfInvariantDerivations k C).val a = 0 from rfl, map_zero]

/-- The literal character morphism kills every derived Lie direction. -/
theorem derivedSeries_le_kernel_of_character_span
    (c : C →ₐc[k] H)
    (hSpan : Submodule.span k (Set.range fun u : normalizedGrouplikeUnits (k := k) (H := C) =>
      (u.val : C)) = ⊤) :
    derivedSeries k (hopfInvariantDerivations k H) 1 ≤ (hopfInvariantDerivationsMap c).ker := by
  let g := hopfInvariantDerivations k H
  let f := hopfInvariantDerivationsMap c
  change ⁅(⊤ : LieIdeal k g), (⊤ : LieIdeal k g)⁆ ≤ f.ker
  apply (LieSubmodule.lie_le_iff _ _ _).mpr
  intro a _ b _
  apply LieHom.mem_ker.mpr
  rw [LieHom.map_lie]
  exact hopfInvariantDerivations_lie_eq_zero_of_character_span hSpan _ _

variable {Λ : Type*} [AddCommGroup Λ]

/-- In the additive presentation of the split character torus, the
monomial basis gives the required span by normalized characters. -/
theorem character_span_addMonoidAlgebra :
    Submodule.span k (Set.range fun u : normalizedGrouplikeUnits (k := k)
      (H := AddMonoidAlgebra k Λ) => (u.val : AddMonoidAlgebra k Λ)) = ⊤ := by
  let B : Basis Λ k (AddMonoidAlgebra k Λ) := Finsupp.basisSingleOne
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_mono
  rintro a ⟨g, rfl⟩
  refine ⟨hopfCharacterRestriction multiplicativeTorusToAdditiveBialgHom
    (splitTorusMonomial k (Multiplicative.ofAdd g)), ?_⟩
  change multiplicativeTorusToAdditiveBialgHom (MonoidAlgebra.single (Multiplicative.ofAdd g) 1) = _
  rw [multiplicativeTorusToAdditiveBialgHom_single]
  rfl

/-- Passage to the actual character kernel retains every derived tangent. -/
theorem derivedSeries_le_kernel_of_additive_characterMap
    (c : AddMonoidAlgebra k Λ →ₐc[k] H) :
    derivedSeries k (hopfInvariantDerivations k H) 1 ≤ (hopfInvariantDerivationsMap c).ker :=
  derivedSeries_le_kernel_of_character_span c character_span_addMonoidAlgebra

end EValuesFactorization
