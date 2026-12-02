import EValuesFactorization.TorusCharacterRestriction
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A faithful restriction to a split torus makes the source character group a lattice. -/

namespace EValuesFactorization

noncomputable section

open WideE

variable {k H Λ : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommGroup Λ]

local notation "Γ" => normalizedGrouplikeUnits (k := k) (H := H)

/-- Restriction embeds the additive character group as an integer submodule of the torus lattice. -/
theorem exists_characterLatticeBasis_of_torus_restriction
    (f : H →ₐc[k] MonoidAlgebra k Λ) {n : ℕ} (b : Basis (Fin n) ℤ (Additive Λ))
    (hf : Function.Injective (splitTorusCharacterRestriction k f)) :
    ∃ m : ℕ, Nonempty (Basis (Fin m) ℤ (Additive Γ)) := by
  let ρ := (splitTorusCharacterRestriction k f).toAdditive.toIntLinearMap
  have hρ : Function.Injective ρ := hf
  letI : Module.Free ℤ (Additive Λ) := Module.Free.of_basis b
  letI : Module.Finite ℤ (Additive Λ) := Module.Finite.of_basis b
  letI : Module.Finite ℤ (Additive Γ) := Module.Finite.of_injective ρ hρ
  letI : NoZeroSMulDivisors ℤ (Additive Γ) :=
    Function.Injective.noZeroSMulDivisors ρ hρ ρ.map_zero ρ.map_smul
  letI : Module.Free ℤ (Additive Γ) := Module.free_of_finite_type_torsion_free'
  exact ⟨_, ⟨Module.finBasis ℤ (Additive Γ)⟩⟩

/-- The tangent-span test gives a finite integral basis for the source characters. -/
theorem exists_characterLatticeBasis_of_tangent_span
    [CharZero k] [IsDomain H] [Algebra.FiniteType k H]
    (f : H →ₐc[k] MonoidAlgebra k Λ) {n : ℕ} (b : Basis (Fin n) ℤ (Additive Λ))
    (hspan : LinearMap.range (hopfInvariantDerivationsMap f).toLinearMap ⊔
      (LieAlgebra.derivedSeries k (hopfInvariantDerivations k H) 1).toSubmodule = ⊤) :
    ∃ m : ℕ, Nonempty (Basis (Fin m) ℤ (Additive Γ)) :=
  exists_characterLatticeBasis_of_torus_restriction f b
    (splitTorusCharacterRestriction_injective_of_tangent_span k f hspan)

variable {H' Λ' : Type*} [CommRing H'] [HopfAlgebra k H'] [CommGroup Λ']

/-- A commuting square of Hopf maps automatically gives the corresponding character square. -/
theorem splitTorusCharacterRestriction_natural_of_hopf_map
    (f : H →ₐc[k] MonoidAlgebra k Λ) (f' : H' →ₐc[k] MonoidAlgebra k Λ')
    (g : H →ₐc[k] H') (t : MonoidAlgebra k Λ →ₐc[k] MonoidAlgebra k Λ')
    (h : t.comp f = f'.comp g) :
    (splitTorusLatticeMap k t).comp (splitTorusCharacterRestriction k f) =
      (splitTorusCharacterRestriction k f').comp (hopfCharacterRestriction g) :=
  splitTorusCharacterRestriction_natural k f f' g (splitTorusLatticeMap k t) (by
    rw [mapDomainBialgHom_splitTorusLatticeMap]
    exact h)

/-- The lattice maps recovered from the Hopf maps preserve composition. -/
theorem splitTorusLatticeMap_comp {Λ'' : Type*} [CommGroup Λ'']
    (f : MonoidAlgebra k Λ →ₐc[k] MonoidAlgebra k Λ')
    (g : MonoidAlgebra k Λ' →ₐc[k] MonoidAlgebra k Λ'') :
    splitTorusLatticeMap k (g.comp f) = (splitTorusLatticeMap k g).comp (splitTorusLatticeMap k f) := by
  apply (splitTorusHopfHomEquiv k (Λ := Λ) (Λ' := Λ'')).injective
  change MonoidAlgebra.mapDomainBialgHom k _ = MonoidAlgebra.mapDomainBialgHom k _
  simp only [mapDomainBialgHom_splitTorusLatticeMap, MonoidAlgebra.mapDomainBialgHom_comp]

end

end EValuesFactorization
