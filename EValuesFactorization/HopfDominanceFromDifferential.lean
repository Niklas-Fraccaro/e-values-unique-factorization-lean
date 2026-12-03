import WideE.HopfLieMap
import WideE.InvariantIdeal

/-! An actual Hopf map with surjective differential is dominant. -/

namespace EValuesFactorization

open Function WideE

variable {k A H : Type*} [Field k] [CharZero k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing H] [HopfAlgebra k H]

/-- The kernel of the coordinate map is stable under every invariant
derivation when the Lie map is surjective. -/
theorem injective_hopfMap_of_surjective_differential
    (f : A →ₐc[k] H) (hf : Surjective (hopfInvariantDerivationsMap f)) :
    Injective f := by
  let g : A →ₐ[k] H := f
  let I := RingHom.ker g.toRingHom
  have hI : I ≤ hopfAugmentationIdeal k A := by
    intro x hx
    have hx₀ : f x = 0 := hx
    change Bialgebra.counitAlgHom k A x = 0
    rw [← AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp f) x]
    change Bialgebra.counitAlgHom k H (f x) = 0
    rw [hx₀, map_zero]
  have hStable (D : hopfInvariantDerivations k A) (x : A) (hx : x ∈ I) : D.val x ∈ I := by
    obtain ⟨E, rfl⟩ := hf D
    change f (((hopfInvariantDerivationsMap f) E).val x) = 0
    rw [hopfInvariantDerivationsMap_commutes, show f x = 0 from hx, map_zero]
  have hBot := hopfInvariantIdeal_eq_bot I hI hStable
  exact (RingHom.injective_iff_ker_eq_bot _).mpr hBot

end EValuesFactorization
