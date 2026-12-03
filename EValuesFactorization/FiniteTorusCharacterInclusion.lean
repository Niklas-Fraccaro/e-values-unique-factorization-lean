import EValuesFactorization.FiniteLatticeAlgebraExtension
import EValuesFactorization.EtaleLatticeAlgebra
import EValuesFactorization.EtaleTranslatedCover
import EValuesFactorization.MultiplicativeTorusCoordinates
import EValuesFactorization.UnramifiedLatticeAlgebra
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Unramified

/-! Finite character enlargements preserve their literal torus coordinates
when the lower torus uses the multiplicative tag. -/

noncomputable section

namespace EValuesFactorization

universe u

variable {k G W : Type u} [Field k] [CharZero k] [AddCommGroup G] [AddCommGroup W]

local notation "Lower" => MonoidAlgebra k (Multiplicative G)
local notation "Upper" => AddMonoidAlgebra k W

/-- The torus coordinate inclusion induced by a character homomorphism. -/
def torusCharacterInclusion (i : G →+ W) : Lower →ₐc[k] Upper :=
  (AddMonoidAlgebra.mapDomainBialgHom k i).comp multiplicativeTorusToAdditiveBialgHom

theorem torusCharacterInclusion_single (i : G →+ W) (x : G) (a : k) :
    torusCharacterInclusion i (MonoidAlgebra.single (Multiplicative.ofAdd x) a) =
      AddMonoidAlgebra.single (i x) a := by
  change AddMonoidAlgebra.mapDomain i
    (multiplicativeTorusToAdditiveBialgHom (MonoidAlgebra.single (Multiplicative.ofAdd x) a)) = _
  rw [multiplicativeTorusToAdditiveBialgHom_single, AddMonoidAlgebra.mapDomain_single]

/-- The inclusion of the enlarged torus is finite, formally unramified, and
injective on the original character coordinate ring. -/
theorem finite_unramified_torusCharacterInclusion (i : G →+ W) (hi : Function.Injective i)
    [Finite (W ⧸ i.range)] :
    let f : Lower →ₐ[k] Upper := (torusCharacterInclusion (k := k) i : Lower →ₐc[k] Upper)
    Function.Injective f ∧ f.toRingHom.Finite ∧ f.toRingHom.FormallyUnramified := by
  intro f
  let e := (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := G)).symm
  let g := AddMonoidAlgebra.mapDomainAlgHom k k i
  have h : f = g.comp e.toAlgHom := rfl
  have hFin : g.toRingHom.Finite := finite_addMonoidAlgebra_of_finite_latticeQuotient i hi
  have hUnr : g.toRingHom.FormallyUnramified := formallyUnramified_addMonoidAlgebra_of_finite_latticeQuotient i
  rw [h]
  exact ⟨(Finsupp.mapDomain_injective hi).comp e.injective,
    RingHom.finite_respectsIso.2 g.toRingHom e.toRingEquiv hFin,
    RingHom.FormallyUnramified.respectsIso.2 g.toRingHom e.toRingEquiv hUnr⟩

/-- The literal additive presentation also carries the étale base-change map. -/
theorem formallyEtale_torusCharacterInclusion (i : G →+ W) (hi : Function.Injective i)
    [Finite (W ⧸ i.range)] [Algebra.FiniteType k Lower] :
    formallyEtaleMap ((torusCharacterInclusion (k := k) i : Lower →ₐ[k] Upper).toRingHom) := by
  let e := (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := G)).symm
  let g := AddMonoidAlgebra.mapDomainAlgHom k k i
  letI : Algebra.FiniteType k (AddMonoidAlgebra k G) := Algebra.FiniteType.equiv inferInstance e
  have hg : formallyEtaleMap g.toRingHom := (etale_addMonoidAlgebra_of_finite_latticeQuotient i hi).formallyEtale
  exact formallyEtaleMap_respectsIso.2 g.toRingHom e.toRingEquiv hg

end EValuesFactorization
