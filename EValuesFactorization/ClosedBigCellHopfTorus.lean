import EValuesFactorization.ClosedBigCellTorus
import EValuesFactorization.MarkedBigCellCover
import EValuesFactorization.UnramifiedCoverSubgroup

/-! The marked torus of the normalized big cell is a closed Hopf subgroup. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k H A B D C S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]
  [CommRing C] [HopfAlgebra k C] [CommRing S] [HopfAlgebra k S] [Algebra H S]
  [IsScalarTower k H S]

local notation "T" => ((A ⊗[k] D) ⊗[k] C)

set_option maxHeartbeats 1500000 in
/-- The torus slice of the normalized chart is a surjective Hopf map when
the cover uses the marked identity of that chart. -/
theorem exists_closedBigCellHopfTorus
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πR : H →ₐc[k] C)
    (hπD : Surjective πD) (i : B →ₐc[k] D)
    (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πR a)
    [Algebra S T] [IsScalarTower k S T] [IsLocalization.Away (algebraMap H S d) T]
    [Algebra H T] [Algebra (Localization.Away d) T] [IsScalarTower H (Localization.Away d) T]
    [IsScalarTower H S T] [Algebra.FormallyUnramified (Localization.Away d) T]
    (j : H →ₐc[k] S) (hj : (j : H →ₐ[k] S).toRingHom = (IsScalarTower.toAlgHom k H S).toRingHom)
    (hMark : (Bialgebra.counitAlgHom k S).toRingHom =
      (enlargedBigCellIdentity (IsScalarTower.toAlgHom k S T)).toRingHom) :
    let b := IsScalarTower.toAlgHom k S T
    let j₀ := IsScalarTower.toAlgHom k H S
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D))
      (AlgHom.id k C)
    b.comp j₀ = t.comp (tripleHopfProduct πL πD πR) →
      ∃ p : S →ₐc[k] D, Surjective p ∧ p.comp j = i.comp πD := by
  intro b j₀ t hb
  let eL := Bialgebra.counitAlgHom k A
  let eD := Bialgebra.counitAlgHom k D
  let eR := Bialgebra.counitAlgHom k C
  let f := tripleChartPoint ((Algebra.ofId k D).comp eL) (AlgHom.id k D) ((Algebra.ofId k D).comp eR)
  let q := f.comp b
  obtain ⟨hSurj, hSquare⟩ := closedBigCellTorus_onChart πL πD πR hπD (i : B →ₐ[k] D) chart hChart hb
  have hCompose : eD.comp f = tripleChartPoint eL eD eR := by
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext'
      intro a z
      simp only [f, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, tripleChartPoint_tmul,
        AlgHom.id_apply, Algebra.ofId_apply, map_mul, AlgHom.commutes, map_one, mul_one,
        show ∀ x : k, algebraMap k k x = x from fun _ => rfl]
    · apply AlgHom.ext
      intro z
      change eD (f (((1 : A) ⊗ₜ[k] (1 : D)) ⊗ₜ[k] z)) =
        tripleChartPoint eL eD eR (((1 : A) ⊗ₜ[k] (1 : D)) ⊗ₜ[k] z)
      simp only [f, tripleChartPoint_tmul, AlgHom.comp_apply, AlgHom.id_apply, map_one, one_mul,
        Algebra.ofId_apply, AlgHom.commutes, show ∀ x : k, algebraMap k k x = x from fun _ => rfl]
  have hq : eD.comp q = Bialgebra.counitAlgHom k S := by
    change eD.comp (f.comp b) = _
    rw [← AlgHom.comp_assoc, hCompose]
    apply AlgHom.ext
    exact fun x => (DFunLike.congr_fun hMark x).symm
  have hj' : (j : H →ₐ[k] S) = j₀ := AlgHom.ext fun x => DFunLike.congr_fun hj x
  obtain ⟨p, hp⟩ := exists_bialgHom_of_unramifiedCoverSubgroup
    (H' := Localization.Away d) (S' := T) d hd j hj' (i.comp πD) q hSquare hq
  refine ⟨p, ?_, ?_⟩
  · change Surjective (p : S →ₐ[k] D)
    rw [hp]
    exact hSurj
  · apply BialgHom.coe_algHom_injective
    change (p : S →ₐ[k] D).comp (j : H →ₐ[k] S) = _
    rw [hp, hj']
    exact hSquare

end

end EValuesFactorization
