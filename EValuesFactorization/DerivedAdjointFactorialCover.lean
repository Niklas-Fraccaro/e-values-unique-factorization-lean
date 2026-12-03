import EValuesFactorization.ReductiveFactorialCover
import EValuesFactorization.FiniteHopfCoverInputs

/-! Apply the literal finite étale factorial construction to the actual
derived adjoint group. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k H : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [IsKilling k (hopfInvariantDerivations k H)]

set_option maxHeartbeats 1300000 in
/-- On the proper adjoint group the whole Lie algebra is the Killing ideal.
Its actual coordinate algebra therefore has the same finite étale factorial
cover obtained from the primitive coroot construction. -/
theorem exists_finiteEtaleFactorialCover_of_killingLie :
    ∃ (B : Type) (R : CommRing B),
      letI : CommRing B := R
      ∃ (I : HopfAlgebra k B) (hDom : IsDomain B),
        letI : Algebra k B := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k B := I
        letI : IsDomain B := hDom
        Algebra.FiniteType k B ∧
        ∃ j : H →ₐc[k] B, Injective j ∧ (j : H →ₐ[k] B).toRingHom.Finite ∧
          (letI : Algebra H B := (j : H →ₐ[k] B).toRingHom.toAlgebra; Algebra.Etale H B) ∧
          ∀ (K : Type) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] B) := by
  let g := hopfInvariantDerivations k H
  let I : LieIdeal k g := ⊤
  letI : FiniteDimensional k (HopfCotangent k H) := hopfCotangent_finiteDimensional k H
  letI : FiniteDimensional k g := (hopfLieVectorInvariantDerivations (k := k) (H := H)).finiteDimensional
  letI : IsKilling k I := (LieIdeal.topEquiv : I ≃ₗ⁅k⁆ g).symm.isKilling
  have hCenter : center k g = ⊥ := LieAlgebra.center_eq_bot k g
  have hCompl : IsCompl I (center k g) := hCenter.symm ▸ isCompl_top_bot
  obtain ⟨n, U, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  exact exists_finiteEtaleFactorialCover_of_reductiveMatrix U hΔ hε hGen I hCompl
    (fun x hx _ => (LieSubmodule.mem_bot x).mp (hCenter ▸ hx))

set_option maxHeartbeats 1300000 in
/-- The proper adjoint cover gives faithful flatness for its coordinate map
and factoriality both over the ground field and after scalar extension. -/
theorem exists_finiteEtaleFaithfullyFlatFactorialCover_of_killingLie :
    ∃ (B : Type) (R : CommRing B),
      letI : CommRing B := R
      ∃ (I : HopfAlgebra k B) (hDom : IsDomain B),
        letI : HopfAlgebra k B := I
        letI : IsDomain B := hDom
        Algebra.FiniteType k B ∧ UniqueFactorizationMonoid B ∧
        (∀ (K : Type) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] B)) ∧
        ∃ j : H →ₐc[k] B, Injective j ∧
          letI : Algebra H B := (j : H →ₐ[k] B).toRingHom.toAlgebra
          Module.Finite H B ∧ Algebra.Etale H B ∧ Module.FaithfullyFlat H B := by
  obtain ⟨B, R, I, hDom, hType, j, hj, hFin, hEtale, hAll⟩ :=
    exists_finiteEtaleFactorialCover_of_killingLie (k := k) (H := H)
  letI : CommRing B := R
  letI : HopfAlgebra k B := I
  letI : IsDomain B := hDom
  have hGround : UniqueFactorizationMonoid B :=
    (Algebra.TensorProduct.lid k B).toMulEquiv.uniqueFactorizationMonoid (hAll k)
  have hFlat := (finiteHopfCover_finiteType_and_faithfullyFlat j hj hFin).2
  exact ⟨B, R, I, hDom, hType, hGround, hAll, j, hj, hFin, hEtale, hFlat⟩

end

end EValuesFactorization
