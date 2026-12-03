import EValuesFactorization.ActualAbsoluteReductiveAdjointQuotient
import EValuesFactorization.AbsolutePolynomialDeckFiniteType
import EValuesFactorization.ReductiveQuotientCenterDetection
import EValuesFactorization.DerivedAdjointConstantUnits
import EValuesFactorization.MarkedCoordinateAlgebra

/-! Choose the marked proper absolute quotient and retain the derived
adjoint data required by the finite factorial construction. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Polynomial TensorProduct

variable {k G H σ C : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype σ] [DecidableEq σ] [Group C] [Fintype C] [DecidableEq C]

local instance chosenProperRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance chosenProperAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The proper quotient of a marked absolute group is constructed from one
actual reductive quotient and its literal derived adjoint coordinate algebra. -/
theorem exists_chosenProperAdjoint
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ =
      (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom) :
    ∃ Q : UnitriangularKernelQuotient k H, Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
      ∃ (D : Type) (rD : CommRing D),
        letI : CommRing D := rD
        ∃ (hD : HopfAlgebra k D) (_dD : IsDomain D),
          letI : HopfAlgebra k D := hD
          letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
          letI : Group (D →ₐ[k] k) := hopfPointGroup
          Algebra.FiniteType k D ∧ IsKilling k (hopfInvariantDerivations k D) ∧
          (∀ u : Dˣ, ∃ a : k, algebraMap k D a = (u : D)) ∧
          ∃ i : D →ₐc[k] Q.base, Injective i ∧
            (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base) ∧
            let j : D →ₐ[k] H := (Q.projection.comp i : D →ₐc[k] H)
            ∃ (d : D →ₐ[k] k[X]) (θc : C → D →ₐc[k] D) (θ : C →* MulAut (D →ₐ[k] k)),
              let f₀ := (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e j d)).toRingHom
              ∃ I : HopfAlgebra k (C → D),
              I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) ∧
              letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
              letI : HopfAlgebra k (C → D) := I
              ∃ (f : (C → D) →ₐc[k] G)
                (l : (D →ₐ[k] k) → C → ((C → D) →ₐ[k] k)),
                (∀ c p, θ c p = p.comp (θc c : D →ₐ[k] D)) ∧
                θc 1 = BialgHom.id k D ∧
                (∀ c c', θc (c * c') = (θc c').comp (θc c)) ∧
                Injective f ∧
                (f : (C → D) →ₐ[k] G).toRingHom = f₀ ∧
                (∀ p c x, l p c x = p (x c)) ∧
                (l (Bialgebra.counitAlgHom k D) 1 = Bialgebra.counitAlgHom k (C → D)) ∧
                (∀ p q c c', hopfPointMul (l p c) (l q c') =
                  l (hopfPointMul p (q.comp (θc c : D →ₐ[k] D))) (c * c')) ∧
                ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[k] G) =
                  l ((p.comp j) * ((Polynomial.aeval a.toAdd).comp d)) c := by
  classical
  obtain ⟨Q, hQ, hDetect⟩ := UnitriangularKernelQuotient.exists_reductiveMatrixData_detects_center
    (k := k) (H := H)
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  let g := hopfInvariantDerivations k Q.base
  let s := derivedSeries k g 1
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  letI : FiniteDimensional k g :=
    (hopfLieVectorInvariantDerivations (k := k) (H := Q.base)).finiteDimensional
  letI : FiniteDimensional k s := FiniteDimensional.of_injective s.toSubmodule.subtype Subtype.val_injective
  let b := Module.finBasis k (HopfCotangent k Q.base)
  let B := Module.finBasis k s
  letI : Algebra.FiniteType k G := finiteType_of_absolutePolynomialDeckChart chart
  obtain ⟨_, U, hU⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := G)
  obtain ⟨_, V, hV⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := Q.base)
  obtain ⟨c, hCoord, hPoint, hHopf⟩ := exists_hopfDerivedAdjointHopfImage
    V.matrix V.comul V.counit hV b B
  let M := hopfLieMatrixHom V.matrix.val V.comul
  let A := conjugationCoordinateMatrix c (fun j => M (B j).val) V.matrix
  let D := matrixHopfCoordinateImage (k := k) A
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  letI : IsDomain D := Function.Injective.isDomain D.val Subtype.val_injective
  letI : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  let i : D →ₐc[k] Q.base := hHopf.bialgHom
  have hi : Injective i := Subtype.val_injective
  obtain ⟨hK, hComp⟩ := Q.derived_isKilling_and_isCompl hQ
  letI : IsKilling k s := hK
  have hKer : (hopfInvariantDerivationsMap i).ker = center k g :=
    derivedAdjointLieKernel_eq_center V.matrix V.comul V.counit hComp B c hCoord hHopf
  have hKD := derivedAdjointLie_isKilling i hi hComp hKer
  have hUnits := constantUnits_of_perfectHopfLie (derivedAdjointLie_is_perfect i hi hComp hKer)
  obtain ⟨d, θc, θ, I, f, l, hθ, hθOne, hθMul, hf, hf₀, hl, hlOne, hlMul, hlComp⟩ :=
    exists_actualAbsoluteReductiveAdjointQuotient Q hQ e chart φ F hF U hU V hV b B c hCoord hPoint hHopf
  let j : D →ₐ[k] H := (Q.projection.comp i : D →ₐc[k] H)
  let f₀ := chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e j d)
  letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k (C → D) := I
  have hI : I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) :=
    algebra_eq_of_injective_algHom_ringHom_eq _ _ (f : (C → D) →ₐ[k] G) f₀ hf hf₀
  exact ⟨Q, hQ, hDetect, D, inferInstance, hHopf.hopfAlgebra, inferInstance, inferInstance,
    hKD, hUnits, i, hi, hKer, d, θc, θ, I, hI, f, l, hθ, hθOne, hθMul, hf, hf₀, hl, hlOne, hlMul, hlComp⟩

end

end EValuesFactorization
