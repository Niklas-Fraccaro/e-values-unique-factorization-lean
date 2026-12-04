import EValuesFactorization.ActualCharacterSemisimpleStage
import EValuesFactorization.DerivedAdjointConstantUnits
import EValuesFactorization.WidePVUniversalAdjointCover

/-! The universal cover realized in the marked numerical tower
and the finite semisimple character fiber of that same stage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

section StageData

variable {κ L : Type} [Field κ] [CharZero κ] [IsAlgClosed κ] [Field L] [Algebra κ L]
  (G : ℕ → Type) [∀ n, CommRing (G n)] [∀ n, HopfAlgebra κ (G n)]

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 65000 in
set_option maxRecDepth 4096 in
/-- The marked adjoint cover gives a finite adjoint map on the same
character fiber. The quotient inclusion, its unitriangular kernel,
the literal adjoint coordinates and the original later map all belong
to this same choice. -/
def UniversalCharacterStageData
    (n : ℕ) {Λ : Type} [AddCommGroup Λ] (b : AddMonoidAlgebra κ Λ →ₐc[κ] G n)
    (Marked : ∀ m, n ≤ m → (G n →ₐc[κ] G m) → Prop) : Prop :=
    let J := G n ⧸ hopfKernelIdeal b
    letI : CommRing J := inferInstanceAs (CommRing (G n ⧸ hopfKernelIdeal b))
    letI : Algebra κ J := inferInstanceAs (Algebra κ (G n ⧸ hopfKernelIdeal b))
    letI : HopfAlgebra κ J := (hopfKernelIdeal_isHopf b).quotientHopf
    let ρ := (hopfKernelIdeal_isHopf b).quotientBialgHom
    ∃ (Q : UnitriangularKernelQuotient κ (G n)),
      Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
      ∃ (D : Type) (ringD : CommRing D),
        letI : CommRing D := ringD
        ∃ (hopfD : HopfAlgebra κ D) (_domD : IsDomain D),
          letI : HopfAlgebra κ D := hopfD
          letI : CommRing Q.base := Q.base.toCommRing
          letI : Algebra κ Q.base := Q.base.algebra
          letI : HopfAlgebra κ Q.base := Q.isHopf.hopfAlgebra
          Algebra.FiniteType κ D ∧ (∀ u : Dˣ, ∃ a : κ, algebraMap κ D a = (u : D)) ∧
          ∃ (i : D →ₐc[κ] Q.base), Injective i ∧
            (hopfInvariantDerivationsMap i).ker = center κ (hopfInvariantDerivations κ Q.base) ∧
            HasLiteralDerivedAdjointCoordinates i ∧
            IsKilling κ (hopfInvariantDerivations κ D) ∧
            ∃ c : AddMonoidAlgebra κ Λ →ₐc[κ] Q.base,
              BialgHom.comp Q.projection c = b ∧
              let S := Q.base ⧸ hopfKernelIdeal c
              letI : CommRing S := inferInstanceAs (CommRing (Q.base ⧸ hopfKernelIdeal c))
              letI : Algebra κ S := inferInstanceAs (Algebra κ (Q.base ⧸ hopfKernelIdeal c))
              letI : HopfAlgebra κ S := (hopfKernelIdeal_isHopf c).quotientHopf
              let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
              let a := π.comp i
              IsDomain S ∧ Algebra.FiniteType κ S ∧ Injective a ∧ (a : D →ₐ[κ] S).toRingHom.Finite ∧
              ∃ g : S →ₐc[κ] J, Injective g ∧
                g.comp π = ρ.comp Q.projection ∧
                g.comp a = ρ.comp (BialgHom.comp Q.projection i) ∧
                (letI := (hopfKernelIdeal_isHopf g).quotientHopf
                 ∃ r, Nonempty (UnitriangularHopfPresentation κ (J ⧸ hopfKernelIdeal g) r)) ∧
                ∃ (B : Type) (ringB : CommRing B),
                  letI : CommRing B := ringB
                  ∃ (hopfB : HopfAlgebra κ B) (domB : IsDomain B),
                    letI : HopfAlgebra κ B := hopfB
                    letI : IsDomain B := domB
                    Algebra.FiniteType κ B ∧ UniqueFactorizationMonoid B ∧
                    UniqueFactorizationMonoid (L ⊗[κ] B) ∧
                    ∃ (j : D →ₐc[κ] B), IsUniversalFiniteHopfCover j ∧
                      ∃ (m : ℕ) (hm : n ≤ m) (t : G n →ₐc[κ] G m) (v : B →ₐc[κ] G m),
                        v.comp j = t.comp (BialgHom.comp Q.projection i) ∧ Marked m hm t

set_option maxHeartbeats 1300000 in
/-- Combine any given marked universal adjoint cover with the literal
full character map on its own ambient lower stage. -/
theorem universalCharacterStage_of_markedAdjointCover
    {n : ℕ} [IsDomain (G n)] [Algebra.FiniteType κ (G n)]
    {Λ : Type} [AddCommGroup Λ] (b : AddMonoidAlgebra κ Λ →ₐc[κ] G n)
    [IsDomain (G n ⧸ hopfKernelIdeal b)]
    (hFull : ∀ χ : normalizedGrouplikeUnits (k := κ) (H := G n),
      ∃ a : Λ, b (AddMonoidAlgebra.single a 1) = (χ.val : G n))
    (Marked : ∀ m, n ≤ m → (G n →ₐc[κ] G m) → Prop)
    (Q : UnitriangularKernelQuotient κ (G n)) (hQ : Q.HasReductiveMatrixData)
    (hDetect : Q.CharactersDetectCenter)
    {D : Type} [CommRing D] [HopfAlgebra κ D] [IsDomain D] [Algebra.FiniteType κ D]
    (hUnits : ∀ u : Dˣ, ∃ a : κ, algebraMap κ D a = (u : D))
    (i : letI := Q.isHopf.hopfAlgebra; D →ₐc[κ] Q.base) (hi : Injective i)
    (hKer : letI := Q.isHopf.hopfAlgebra
      (hopfInvariantDerivationsMap i).ker = center κ (hopfInvariantDerivations κ Q.base))
    (hLiteral : letI := Q.isHopf.hopfAlgebra; HasLiteralDerivedAdjointCoordinates i)
    (hCover :
      letI := Q.isHopf.hopfAlgebra
      ∃ (B : Type) (ringB : CommRing B),
        letI : CommRing B := ringB
        ∃ (hopfB : HopfAlgebra κ B) (domB : IsDomain B),
          letI : HopfAlgebra κ B := hopfB
          letI : IsDomain B := domB
          Algebra.FiniteType κ B ∧ UniqueFactorizationMonoid B ∧
          UniqueFactorizationMonoid (L ⊗[κ] B) ∧
          ∃ (j : D →ₐc[κ] B), IsUniversalFiniteHopfCover j ∧
            ∃ (m : ℕ) (hm : n ≤ m) (t : G n →ₐc[κ] G m) (v : B →ₐc[κ] G m),
              v.comp j = t.comp (BialgHom.comp Q.projection i) ∧ Marked m hm t) :
    UniversalCharacterStageData (L := L) G n b Marked := by
  letI : CommRing Q.base := Q.base.toCommRing
  letI : Algebra κ Q.base := Q.base.algebra
  letI : HopfAlgebra κ Q.base := Q.isHopf.hopfAlgebra
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  letI : Algebra.FiniteType κ Q.base := Q.finiteType
  obtain ⟨hDerivedKilling, hSplit⟩ := Q.derived_isKilling_and_isCompl hQ
  letI := hDerivedKilling
  have hKilling := derivedAdjointLie_isKilling i hi hSplit hKer
  let J := G n ⧸ hopfKernelIdeal b
  letI : HopfAlgebra κ J := (hopfKernelIdeal_isHopf b).quotientHopf
  let ρ := (hopfKernelIdeal_isHopf b).quotientBialgHom
  obtain ⟨c, hc, hDom, hType, hInj, hFinite, g, hg, hSquare, hU⟩ :=
    Q.exists_finiteAdjointCharacterStage hQ hDetect i hi hKer b hFull
  let S := Q.base ⧸ hopfKernelIdeal c
  letI : HopfAlgebra κ S := (hopfKernelIdeal_isHopf c).quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  have hAdjoint : g.comp (π.comp i) = ρ.comp (BialgHom.comp Q.projection i) := by
    rw [← BialgHom.comp_assoc, hSquare, BialgHom.comp_assoc]
  exact ⟨Q, hQ, hDetect, D, inferInstance, inferInstance, inferInstance,
    inferInstance, hUnits, i, hi, hKer, hLiteral, hKilling,
    c, hc, hDom, hType, hInj, hFinite, g, hg, hSquare, hAdjoint, hU, hCover⟩

end StageData

local notation "k" => WideE.AlgebraicComplex
local notation "K" => FractionRing exponentialAlgebra

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096

local instance universalCharacterGroundClosed : IsAlgClosed k :=
  stage17_algebraicTaylorField_isAlgClosed

local instance universalCharacterExponentialGround : Algebra k exponentialAlgebra :=
  exponentialAlgebra.algebra

variable {d : ℕ → ℕ} (frames : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (stages : ∀ n, RamifiedFundamental (frames n) 0)

local notation "H" => (fun n => widePVGroup (stages n))

local instance (priority := 4000) universalCharacterStageAlgebra (n : ℕ) :
    Algebra k (H n) :=
  (widePVGroup (stages n)).algebra

local instance universalCharacterStageHopf (n : ℕ) : HopfAlgebra k (H n) :=
  widePVGroupHopf (stages n)

local instance universalCharacterStageDomain (n : ℕ) : IsDomain (H n) :=
  widePVGroup_isDomain (stages n)

local instance universalCharacterStageFiniteType (n : ℕ) : Algebra.FiniteType k (H n) :=
  widePVGroup_finiteType (stages n)

set_option maxHeartbeats 1400000 in
/-- Construct the combined packet using the original realized cover
and the full numerical character map of the same lower stage. -/
theorem HasFactorialAdjointCoverRealization.exists_universalCharacterStage
    {hV : Monotone fun n => wideFrobeniusAlgebra (frames n)} {n : ℕ}
    (h : HasFactorialAdjointCoverRealization frames stages hV n)
    (ev : H n →ₐ[k] ℂ) (hev : Injective ev)
    (classify : ∀ u : (H n)ˣ, IsAlgebraicScalarExp (ev (u : H n)))
    [IsDomain (H n ⧸ hopfKernelIdeal (numericalCharacterGroupBialgHom ev classify hev))] :
    UniversalCharacterStageData (κ := k) (L := K) (fun n => ↥(H n)) n
      (numericalCharacterGroupBialgHom ev classify hev)
      (fun m hm t => IsWidePVNumericalTransition (stages n) (stages m) (hV hm) t) := by
  obtain ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnits, i, hi, hKer, hLiteral,
    hCover⟩ := HasFactorialAdjointCoverRealization.exists_universalCover frames stages h
  letI : CommRing D := ringD
  letI : HopfAlgebra k D := hopfD
  letI : IsDomain D := domD
  letI : Algebra.FiniteType k D := ftD
  letI : CommRing Q.base := Q.base.toCommRing
  letI : Algebra k Q.base := Q.base.algebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  let b := numericalCharacterGroupBialgHom ev classify hev
  exact universalCharacterStage_of_markedAdjointCover (L := K) (fun n => ↥(H n))
    b (numericalCharacterGroupBialgHom_contains_characters ev hev classify)
    (fun m hm t => IsWidePVNumericalTransition (stages n) (stages m) (hV hm) t)
    Q hQ hDetect hUnits i hi hKer hLiteral hCover

end

end EValuesFactorization
