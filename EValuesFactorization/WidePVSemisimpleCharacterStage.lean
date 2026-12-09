import EValuesFactorization.MarkedSemisimpleStageData
import EValuesFactorization.UniversalCharacterStageData
import EValuesFactorization.WidePVUniversalAdjointCover

/-! Package the actual arithmetic witnesses for the compatible
semisimple character-fiber construction. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule
attribute [local instance 3000] originalPVConstantsAlgebra
attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

local instance widePVSemisimpleStageGroundClosed : IsAlgClosed k₀ :=
  stage17_algebraicTaylorField_isAlgClosed
local instance widePVSemisimpleStageExponentialAlgebra : Algebra k₀ exponentialAlgebra :=
  exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

private theorem nonempty_markedSemisimpleStageData_of_universalCharacterStage
    {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L]
    {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
    {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)]
    (b : ∀ n, AddMonoidAlgebra k (Λ n) →ₐc[k] H n)
    (Marked : ∀ a z, a ≤ z → (H a →ₐc[k] H z) → Prop) (n : ℕ)
    (h : UniversalCharacterStageData (L := L) H n (b n) (Marked n)) :
    Nonempty (MarkedSemisimpleStageData b Marked n) := by
  obtain ⟨Q, hQ, _, D, ringD, hopfD, domD, ftD, _, i, hi, hLieKernel, hLiteral, hKilling,
    c, hc, hDomS, hFtS, hInjA, hFiniteA, g, hg, hSquare, _, hU,
    B, ringB, hopfB, domB, ftB, _, _, j, hUniversal, m, hm, t, v, hRealizes, hMarked⟩ := h
  exact ⟨{
    reductive := Q
    reductiveData := hQ
    character := c
    characterSquare := hc
    adjoint := D
    adjointRing := ringD
    adjointHopf := hopfD
    adjointDomain := domD
    adjointFiniteType := ftD
    adjointKilling := hKilling
    adjointInclusion := i
    adjointInjective := hi
    adjointLieKernel := hLieKernel
    literalAdjoint := hLiteral
    semisimpleDomain := hDomS
    semisimpleFiniteType := hFtS
    adjointFiberInjective := hInjA
    adjointFiberFinite := hFiniteA
    projection := g
    projectionInjective := hg
    projectionSquare := hSquare
    unitriangular := hU
    cover := B
    coverRing := ringB
    coverHopf := hopfB
    coverDomain := domB
    coverFiniteType := ftB
    covering := j
    universal := hUniversal
    later := m
    later_le := hm
    transition := t
    realization := v
    realizationSquare := hRealizes
    marked := hMarked }⟩

private theorem nonempty_markedSemisimpleStageData_of_universalAdjointCover
    {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L]
    {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
    {Λ : ℕ → Type} [∀ n, AddCommGroup (Λ n)]
    (b : ∀ n, AddMonoidAlgebra k (Λ n) →ₐc[k] H n)
    (Marked : ∀ a z, a ≤ z → (H a →ₐc[k] H z) → Prop) (n : ℕ)
    [IsDomain (H n)] [Algebra.FiniteType k (H n)] [IsDomain (H n ⧸ hopfKernelIdeal (b n))]
    (hFull : ∀ χ : normalizedGrouplikeUnits (k := k) (H := H n),
      ∃ a : Λ n, b n (AddMonoidAlgebra.single a 1) = (χ.val : H n))
    (hCover :
    ∃ (Q : UnitriangularKernelQuotient k (H n)),
      Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
      ∃ (D : Type) (ringD : CommRing D),
        letI : CommRing D := ringD
        ∃ (hopfD : HopfAlgebra k D) (_domD : IsDomain D),
          letI : HopfAlgebra k D := hopfD
          letI : CommRing Q.base := Q.base.toCommRing
          letI : Algebra k Q.base := Q.base.algebra
          letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
          Algebra.FiniteType k D ∧ (∀ u : Dˣ, ∃ a : k, algebraMap k D a = (u : D)) ∧
          ∃ (i : D →ₐc[k] Q.base), Injective i ∧
            (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k Q.base) ∧
            HasLiteralDerivedAdjointCoordinates i ∧
            ∃ (B : Type) (ringB : CommRing B),
              letI : CommRing B := ringB
              ∃ (hopfB : HopfAlgebra k B) (domB : IsDomain B),
                letI : HopfAlgebra k B := hopfB
                letI : IsDomain B := domB
                Algebra.FiniteType k B ∧ UniqueFactorizationMonoid B ∧
                UniqueFactorizationMonoid (L ⊗[k] B) ∧
                ∃ (j : D →ₐc[k] B), IsUniversalFiniteHopfCover j ∧
                  ∃ (m : ℕ) (hm : n ≤ m) (t : H n →ₐc[k] H m) (v : B →ₐc[k] H m),
                    v.comp j = t.comp (BialgHom.comp Q.projection i) ∧
                      Marked n m hm t) :
    Nonempty (MarkedSemisimpleStageData b Marked n) := by
  obtain ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnits, i, hi, hKer, hLiteral, hCover⟩ := hCover
  letI : CommRing D := ringD
  letI : HopfAlgebra k D := hopfD
  letI : IsDomain D := domD
  letI : Algebra.FiniteType k D := ftD
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  exact nonempty_markedSemisimpleStageData_of_universalCharacterStage b Marked n
    (universalCharacterStage_of_markedAdjointCover (L := L)
      H (b n) hFull (Marked n) Q hQ hDetect hUnits i hi hKer hLiteral hCover)

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance widePVSemisimpleStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) :=
  widePVGroupHopf (P n)
local instance widePVSemisimpleStageDomain (n : ℕ) : IsDomain (Hₙ n) :=
  widePVGroup_isDomain (P n)
local instance widePVSemisimpleStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

variable (ev : ∀ n, widePVGroup (P n) →ₐ[k₀] ℂ) (hev : ∀ n, Injective (ev n))
  (cl : ∀ n (u : (widePVGroup (P n))ˣ), IsAlgebraicScalarExp (ev n (u : widePVGroup (P n))))

local notation "charMap" => (fun n => numericalCharacterGroupBialgHom (ev n) (cl n) (hev n))

set_option maxHeartbeats 2800000 in
/-- The record retains the same numerical character and semisimple
fiber together with the literal arithmetic comparison. -/
theorem nonempty_widePVSemisimpleCharacterStage {hV : Monotone Vₙ} {n : ℕ}
    (h : HasFactorialAdjointCoverRealization F P hV n)
    (hDomain : IsDomain (Hₙ n ⧸ hopfKernelIdeal (charMap n))) :
    Nonempty (MarkedSemisimpleStageData charMap
      (fun a z hle t => IsWidePVNumericalTransition (P a) (P z) (hV hle) t) n) := by
  letI : IsDomain (Hₙ n ⧸ hopfKernelIdeal (charMap n)) := hDomain
  let marked (a m : ℕ) (hm : a ≤ m) (t : Hₙ a →ₐc[k₀] Hₙ m) : Prop :=
    IsWidePVNumericalTransition (P a) (P m) (hV hm) t
  have hCover := HasFactorialAdjointCoverRealization.exists_universalCover F P (hV := hV) (n := n) h
  exact nonempty_markedSemisimpleStageData_of_universalAdjointCover
    (L := FractionRing exponentialAlgebra) (H := fun n => ↥(widePVGroup (P n))) charMap marked n
    (numericalCharacterGroupBialgHom_contains_characters (ev n) (hev n) (cl n)) hCover

end
end EValuesFactorization
