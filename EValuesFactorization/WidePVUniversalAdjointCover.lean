import EValuesFactorization.UniversalFiniteHopfCover
import EValuesFactorization.WidePVAdjointFactorialLocalization

/-! The universal cover stays in the same marked numerical transition as
the factorial adjoint cover of the original arithmetic stage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "K" => FractionRing exponentialAlgebra

attribute [local instance] widePVGroupCoordinateRing Algebra.toModule
attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

local instance universalAdjointGroundClosed : IsAlgClosed k :=
  stage17_algebraicTaylorField_isAlgClosed

local instance universalAdjointExponentialGround : Algebra k exponentialAlgebra :=
  exponentialAlgebra.algebra

variable {d : ℕ → ℕ} (frames : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (stages : ∀ n, RamifiedFundamental (frames n) 0)

local notation "H" => (fun n => widePVGroup (stages n))

local instance universalAdjointStageHopf (n : ℕ) : HopfAlgebra k (H n) :=
  widePVGroupHopf (stages n)

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxRecDepth 4096 in
/-- The marked cover from the arithmetic realization has the universal
property for connected finite covers of the adjoint quotient. The
coordinate map into the later numerical stage and its original square
are the maps supplied by the realization. -/
theorem HasFactorialAdjointCoverRealization.exists_universalCover
    {hV : Monotone fun n => wideFrobeniusAlgebra (frames n)} {n : ℕ}
    (h : HasFactorialAdjointCoverRealization frames stages hV n) :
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
                UniqueFactorizationMonoid (K ⊗[k] B) ∧
                ∃ (j : D →ₐc[k] B), IsUniversalFiniteHopfCover j ∧
                  ∃ (m : ℕ) (hm : n ≤ m) (t : H n →ₐc[k] H m) (v : B →ₐc[k] H m),
                    v.comp j = t.comp (BialgHom.comp Q.projection i) ∧
                      IsWidePVNumericalTransition (stages n) (stages m) (hV hm) t := by
  obtain ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnits, i, hi, hKer, hLiteral,
    B, ringB, hopfB, domB, ftB, hUFD, hScalar, j, hj, hFin, m, hm, t, v, hSquare, hMarked⟩ := h
  letI : CommRing D := ringD
  letI : HopfAlgebra k D := hopfD
  letI : Algebra.FiniteType k D := ftD
  letI : CommRing Q.base := Q.base.toCommRing
  letI : Algebra k Q.base := Q.base.algebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : CommRing B := ringB
  letI : HopfAlgebra k B := hopfB
  letI : IsDomain B := domB
  letI : Algebra.FiniteType k B := ftB
  letI : UniqueFactorizationMonoid B := hUFD
  have hUniversal := isUniversalFiniteHopfCover_of_factorial j hj hFin hUnits
  exact ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnits, i, hi, hKer, hLiteral,
    B, ringB, hopfB, domB, ftB, hUFD, hScalar, j, hUniversal, m, hm, t, v, hSquare, hMarked⟩

end

end EValuesFactorization
