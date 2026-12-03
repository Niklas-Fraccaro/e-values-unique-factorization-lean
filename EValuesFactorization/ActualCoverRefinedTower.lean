import EValuesFactorization.ActualCoverRefinedSquare
import EValuesFactorization.HopfPointTower
import EValuesFactorization.ActualCoverStageTower

/-! The marked cover quotient supplied by a realized later stage. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries Matrix

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure widePVGroupCoordinateRing
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4096

section Tower

variable {C : Subalgebra R₀ WidePunctured} {d : ℕ → ℕ}
  (F : ∀ n, BroadArithmeticFrame (Fin (d n))) (U : ∀ n, RamifiedFundamental (F n) 0) (n : ℕ)

local notation "S" => fun m => wideFrobeniusAlgebra (F m)
local notation "L₀" => RatFunc (LaurentSeries k₀)

/-- The literal prefactor of the prescribed relative cover gives a later
actual group quotient over the fixed old stage. The transition on the old
quotient acts in the numerical charts of the same value-stage inclusion. -/
theorem exists_actualCoverGroupQuotient_over_lower_in_tower
    (hFC : ∀ m, S m ≤ C) (hMono : Monotone S)
    (hCover : ∀ a : C, ∃ m, (a : WidePunctured) ∈ S m)
    {q : ℕ} (hq : 0 < q) (hOld : (U n).degree ∣ q)
    {A H ι : Type} [CommRing A] [CommRing H] [Fintype ι] [DecidableEq ι]
    [Algebra k₀ A] [Algebra (Q q) A] [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (j : P q (S n) →ₐ[Q q] A) (p : A →ₐ[k₀] L₀) (hp : Function.Injective p)
    (hLower : ∀ a, p (j a) = wideCommonRamificationRealization (S n) q hq a)
    (hDiff : ∀ a, formalAmbientDerivation q hq.ne' (p a) = p (D a))
    (U' : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι A)ˣ)
    (hGen : Algebra.adjoin k₀ (Set.range fun ij : ι × ι => U'.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k₀] A ⊗[k₀] H).toRingHom *
        U'.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k₀] A ⊗[k₀] H).toRingHom)
    (G : Matrix ι ι (LaurentSeries k₀)) (hTaylor : ∀ i j, ∃ f : C, wideLaurentTaylor f.val = G i j)
    (W : Matrix ι ι (Q q))
    (hMatrix : Y.val.map p.toRingHom =
      G.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp (stage38_laurentRamification q hq.ne').toRingHom) *
        W.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom))) :
    letI : HopfAlgebra k₀ (widePVGroup (U n)) := widePVGroupHopf (U n)
    letI := widePVActualStageHopf (U n)
    let j₀ := (j.restrictScalars k₀).comp
      ((ramifiedRelativeStageRefinement k₀ hOld (AlgHom.id R₀ (S n))).restrictScalars k₀)
    ∀ (π : widePVGroup (U n) →ₐc[k₀] H),
      (∀ a, X.coaction (j₀ a) = Algebra.TensorProduct.map j₀
        (π.comp (widePVActualStageGroupEquiv (U n)).toBialgHom : _ →ₐ[k₀] H)
        ((widePVActualStageTorsor (U n)).coaction a)) →
      ∃ (m : ℕ) (h : n ≤ m),
        letI : HopfAlgebra k₀ (widePVGroup (U m)) := widePVGroupHopf (U m)
        ∃ (t : widePVGroup (U n) →ₐc[k₀] widePVGroup (U m)) (v : H →ₐc[k₀] widePVGroup (U m)),
          Function.Injective v ∧
          Function.Surjective (fun z : widePVGroup (U m) →ₐ[k₀] k₀ => z.comp (v : H →ₐ[k₀] widePVGroup (U m))) ∧
          v.comp π = t ∧ IsWidePVNumericalTransition (U n) (U m) (hMono h) t := by
  letI : HopfAlgebra k₀ (widePVGroup (U n)) := widePVGroupHopf (U n)
  letI := widePVActualStageHopf (U n)
  intro j₀ π hπ
  let lifted := exists_actualCoverStageEmbedding_over_lower_in_tower (C := C) (d := d) F n hFC hMono hCover
    (q := q) hq (A := A) (H := H) (ι := ι) X D j p hp hLower hDiff U' Y hGen hY G hTaylor W hMatrix
  have hD := lifted.1
  let stage := lifted.2
  let m := Classical.choose stage
  have hm : n ≤ m := (Classical.choose_spec stage).1
  let embedding := (Classical.choose_spec stage).2
  let f := Classical.choose embedding
  have hf := (Classical.choose_spec embedding).1
  have hF := (Classical.choose_spec embedding).2.1
  have hSquare := (Classical.choose_spec embedding).2.2
  letI : HopfAlgebra k₀ (widePVGroup (U m)) := widePVGroupHopf (U m)
  letI : Algebra.FiniteType k₀ H := X.group_finiteType
  letI : Algebra.FiniteType k₀ (widePVGroup (U m)) := widePVGroup_finiteType (U m)
  letI : IsDomain (widePVGroup (U m)) := widePVGroup_isDomain (U m)
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  let marked := exists_widePVGroupQuotient_over_lowerEmbedding (U n) (U m) (q := q) hq hOld (hMono hm)
    (A := A) (H := H) X D hD hX j f hf hF hSquare π hπ
  let t := Classical.choose marked
  let lift := Classical.choose_spec marked
  let v := Classical.choose lift
  have hv := (Classical.choose_spec lift).1
  have hπt := (Classical.choose_spec lift).2.1
  have hChart := (Classical.choose_spec lift).2.2
  exact ⟨m, hm, t, v, hv, hopfPointRestriction_surjective_of_injective v hv, hπt, hChart⟩

end Tower

end EValuesFactorization
