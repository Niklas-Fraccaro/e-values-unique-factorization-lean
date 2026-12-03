import EValuesFactorization.CoverPrefactorStage
import EValuesFactorization.ActualCoverGroup
import EValuesFactorization.CoverRealization

/-! Laurent prefactors of a generating frame suffice for realization in an actual stage. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries Matrix

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL
local notation "R₀" => LaurentPolynomial k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
  widePVGroupCoordinateRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096

set_option maxHeartbeats 2600000 in
/-- An injective coordinate comparison with surjective restriction on points
packages a quotient of an actual Frobenius-stage group. -/
def HasWidePVGroupQuotient {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀} (U : RamifiedFundamental F Y)
    (H : Type) [CommRing H] [HopfAlgebra k₀ H] : Prop :=
  let G := widePVGroup U
  letI : HopfAlgebra k₀ G := widePVGroupHopf U
  ∃ j : H →ₐc[k₀] G, Function.Injective j ∧
    Function.Surjective (fun t : G →ₐ[k₀] k₀ => t.comp (j : H →ₐ[k₀] G))

set_option maxHeartbeats 3500000 in
/-- A generating cover frame with actual Laurent prefactors gives a quotient
of a later numerical Frobenius-stage group. -/
theorem exists_actualCoverGroupQuotient_of_frame
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
    (V : ∀ n, RamifiedFundamental (F n) 0)
    (hFC : ∀ n, wideFrobeniusAlgebra (F n) ≤ C)
    (hMono : Monotone (fun n => wideFrobeniusAlgebra (F n)))
    (hCover : ∀ a : C, (∃ n, (a : WidePunctured) ∈ wideFrobeniusAlgebra (F n)))
    {A H ι : Type} [CommRing A] [CommRing H] [Fintype ι] [DecidableEq ι]
    [Algebra k₀ A] [Algebra (Q q) A] [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : WideE.AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (p : A →ₐ[k₀] L₀) (hp : Function.Injective p)
    (hBase : ∀ a : Q q, p (algebraMap (Q q) A a) = wideCommonRamificationRealization C q hq
      (algebraMap (Q q) (P q C) a))
    (hDiff : ∀ x, formalAmbientDerivation q hq.ne' (p x) = p (D x))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι A)ˣ)
    (hGen : Algebra.adjoin k₀ (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k₀] A ⊗[k₀] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k₀] A ⊗[k₀] H).toRingHom)
    (G : Matrix ι ι (LaurentSeries k₀)) (hTaylor : ∀ i j, ∃ f : C, wideLaurentTaylor f.val = G i j)
    (B₁ B₂ : Matrix ι ι (Q q))
    (hMatrix : Y.val.map p.toRingHom =
      B₁.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom)) *
      G.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp (stage38_laurentRamification q hq.ne').toRingHom) *
      B₂.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom)))
    (n : ℕ) :
    ∃ (m : ℕ), n ≤ m ∧ HasWidePVGroupQuotient (V m) H := by
  obtain ⟨m, hm, f, hf, _, hF⟩ := exists_actualCoverStageEmbedding_of_frame (C := C) hq
    (fun n => wideFrobeniusAlgebra (F n)) hFC hMono hCover
    (fun n => wideFrobeniusAlgebra_stable (F n)) X D p hp hBase hDiff
    U Y hGen hY G hTaylor B₁ B₂ hMatrix n
  exact ⟨m, hm, exists_widePVGroupQuotient_of_coverEmbedding_anyDegree
    (F := F m) (Y := 0) (V m) (q := q) hq (A := A) (H := H) X D hD hX f hf hF⟩

end EValuesFactorization
