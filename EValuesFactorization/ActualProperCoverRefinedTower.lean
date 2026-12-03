import EValuesFactorization.ActualProperCoverRefinedSquare
import EValuesFactorization.HopfPointTower
import EValuesFactorization.CoverPrefactorStage

/-! Realization in a later actual stage over the proper adjoint quotient. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries Matrix

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)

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

section Tower

variable {C : Subalgebra R₀ WidePunctured} {d : ℕ → ℕ}
  (F : ∀ n, BroadArithmeticFrame (Fin (d n))) (U : ∀ n, RamifiedFundamental (F n) 0) (n : ℕ)

local notation "S" => fun m => wideFrobeniusAlgebra (F m)

set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 85000 in
set_option maxRecDepth 4096 in
/-- The literal upper prefactor realizes the cover inside a later stage.
Equality at the selected point identifies its restriction to the proper
lower quotient with the original numerical transition. -/
theorem exists_actualCoverGroupQuotient_over_properLower_in_tower
    (hFC : ∀ m, S m ≤ C) (hMono : Monotone S)
    (hCover : ∀ a : C, ∃ m, (a : WidePunctured) ∈ S m)
    {q : ℕ} (hq : 0 < q) (hOld : (U n).degree ∣ q)
    {L A K H ι : Type} [CommRing L] [CommRing A] [CommRing K] [CommRing H]
    [Fintype ι] [DecidableEq ι]
    [Algebra k₀ L] [Algebra (Q q) L] [IsScalarTower k₀ (Q q) L]
    [Algebra k₀ A] [Algebra (Q q) A] [IsScalarTower k₀ (Q q) A]
    [HopfAlgebra k₀ K] [HopfAlgebra k₀ H]
    (Z : AffineHopfTorsor k₀ (Q q) L K) (X : AffineHopfTorsor k₀ (Q q) A H)
    (D : Derivation k₀ A A)
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (i₀ : L →ₐ[Q q] P q (S n)) (i₁ : L →ₐ[Q q] A)
    (p : A →ₐ[k₀] L₀) (hp : Function.Injective p)
    (hLower : ∀ a, p (i₁ a) = wideCommonRamificationRealization (S n) q hq (i₀ a))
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
    ∀ (j₀ : K →ₐc[k₀] widePVGroup (U n)) (j₁ : K →ₐc[k₀] H),
      (∀ a, ramifiedRelativeNativeCoaction hOld (widePVActualStageTorsor (U n)) (i₀ a) =
        Algebra.TensorProduct.map (i₀.restrictScalars k₀)
          ((widePVActualStageGroupEquiv (U n)).symm.toBialgHom.comp j₀ : K →ₐ[k₀] _)
          (Z.coaction a)) →
      (∀ a, X.coaction (i₁ a) =
        Algebra.TensorProduct.map (i₁.restrictScalars k₀) (j₁ : K →ₐ[k₀] H) (Z.coaction a)) →
      ∃ (m : ℕ) (h : n ≤ m),
        letI : HopfAlgebra k₀ (widePVGroup (U m)) := widePVGroupHopf (U m)
        ∃ (t : widePVGroup (U n) →ₐc[k₀] widePVGroup (U m)) (v : H →ₐc[k₀] widePVGroup (U m)),
          Function.Injective v ∧
          Function.Surjective (fun z : widePVGroup (U m) →ₐ[k₀] k₀ => z.comp (v : H →ₐ[k₀] widePVGroup (U m))) ∧
          v.comp j₁ = t.comp j₀ ∧ IsWidePVNumericalTransition (U n) (U m) (hMono h) t := by
  letI : HopfAlgebra k₀ (widePVGroup (U n)) := widePVGroupHopf (U n)
  letI := widePVActualStageHopf (U n)
  intro j₀ j₁ h₀ h₁
  have hB (a : Q q) : p (algebraMap (Q q) A a) =
      wideCommonRamificationRealization (S n) q hq (algebraMap (Q q) (P q (S n)) a) := by
    rw [← i₁.commutes a]
    exact (hLower (algebraMap (Q q) L a)).trans (congrArg (wideCommonRamificationRealization (S n) q hq) (i₀.commutes a))
  have hBase (a : Q q) : p (algebraMap (Q q) A a) =
      wideCommonRamificationRealization C q hq (algebraMap (Q q) (P q C) a) := by
    rw [hB]
    change wideCommonRamificationRealization (S n) q hq ((1 : S n) ⊗ₜ[R₀] a) =
      wideCommonRamificationRealization C q hq ((1 : C) ⊗ₜ[R₀] a)
    rw [wideCommonRamificationRealization_right, wideCommonRamificationRealization_right]
  have hD (a : Q q) :
      D (algebraMap (Q q) A a) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q a) := by
    apply hp
    rw [← hDiff, hB, hB, wideCommonRamificationRealization_differential (S n) q hq (wideFrobeniusAlgebra_stable (F n))]
    exact congrArg (wideCommonRamificationRealization (S n) q hq)
      (wideCommonRamificationDerivation_right (S n) q hq (wideFrobeniusAlgebra_stable (F n)) a)
  let φ : Q q →+* L₀ := formalBaseEmbedding.toRingHom.comp
    (Polynomial.mapRingHom (KummerExtension.toLaurent k₀ q).toRingHom)
  have hMatrix' : Y.val.map p.toRingHom =
      φ.mapMatrix (1 : Matrix ι ι (Q q)) *
        G.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp (stage38_laurentRamification q hq.ne').toRingHom) *
        φ.mapMatrix W := by
    rw [map_one φ.mapMatrix, one_mul]
    exact hMatrix
  let stage := exists_actualCoverStageEmbedding_of_frame (C := C) (q := q) hq S hFC hMono hCover
    (fun m => wideFrobeniusAlgebra_stable (F m)) (A := A) (H := H) (ι := ι)
    X D p hp hBase hDiff U' Y hGen hY G hTaylor (1 : Matrix ι ι (Q q)) W hMatrix' n
  let m := Classical.choose stage
  have hm := (Classical.choose_spec stage).1
  let embedding := (Classical.choose_spec stage).2
  let f := Classical.choose embedding
  have hf := (Classical.choose_spec embedding).1
  have hReal := (Classical.choose_spec embedding).2.1
  have hF := (Classical.choose_spec embedding).2.2
  have hSq := actualCoverStageEmbedding_over_lower hq (hMono hm) i₁ i₀ f
    (fun a => (hReal (i₁ a)).trans (hLower a))
  letI : HopfAlgebra k₀ (widePVGroup (U m)) := widePVGroupHopf (U m)
  letI : Algebra.FiniteType k₀ H := X.group_finiteType
  letI : Algebra.FiniteType k₀ (widePVGroup (U m)) := widePVGroup_finiteType (U m)
  letI : IsDomain (widePVGroup (U m)) := widePVGroup_isDomain (U m)
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  let marked := exists_widePVGroupQuotient_over_properLower (U n) (U m) hq hOld (hMono hm)
    (L := L) (A := A) (K := K) (H := H) Z X D hD hX i₀ i₁ f hf hF hSq j₀ j₁ h₀ h₁
  let t := Classical.choose marked
  let lift := Classical.choose_spec marked
  let v := Classical.choose lift
  have hv := (Classical.choose_spec lift).1
  have hπt := (Classical.choose_spec lift).2.1
  have hChart := (Classical.choose_spec lift).2.2
  exact ⟨m, hm, t, v, hv, hopfPointRestriction_surjective_of_injective v hv, hπt, hChart⟩

end Tower

end EValuesFactorization
