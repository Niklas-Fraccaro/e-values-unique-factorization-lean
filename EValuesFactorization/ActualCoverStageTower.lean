import EValuesFactorization.CoverPrefactorStage

/-! Realization of a marked relative cover in an actual stage of the same tower. -/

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
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The literal prefactor gives a later actual differential embedding.
Injectivity of Taylor realization identifies its restriction with the
given inclusion of the old stage. -/
theorem exists_actualCoverStageEmbedding_over_lower_in_tower
    {C : Subalgebra R₀ WidePunctured} {d : ℕ → ℕ}
    (F : ∀ n, BroadArithmeticFrame (Fin (d n))) (n : ℕ)
    (hFC : ∀ m, wideFrobeniusAlgebra (F m) ≤ C)
    (hMono : Monotone (fun m => wideFrobeniusAlgebra (F m)))
    (hCover : ∀ a : C, ∃ m, (a : WidePunctured) ∈ wideFrobeniusAlgebra (F m))
    {q : ℕ} (hq : 0 < q)
    {A H ι : Type} [CommRing A] [CommRing H] [Fintype ι] [DecidableEq ι]
    [Algebra k₀ A] [Algebra (Q q) A] [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (j : P q (wideFrobeniusAlgebra (F n)) →ₐ[Q q] A)
    (p : A →ₐ[k₀] L₀) (hp : Function.Injective p)
    (hLower : ∀ a, p (j a) = wideCommonRamificationRealization (wideFrobeniusAlgebra (F n)) q hq a)
    (hDiff : ∀ a, formalAmbientDerivation q hq.ne' (p a) = p (D a))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι A)ˣ)
    (hGen : Algebra.adjoin k₀ (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k₀] A ⊗[k₀] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k₀] A ⊗[k₀] H).toRingHom)
    (G : Matrix ι ι (LaurentSeries k₀)) (hTaylor : ∀ i j, ∃ f : C, wideLaurentTaylor f.val = G i j)
    (W : Matrix ι ι (Q q))
    (hMatrix : Y.val.map p.toRingHom =
      G.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp (stage38_laurentRamification q hq.ne').toRingHom) *
        W.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom))) :
    (∀ a, D (algebraMap (Q q) A a) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q a)) ∧
      ∃ (m : ℕ) (hm : n ≤ m) (f : A →ₐ[Q q] P q (wideFrobeniusAlgebra (F m))),
        Function.Injective f ∧
        (∀ x, wideCommonRamificationDerivation (wideFrobeniusAlgebra (F m)) q hq
          (wideFrobeniusAlgebra_stable (F m)) (f x) = f (D x)) ∧
        f.comp j = ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion (hMono hm)) := by
  let S := fun m => wideFrobeniusAlgebra (F m)
  have hBase (a : Q q) : p (algebraMap (Q q) A a) =
      wideCommonRamificationRealization C q hq (algebraMap (Q q) (P q C) a) := by
    rw [← j.commutes, hLower]
    change wideCommonRamificationRealization (S n) q hq ((1 : S n) ⊗ₜ[R₀] a) =
      wideCommonRamificationRealization C q hq ((1 : C) ⊗ₜ[R₀] a)
    rw [wideCommonRamificationRealization_right, wideCommonRamificationRealization_right]
  have hD (a : Q q) :
      D (algebraMap (Q q) A a) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q a) := by
    apply hp
    rw [← hDiff, ← j.commutes a, hLower, ← j.commutes, hLower,
      wideCommonRamificationRealization_differential (S n) q hq (wideFrobeniusAlgebra_stable (F n))]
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
    X D p hp hBase hDiff U Y hGen hY G hTaylor (1 : Matrix ι ι (Q q)) W hMatrix' n
  let m := Classical.choose stage
  have hm : n ≤ m := (Classical.choose_spec stage).1
  let embedding := (Classical.choose_spec stage).2
  let f := Classical.choose embedding
  have hf := (Classical.choose_spec embedding).1
  have hReal := (Classical.choose_spec embedding).2.1
  have hF := (Classical.choose_spec embedding).2.2
  have hLower' (a : P q (S n)) : wideCommonRamificationRealization (S m) q hq (f (j a)) =
      wideCommonRamificationRealization (S n) q hq (AlgHom.id (Q q) (P q (S n)) a) :=
    (hReal (j a)).trans (hLower a)
  have hSquare : f.comp j = ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion (hMono hm)) := by
    have h := actualCoverStageEmbedding_over_lower hq (hMono hm) j (AlgHom.id (Q q) (P q (S n))) f hLower'
    rwa [AlgHom.comp_id] at h
  exact ⟨hD, m, hm, f, hf, hF, hSquare⟩

end EValuesFactorization
