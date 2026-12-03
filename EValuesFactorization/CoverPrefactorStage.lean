import EValuesFactorization.ActualCoverStage
import EValuesFactorization.CoverRealization

/-! Laurent prefactors of a generating frame suffice for realization in an actual stage. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped WideE TensorProduct LaurentSeries Matrix

local notation "k₀" => WideE.AlgebraicComplex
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
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096

private theorem mem_actualRange_of_coverPrefactor
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    {ι : Type} [Fintype ι] (F : Matrix ι ι (LaurentSeries k₀))
    (hTaylor : ∀ i j, ∃ f : C, wideLaurentTaylor f.val = F i j)
    (B₁ B₂ : Matrix ι ι (Q q)) (M : Matrix ι ι L₀)
    (hMatrix : M =
      B₁.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom)) *
      F.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp (stage38_laurentRamification q hq.ne').toRingHom) *
      B₂.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom))) :
    ∀ i j, M i j ∈ (wideCommonRamificationRealization C q hq).range := by
  choose f hf using hTaylor
  let w := wideCommonRamificationRealization C q hq
  have hB (B : Matrix ι ι (Q q)) (i j : ι) :
      (B.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom))) i j ∈
        w.range :=
    ⟨(1 : C) ⊗ₜ[R₀] B i j, wideCommonRamificationRealization_right C q hq (B i j)⟩
  have hF (i j : ι) :
      (F.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp
        (stage38_laurentRamification q hq.ne').toRingHom)) i j ∈ w.range := by
    refine ⟨f i j ⊗ₜ[R₀] (1 : Q q), ?_⟩
    change w (f i j ⊗ₜ[R₀] (1 : Q q)) = RatFunc.C (stage38_laurentRamification q hq.ne' (F i j))
    rw [wideCommonRamificationRealization_left]
    change RatFunc.C (stage38_laurentRamification q hq.ne' (wideLaurentTaylor (f i j).val)) = _
    exact congrArg (fun v => RatFunc.C (stage38_laurentRamification q hq.ne' v)) (hf i j)
  have hMul {M₁ M₂ : Matrix ι ι L₀} (h₁ : ∀ i j, M₁ i j ∈ w.range)
      (h₂ : ∀ i j, M₂ i j ∈ w.range) (i j : ι) : (M₁ * M₂) i j ∈ w.range := by
    rw [Matrix.mul_apply]
    exact w.range.sum_mem fun a _ => w.range.mul_mem (h₁ i a) (h₂ a j)
  rw [hMatrix]
  exact hMul (hMul (hB B₁) hF) (hB B₂)

/-- If the Laurent prefactors of a generating cover frame are actual in the
chosen class, multiplying by its finite Laurent–log factors and passing to a
later stage realizes the formal cover point. -/
theorem exists_actualCoverStageEmbedding_of_frame
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    (S : ℕ → Subalgebra R₀ WidePunctured) (hSC : ∀ n, S n ≤ C) (hS : Monotone S)
    (hCover : ∀ a : C, ∃ n, (a : WidePunctured) ∈ S n)
    (hStable : ∀ n x, x ∈ S n → widePuncturedDerivation x ∈ S n)
    {A H ι : Type} [CommRing A] [CommRing H] [Fintype ι] [DecidableEq ι]
    [Algebra k₀ A] [Algebra (Q q) A] [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : WideE.AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (p : A →ₐ[k₀] L₀) (hp : Function.Injective p)
    (hBase : ∀ a : Q q, p (algebraMap (Q q) A a) = wideCommonRamificationRealization C q hq
      (algebraMap (Q q) (P q C) a))
    (hDiff : ∀ x, formalAmbientDerivation q hq.ne' (p x) = p (D x))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι A)ˣ)
    (hGen : Algebra.adjoin k₀ (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map X.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k₀] A ⊗[k₀] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k₀] A ⊗[k₀] H).toRingHom)
    (F : Matrix ι ι (LaurentSeries k₀)) (hTaylor : ∀ i j, ∃ f : C, wideLaurentTaylor f.val = F i j)
    (B₁ B₂ : Matrix ι ι (Q q))
    (hMatrix : Y.val.map p.toRingHom =
      B₁.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom)) *
      F.map ((RatFunc.C : LaurentSeries k₀ →+* L₀).comp (stage38_laurentRamification q hq.ne').toRingHom) *
      B₂.map (fun b => formalBaseEmbedding (b.map (KummerExtension.toLaurent k₀ q).toRingHom)))
    (n : ℕ) :
    ∃ (m : ℕ), n ≤ m ∧ ∃ f : A →ₐ[Q q] P q (S m), Function.Injective f ∧
      (∀ x, wideCommonRamificationRealization (S m) q hq (f x) = p x) ∧
      (∀ x, wideCommonRamificationDerivation (S m) q hq (hStable m) (f x) = f (D x)) := by
  letI : Algebra.FiniteType (Q q) A := X.finiteType
  have hFrame := coverFrame_entries_generate X U Y hGen hY
  have hElems := mem_actualRange_of_coverPrefactor (C := C) hq F hTaylor B₁ B₂ _ hMatrix
  apply exists_actualCoverStageEmbedding_of_generators (C := C) (q := q) hq S hSC hS hCover
    hStable (A := A) D p hp hBase hDiff (Set.range fun ij : ι × ι => Y.val ij.1 ij.2) hFrame ?_ n
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hElems i j

end EValuesFactorization
