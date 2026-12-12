import EValuesFactorization.AbelianCoverArithmetic
import EValuesFactorization.ArithmeticInfinityTower

/-! Arithmetic of finite abelian covers of differentially embedded Laurent torsors. -/

namespace EValuesFactorization

noncomputable section

open Function StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix TensorProduct WideE

local notation "k" => WideE.AlgebraicComplex
local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R" => LaurentPolynomial k
local notation "Q" => LaurentLogBase κ

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 130000 in
private theorem exists_arithmeticFrobeniusAlgebra_containing_range
    {A : Type} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    {C : Subalgebra R WidePunctured} (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (f : A →ₐ[R] WidePunctured) (hf : ∀ a, f a ∈ C) :
    ∃ (d : ℕ) (F : BroadArithmeticFrame (Fin d)) (_W : RamifiedFundamental F 0),
      wideFrobeniusAlgebra F ≤ C ∧ HasArithmeticInfinityFrame F.system ∧
      ∀ a, f a ∈ wideFrobeniusAlgebra F := by
  have hFinite : (⊤ : Subalgebra R A).FG := Algebra.FiniteType.out
  obtain ⟨s, hs⟩ := hFinite
  let t (i : s) := f i.val
  have hCover {d : ℕ} (F : BroadArithmeticFrame (Fin d)) (hGen : ∀ i : s, t i ∈ wideFrobeniusAlgebra F)
      (a : A) : f a ∈ wideFrobeniusAlgebra F := by
    have hAdjoin : Algebra.adjoin R (↑s : Set A) ≤ (wideFrobeniusAlgebra F).comap f :=
      Algebra.adjoin_le fun a ha => hGen ⟨a, ha⟩
    apply hAdjoin
    rw [hs]
    trivial
  have hFrame : ∃ (d : ℕ) (F : BroadArithmeticFrame (Fin d)),
      wideFrobeniusAlgebra F ≤ C ∧ HasArithmeticInfinityFrame F.system ∧
      ∀ i : s, t i ∈ wideFrobeniusAlgebra F := by
    rcases hClass with rfl | rfl
    · let u (i : s) : strictInWideLaurent := ⟨t i, hf i.val⟩
      obtain ⟨d, F, _, hIn, hInf⟩ := exists_strictFrobeniusAlgebra_finite_with_infinity u
      exact ⟨d, strictFrame_toBroad F, strictFrame_algebra_le_strictInWide F, hInf, hIn⟩
    · obtain ⟨d, F, _, hIn, hInf⟩ := exists_wideFrobeniusAlgebra_finite_with_infinity t
      exact ⟨d, F, le_top, hInf, hIn⟩
  obtain ⟨d, F, hF, hInf, hIn⟩ := hFrame
  have hZero : Stage17ActualEulerFrameRelation κ F.system 0
      (0 : Matrix (Fin d) (Fin d) (subfieldEntireFunctionAlgebra κ)) := by
    intro z i j
    have hzero (a b : Fin d) : ((0 : Matrix (Fin d) (Fin d)
        (subfieldEntireFunctionAlgebra κ)) a b).val.val = (0 : ℂ → ℂ) := rfl
    simp [hzero]
  obtain ⟨W⟩ := F.exists_ramifiedFundamental 0 hZero
  exact ⟨d, F, W, hF, hInf, hCover F hIn⟩

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 4096 in
/-- A finite abelian differential cover of any embedded Laurent E-torsor
has a faithful upper frame in the same arithmetic class. -/
theorem exists_equivariantAbelianCoverArithmetic_of_laurentEmbedding
    {A S J G : Type} [CommRing A] [CommRing S] [IsDomain S] [CommRing J] [CommRing G]
    [Algebra k A] [Algebra k S] [Algebra R A] [Algebra R S]
    [IsScalarTower k R A] [IsScalarTower k R S]
    [HopfAlgebra k J] [HopfAlgebra k G]
    {C : Subalgebra R WidePunctured} (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (T : AffineHopfTorsor k R A J) (U : AffineHopfTorsor k R S G)
    (i : A →ₐ[R] S) (hi : Injective i) (j : J →ₐc[k] G)
    (hEquiv : ∀ a, U.coaction (i a) =
      Algebra.TensorProduct.map (i.restrictScalars k) (j : J →ₐ[k] G) (T.coaction a))
    (hFinite : letI : Algebra A S := i.toAlgebra; Module.Finite A S)
    (hEtale : letI : Algebra A S := i.toAlgebra; Algebra.Etale A S)
    (hKernelFinite : Module.Finite k (G ⧸ hopfKernelIdeal j))
    (hKernelAbelian :
      let K := G ⧸ hopfKernelIdeal j
      letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
      ∀ a b : K →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    (δ : Derivation k A A) (D : Derivation k S S)
    (hT : ∀ a, tensorDerivation δ (T.coaction a) = T.coaction (δ a))
    (hU : ∀ a, tensorDerivation D (U.coaction a) = U.coaction (D a))
    (hD : ∀ a, D (i a) = i (δ a))
    (e : A →ₐ[R] WidePunctured) (he : Injective e) (hC : ∀ a, e a ∈ C)
    (heD : ∀ a, wideEulerDerivation (e a) = e (δ a)) :
    letI : Algebra A S := i.toAlgebra
    letI : IsScalarTower k A S := IsScalarTower.of_algHom (i.restrictScalars k)
    ∃ (upper : ActualUpperTorsorData (A := A) D (U.coaction.restrictScalars k))
      (deck : FourierCoverDeckFrame k upper.rank),
      deck.connection = (((LaurentPolynomial.T (-1) : R) • upper.system)ᵀ) ∧
      ∀ u v, ∃ f g : C, wideLaurentTaylor f.val = deck.prefactor.val u v ∧
        wideLaurentTaylor g.val = (deck.prefactor⁻¹).val u v := by
  letI : Algebra.FiniteType R A := T.finiteType
  obtain ⟨d, F, W, hF, hInf, hIn⟩ := exists_arithmeticFrobeniusAlgebra_containing_range hClass e hC
  letI : CommRing W.candidate := W.candidate.toCommRing
  letI : Algebra k W.candidate := (W.candidate.restrictScalars κ).algebra
  letI : Algebra k (RatFunc (LaurentSeries κ)) := inferInstanceAs (Algebra κ (RatFunc (LaurentSeries κ)))
  let t : WidePunctured →ₐ[k] RatFunc (LaurentSeries κ) := wideRamifiedTaylor W.degree W.positive
  let f := t.comp (e.restrictScalars k)
  have hCandidate (a : A) : f a ∈ W.candidate := by
    let u : wideFrobeniusAlgebra F := ⟨e a, hIn a⟩
    let v := u ⊗ₜ[R] (1 : RamifiedLogBase k W.degree)
    have hv : (wideRamifiedStageEquiv W v).val = f a :=
      (wideRamifiedStageEquiv_coe W v).trans (wideRamifiedStageMap_scalar W u)
    exact hv ▸ (wideRamifiedStageEquiv W v).property
  let D₀ : Subalgebra k (RatFunc (LaurentSeries κ)) := W.candidate.restrictScalars κ
  let fW : A →ₐ[k] W.candidate := f.codRestrict D₀ hCandidate
  have hf : Injective fW := fun _ _ h =>
    he (wideRamifiedTaylor_injective W.degree W.positive (congrArg Subtype.val h))
  have hfD (a : A) : widePVCandidateDerivation W (fW a) = fW (δ a) := by
    apply Subtype.ext
    rw [widePVCandidateDerivation_coe]
    change formalAmbientDerivation W.degree W.positive (wideRamifiedTaylor W.degree W.positive (e a)) =
      wideRamifiedTaylor W.degree W.positive (e (δ a))
    rw [wideRamifiedTaylor_euler, heD]
  have hfBase (a : R) : fW (algebraMap R A a) =
      algebraMap Q W.candidate (stage17_laurentBasePullback k W.degree a) := by
    apply Subtype.ext
    change wideRamifiedTaylor W.degree W.positive (e (algebraMap R A a)) =
      stage17_laurentAmbientPullback k W.degree a
    rw [e.commutes]
    exact wideRamifiedTaylor_laurent W.degree W.positive a
  exact exists_equivariantAbelianCoverArithmetic W hClass hF hInf T U i hi j hEquiv hFinite hEtale
    hKernelFinite hKernelAbelian δ D hT hU hD fW hf hfD hfBase

end

end EValuesFactorization
