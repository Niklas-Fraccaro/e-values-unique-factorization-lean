import EValuesFactorization.ActualCoverDeckArithmetic
import EValuesFactorization.ActualProperCoverRefinedTower
import EValuesFactorization.AbsoluteCoverKummerFactors

/-! Arithmetic realization over the proper lower quotient in an actual stage. -/

noncomputable section

open HahnSeries StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix Polynomial TensorProduct WideE

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "I" d:max => Fin (d + 1)
local notation "B" => (LaurentSeries κ)[X]
local notation "F" => RatFunc κ⸨X⸩
local notation "R₀" => LaurentPolynomial κ
local notation "Q" => RamifiedLogBase κ
local notation "P" => RamifiedRelativeStage κ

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
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

private theorem actualCoverTaylor_membership_of_strict_or_wide
    {C : Subalgebra R₀ WidePunctured} {d₀ d₁ : ℕ}
    (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (lower : Matrix (I d₀) (I d₀) (LaurentSeries κ)) (upper : Matrix (I d₁) (I d₁) (LaurentSeries κ))
    (hTaylorLower : ∀ i j, ∃ u : C, wideLaurentTaylor u.val = lower i j)
    (hStrict : (∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = lower i j) →
      ∀ i j, ∃ u : strictInWideLaurent, wideLaurentTaylor u.val = upper i j)
    (hWide : (∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = lower i j) →
      ∀ i j, ∃ u : WidePunctured, wideLaurentTaylor u = upper i j) :
    ∀ i j, ∃ u : C, wideLaurentTaylor u.val = upper i j := by
  rcases hClass with rfl | rfl
  · exact hStrict hTaylorLower
  · have hWideLower (i j : I d₀) : ∃ u : WidePunctured, wideLaurentTaylor u = lower i j := by
      obtain ⟨u, hu⟩ := hTaylorLower i j
      exact ⟨u.val, hu⟩
    intro i j
    obtain ⟨u, hu⟩ := hWide hWideLower i j
    exact ⟨⟨u, by trivial⟩, hu⟩

set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 85000 in
set_option maxRecDepth 4096 in
/-- Arithmetic realization of the literal upper frame gives a later actual
stage and the exact numerical square on the proper adjoint quotient. -/
theorem exists_actualCoverGroupQuotient_over_properLower_of_tameFormalCoverPoints
    {d₀ d₁ : ℕ} (lower : FourierCoverDeckFrame κ d₀)
    {q₀ : ℕ} (hOriginDegree : lower.originDegree = q₀) (hOriginPos : 0 < q₀)
    {Base R S H ι α : Type*} [CommRing Base] [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra Base R] [Algebra κ R] [Algebra κ S] [Algebra R S] [IsScalarTower κ R S] [HopfAlgebra κ H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor κ R S H) (n : ι → ℕ)
    (splitIn : ∀ i, MuCoordinateAlgebra κ (n i) →ₐc[κ] H)
    (splitOut : ∀ i, H →ₐc[κ] MuCoordinateAlgebra κ (n i))
    (hSplit : ∀ i, Function.LeftInverse (splitOut i) (splitIn i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (splitIn i : MuCoordinateAlgebra κ (n i) →ₐ[κ] H))))
    {m : ℕ} (hm : 0 < m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation κ R R) (D : Derivation κ S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (b₀ : R →ₐ[κ] F) (b₁ : S →ₐ[κ] F)
    (hb₀ : ∀ a, formalAmbientDerivation q₀ hOriginPos.ne' (b₀ a) = b₀ (δ a))
    (hb₁ : ∀ a, formalAmbientDerivation (q₀ * m)
        (Nat.mul_pos hOriginPos hm).ne' (b₁ a) = b₁ (D a))
    (hMatch : ∀ a : R, b₁ (algebraMap R S a) = TateDisk.formalRatFuncExpand κ m hm (b₀ a))
    (base : Base →+* LaurentLogBase κ)
    (hBase : ∀ a : Base, b₀ (algebraMap Base R a) = formalBaseEmbedding (base a))
    (Y₀ : Matrix (I d₀) (I d₀) R)
    (hGen : Algebra.adjoin Base (Set.range fun ij : I d₀ × I d₀ => Y₀ ij.1 ij.2) = ⊤)
    (W₀ V₀ : (Matrix (I d₀) (I d₀) (LaurentLogBase κ))ˣ)
    (hNorm₀ : Y₀.map b₀.toRingHom = W₀.val.map formalBaseEmbedding.toRingHom *
      lower.prefactor.val.map ((RatFunc.C : κ⸨X⸩ →+* F).comp
        (TateDisk.formalLaurentExpand κ q₀ hOriginPos)) *
        V₀.val.map formalBaseEmbedding.toRingHom)
    (U : (Matrix (I d₁) (I d₁) H)ˣ) (Y₁ : (Matrix (I d₁) (I d₁) S)ˣ)
    (hY : Y₁.val.map T.coaction.toRingHom =
      Y₁.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[κ] S ⊗[κ] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[κ] S ⊗[κ] H).toRingHom)
    {qi : ℕ} (hqi : 0 < qi) (ζ ζi : κˣ)
    (hζ : IsPrimitiveRoot (ζ : κ) (q₀ * m)) (hζi : IsPrimitiveRoot (ζi : κ) qi)
    (wt : (α →₀ ℤ) →+ κ) (hwt : Function.Injective wt)
    (A : Matrix (I d₁) (I d₁) (LaurentPolynomial κ))
    (YOrigin : (Matrix (I d₁) (I d₁) B)ˣ) (YInf : (Matrix (I d₁) (I d₁) (LaurentLattice α B))ˣ)
    (hImage : Y₁.val.map b₁.toRingHom = YOrigin.val.map stage38_logAmbient)
    (hOrigin : matrixDerivative (formalLaurentLogDerivation (q₀ * m)) YOrigin.val =
      (((single (1 : ℤ) (1 : κ) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand κ (q₀ * m) (Nat.mul_pos hOriginPos hm))).map
        Polynomial.C) * YOrigin.val)
    (hInf : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) wt) YInf.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* LaurentLattice α B).mapMatrix
        (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
          (TateDisk.formalLaurentExpand κ qi hqi)).map Polynomial.C) * YInf.val)
    {C : Subalgebra R₀ WidePunctured} {ds : ℕ → ℕ}
    (frames : ∀ a, BroadArithmeticFrame (Fin (ds a)))
    (stages : ∀ a, RamifiedFundamental (frames a) 0) (stageIndex : ℕ)
    (hFC : ∀ a, wideFrobeniusAlgebra (frames a) ≤ C)
    (hMono : Monotone (fun a => wideFrobeniusAlgebra (frames a)))
    (hCover : ∀ u : C, ∃ a, (u : WidePunctured) ∈ wideFrobeniusAlgebra (frames a))
    (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (hTaylorLower : ∀ i j, ∃ u : C, wideLaurentTaylor u.val = lower.prefactor.val i j)
    (hOld : (stages stageIndex).degree ∣ q₀ * m)
    {Arel Hcover : Type} [CommRing Arel] [CommRing Hcover] [HopfAlgebra κ Hcover] [Algebra κ Arel]
    [Algebra (Q (q₀ * m)) Arel] [IsScalarTower κ (Q (q₀ * m)) Arel]
    (X : AffineHopfTorsor κ (Q (q₀ * m)) Arel Hcover) (Drel : Derivation κ Arel Arel)
    (hX : ∀ x, tensorDerivation Drel (X.coaction x) = X.coaction (Drel x))
    (aRel : S →ₐ[κ] Arel) (pRel : Arel →ₐ[κ] F) (pRel_injective : Function.Injective pRel)
    (hUpper : pRel.comp aRel = b₁)
    (hDrel : ∀ a, formalAmbientDerivation (q₀ * m)
      (Nat.mul_pos hOriginPos hm).ne' (pRel a) = pRel (Drel a))
    {L K : Type} [CommRing L] [CommRing K] [HopfAlgebra κ K] [Algebra κ L]
    [Algebra (Q (q₀ * m)) L] [IsScalarTower κ (Q (q₀ * m)) L]
    (Z : AffineHopfTorsor κ (Q (q₀ * m)) L K)
    (i₀ : L →ₐ[Q (q₀ * m)]
      P (q₀ * m) (wideFrobeniusAlgebra (frames stageIndex)))
    (i₁ : L →ₐ[Q (q₀ * m)] Arel)
    (hLower : ∀ a, pRel (i₁ a) = wideCommonRamificationRealization (wideFrobeniusAlgebra (frames stageIndex))
      (q₀ * m) (Nat.mul_pos hOriginPos hm) (i₀ a))
    (Ucover : (Matrix (I d₁) (I d₁) Hcover)ˣ)
    (hGenCover : Algebra.adjoin κ (Set.range fun ij : I d₁ × I d₁ => Ucover.val ij.1 ij.2) = ⊤)
    (hYCover : (Y₁.val.map aRel.toRingHom).map X.coaction.toRingHom =
      (Y₁.val.map aRel.toRingHom).map (Algebra.TensorProduct.includeLeft : Arel →ₐ[κ] Arel ⊗[κ] Hcover).toRingHom *
        Ucover.val.map (Algebra.TensorProduct.includeRight : Hcover →ₐ[κ] Arel ⊗[κ] Hcover).toRingHom) :
    letI : HopfAlgebra κ (widePVGroup (stages stageIndex)) := widePVGroupHopf (stages stageIndex)
    letI := widePVActualStageHopf (stages stageIndex)
    ∀ (j₀ : K →ₐc[κ] widePVGroup (stages stageIndex)) (j₁ : K →ₐc[κ] Hcover),
      (∀ a, ramifiedRelativeNativeCoaction hOld (widePVActualStageTorsor (stages stageIndex)) (i₀ a) =
        Algebra.TensorProduct.map (i₀.restrictScalars κ)
          ((widePVActualStageGroupEquiv (stages stageIndex)).symm.toBialgHom.comp j₀ : K →ₐ[κ] _)
          (Z.coaction a)) →
      (∀ a, X.coaction (i₁ a) =
        Algebra.TensorProduct.map (i₁.restrictScalars κ) (j₁ : K →ₐ[κ] Hcover) (Z.coaction a)) →
      ∃ (later : ℕ) (h : stageIndex ≤ later),
        letI : HopfAlgebra κ (widePVGroup (stages later)) := widePVGroupHopf (stages later)
        ∃ (t : widePVGroup (stages stageIndex) →ₐc[κ] widePVGroup (stages later))
          (v : Hcover →ₐc[κ] widePVGroup (stages later)),
          Function.Injective v ∧
          Function.Surjective (fun z : widePVGroup (stages later) →ₐ[κ] κ =>
            z.comp (v : Hcover →ₐ[κ] widePVGroup (stages later))) ∧
          v.comp j₁ = t.comp j₀ ∧ IsWidePVNumericalTransition (stages stageIndex) (stages later) (hMono h) t := by
  subst q₀
  letI : HopfAlgebra κ (widePVGroup (stages stageIndex)) := widePVGroupHopf (stages stageIndex)
  letI := widePVActualStageHopf (stages stageIndex)
  intro j₀ j₁ h₀ h₁
  let hq := Nat.mul_pos lower.originDegree_pos hm
  let realization := exists_realizedCoverDeckFrame_of_formalCoverPoints (d₀ := d₀) (d₁ := d₁) lower
    (Base := Base) (R := R) (S := S) (H := H) (ι := ι) (α := α)
    T n splitIn splitOut hSplit hGroup (m := m) hm hn
    δ D hD hT b₀ b₁ hb₀ hb₁ hMatch base hBase Y₀ hGen W₀ V₀ hNorm₀ U Y₁ hY
    hqi ζ ζi hζ hζi wt hwt A YOrigin YInf hImage hOrigin hInf
  let upper := Classical.choose realization
  let finiteFactor := Classical.choose_spec realization
  let W := Classical.choose finiteFactor
  have hFactor := (Classical.choose_spec finiteFactor).2.2.2.1
  have hTaylorClass := (Classical.choose_spec finiteFactor).2.2.2.2
  let kummerFactor := exists_absoluteCoverKummerFactor_of_factorization (k := κ) (ι := I d₁)
    hq YOrigin.val upper.prefactor.val W.val hFactor
  let Wq := Classical.choose kummerFactor
  have hWq := Classical.choose_spec kummerFactor
  let Yrel : (Matrix (I d₁) (I d₁) Arel)ˣ :=
    Units.map (aRel.toRingHom.mapMatrix (m := I d₁)).toMonoidHom Y₁
  have hImageRel : Yrel.val.map pRel.toRingHom = YOrigin.val.map stage38_logAmbient :=
    (Matrix.ext fun i j => AlgHom.congr_fun hUpper (Y₁.val i j)).trans hImage
  have hTaylor : ∀ i j, ∃ u : C, wideLaurentTaylor u.val = upper.prefactor.val i j :=
    actualCoverTaylor_membership_of_strict_or_wide hClass lower.prefactor.val upper.prefactor.val hTaylorLower
      (fun h => (hTaylorClass.1 h).1) (fun h => (hTaylorClass.2 h).1)
  exact exists_actualCoverGroupQuotient_over_properLower_in_tower (C := C) (d := ds)
    frames stages stageIndex hFC hMono hCover
    (q := lower.originDegree * m) hq hOld (A := Arel) (H := Hcover) (ι := I d₁)
    Z X Drel hX i₀ i₁ pRel pRel_injective hLower hDrel Ucover Yrel hGenCover hYCover
    upper.prefactor.val hTaylor Wq (hImageRel.trans hWq) j₀ j₁ h₀ h₁

end EValuesFactorization
