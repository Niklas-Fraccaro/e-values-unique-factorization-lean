import EValuesFactorization.WidePVAbsoluteStage
import EValuesFactorization.ArithmeticInfinityFrame
import EValuesFactorization.ChosenProperAdjoint
import EValuesFactorization.DifferentialFrameQuotient
import EValuesFactorization.DerivedAdjointFactorialCover
import EValuesFactorization.FactorialCoverCyclicLift
import EValuesFactorization.MarkedProperAdjointLowerProduct
import EValuesFactorization.ActualCyclicLiftConstruction
import EValuesFactorization.ActualUpperTorsor
import EValuesFactorization.DeckPullbackPeriod
import EValuesFactorization.ExactDifferentialConstantsOfFiniteCover
import EValuesFactorization.ProperLowerCandidateEmbedding
import EValuesFactorization.ProperLowerGeneratingFrame
import EValuesFactorization.ProperQuotientLog
import EValuesFactorization.WidePVMarkedCoverArithmetic
import EValuesFactorization.WidePVAdjointFactorialLocalization
import WideE.Pianzola

/-! Every selected numerical stage has its actual factorial adjoint
cover realized over the same marked lower quotient. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped LaurentSeries Matrix TensorProduct Polynomial WideE

local notation "k" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k
local notation "K" => FractionRing exponentialAlgebra
local notation "L" => RatFunc (LaurentSeries k)

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
  actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
  widePVGroupCoordinateRing Algebra.toModule
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra

local instance actualAdjointGroundClosed : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed
local instance actualAdjointExponentialGround : Algebra k exponentialAlgebra := exponentialAlgebra.algebra

private theorem actualAdjoint_relativeDeckPoint
    {κ G H : Type} [Field κ] [CommRing G] [HopfAlgebra κ G]
    [CommRing H] [HopfAlgebra κ H]
    {q : ℕ} (hq : 0 < q) (ζ : κ) (hζ : IsPrimitiveRoot ζ q)
    (j : (Fin q → Polynomial H) ≃ₐ[κ] G) (r : G →ₐ[κ] H)
    (hr : r = absoluteDeckRelativeRestriction j ⟨0, hq⟩)
    (p : H →ₐ[κ] κ) (g : G →ₐ[κ] κ)
    (hg : g = (polynomialDeckPoint
      ((kummerLogDeckBranches hq ζ hζ).symm 1) 0 p).comp j.symm.toAlgHom) :
    p.comp r = g := by
  let e := kummerLogDeckBranches hq ζ hζ
  have he : e.symm (1 : rootsOfUnity q κ) = ⟨0, hq⟩ :=
    e.symm_apply_eq.mpr (kummerLogDeckBranches_zero hq ζ hζ).symm
  change g = (polynomialDeckPoint (e.symm 1) 0 p).comp j.symm.toAlgHom at hg
  rw [he] at hg
  exact (congrArg (fun u : G →ₐ[κ] H => p.comp u) hr).trans
    ((absoluteDeckRelativeRestriction_comp_point j ⟨0, hq⟩ p).trans hg.symm)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 4096 in
/-- Construct and realize the literal factorial central cover of one
actual proper adjoint quotient in the chosen arithmetic tower. -/
theorem exists_widePVActualAdjointCoverRealization
    {ds : ℕ → ℕ} (frames : ∀ i, BroadArithmeticFrame (Fin (ds i)))
    (stages : ∀ i, RamifiedFundamental (frames i) 0)
    {C : Subalgebra R WidePunctured} (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (hFC : ∀ a, wideFrobeniusAlgebra (frames a) ≤ C)
    (hV : Monotone fun a => wideFrobeniusAlgebra (frames a))
    (hCoverage : ∀ u : C, ∃ a, (u : WidePunctured) ∈ wideFrobeniusAlgebra (frames a))
    (hInf : ∀ a, HasArithmeticInfinityFrame (frames a).system) (n : ℕ) :
    HasFactorialAdjointCoverRealization frames stages hV n := by
  classical
  let W := stages n
  let q := W.degree
  let S₀ := wideFrobeniusAlgebra (frames n)
  let P₀ := RamifiedRelativeStage k q S₀
  let Z₀ := RamifiedLogBase k q
  let H₀ := widePVGroup W
  letI : HopfAlgebra k H₀ := widePVGroupHopf W
  letI : IsDomain H₀ := widePVGroup_isDomain W
  letI : Algebra.FiniteType k H₀ := widePVGroup_finiteType W
  let ρ₀ := widePVPublicStageCoaction W
  have hAbsolute := exists_widePVAbsoluteStage W
  obtain ⟨hq, ζ, hζ, G, ringG, hopfG, T, j, r, φ, E, hT, hr, _, hE, hρ, hRoot, hLog⟩ := hAbsolute
  letI : CommRing G := ringG
  letI : HopfAlgebra k G := hopfG
  letI : Group (H₀ →ₐ[k] k) := hopfPointGroup
  letI : Group (G →ₐ[k] k) := hopfPointGroup
  letI : NeZero q := ⟨hq.ne'⟩
  let e := kummerLogDeckBranches hq ζ hζ
  let Γ := rootsOfUnity q k
  letI : Fintype Γ := Fintype.ofEquiv (Fin q) e
  letI : DecidableEq Γ := Classical.decEq _
  have hE' (p : H₀ →ₐ[k] k) (c : Γ) (a : Multiplicative k) := hE p (c, a)
  obtain ⟨Q, hQ, hDetect, J, ringJ, hopfJ, domJ, ftJ, hKilling, hUnits, i, hi, hKer, hLiteral, hDeck⟩ :=
    exists_chosenProperAdjoint_withLiteralAdjoint e j.symm φ E hE'
  letI : CommRing J := ringJ
  letI : HopfAlgebra k J := hopfJ
  letI : IsDomain J := domJ
  letI : Algebra.FiniteType k J := ftJ
  letI : IsKilling k (hopfInvariantDerivations k J) := hKilling
  letI : CommRing Q.base := Q.base.toCommRing
  letI : Algebra k Q.base := Q.base.algebra
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Group (J →ₐ[k] k) := hopfPointGroup
  obtain ⟨aLog, θ₀, θ, I, hI, f, ℓ, hMarks⟩ := hDeck
  let J₀ := Γ → J
  have hJ₀ : letI : Algebra k J₀ := I.toBialgebra.toAlgebra; Algebra.FiniteType k J₀ := by
    letI : Algebra k J₀ := Pi.algebra Γ (fun _ => J)
    have hStd : Algebra.FiniteType k J₀ :=
      @finiteType_deckCoordinateProduct k J Γ _ _ _ _ ftJ
    exact congrArg (fun a : Algebra k J₀ => @Algebra.FiniteType k J₀ _ _ a) hI.symm ▸ hStd
  letI : Algebra k J₀ := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k J₀ := I
  letI : Algebra.FiniteType k J₀ := hJ₀
  unfold AbsoluteAdjointDeckMarks at hMarks
  obtain ⟨hθ, hθOne, hθMul, hf, hf₀, hℓ, hℓOne, hℓMul, hℓComp⟩ := hMarks
  let uΓ := @AlgEquiv.ofRingEquiv k J₀ J₀ _ _ _
    I.toBialgebra.toAlgebra (Pi.algebra Γ (fun _ => J)) (RingEquiv.refl _) (fun b =>
      RingHom.congr_fun (congrArg (fun A : Algebra k J₀ => A.algebraMap) hI) b)
  letI : Algebra.Smooth k J := hopfSmooth_of_isReduced
  letI : ConnectedSpace (PrimeSpectrum J) := inferInstance
  let j₀ := BialgHom.comp Q.projection i
  have hj₀ : Injective j₀ := Q.projection_injective.comp hi
  let D₀ := wideCommonRamificationDerivation S₀ q hq (wideFrobeniusAlgebra_stable (frames n))
  let dS := wideStageEulerDerivation S₀ (wideFrobeniusAlgebra_stable (frames n))
  have hdS (x : R) : dS (algebraMap R S₀ x) = algebraMap R S₀ (WideE.laurentEulerDerivation x) :=
    wideStageEulerDerivation_algebraMap S₀ (wideFrobeniusAlgebra_stable (frames n)) x
  have hD₀ (x : R) : D₀ (algebraMap R P₀ x) = algebraMap R P₀ (WideE.laurentEulerDerivation x) := by
    change ramifiedRelativeStageEulerDerivation k hq dS hdS
      ((algebraMap R S₀ x) ⊗ₜ[R] (1 : Z₀)) =
      (algebraMap R S₀ (WideE.laurentEulerDerivation x)) ⊗ₜ[R] (1 : Z₀)
    rw [ramifiedRelativeStageEulerDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero,
      add_zero, hdS]
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing k
  letI : IsDomain P₀ := wideCommonRamification_isDomain S₀ q hq
  have hConst := wideCommonRamification_constants S₀ q hq (wideFrobeniusAlgebra_stable (frames n))
  obtain ⟨d₀, U, Y, C₀, T₀, δ, _, _, hY, hδR, hδ, hρT, hTD, _⟩ :=
    exists_differentialFrameQuotient T f hf WideE.laurentEulerDerivation D₀ hD₀ hT hConst
  let A := coverFrameSubalgebra R Y
  letI : SMul k R := (inferInstance : Algebra k R).toSMul
  let lowerGround : Algebra k A := A.algebra'
  letI : Algebra k A := lowerGround
  letI : SMul k A := lowerGround.toSMul
  let lowerModule : Module k A := @Algebra.toModule k A _ _ lowerGround
  letI : Module k A := lowerModule
  letI : MulAction k A := lowerModule.toDistribMulAction.toMulAction
  letI : Algebra R A := A.algebra
  letI : SMul R A := A.algebra.toSMul
  letI : IsScalarTower k R A :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply k R P₀ x)
  obtain ⟨Y₀, C₀', hGen₀, hY₀⟩ := exists_properLowerGeneratingFrame Y δ C₀ hY
  let u := KummerExtension k q
  let β := KummerExtension.power k q 1
  let bK : u →ₐ[R] P₀ := (Algebra.TensorProduct.includeRight : Z₀ →ₐ[R] P₀).comp
    (IsScalarTower.toAlgHom R u Z₀)
  have hbK : Injective bK := by
    intro x y heq
    have h := congrArg (wideCommonRamificationRealization S₀ q hq) heq
    change wideCommonRamificationRealization S₀ q hq ((1 : S₀) ⊗ₜ[R] Polynomial.C x) =
      wideCommonRamificationRealization S₀ q hq ((1 : S₀) ⊗ₜ[R] Polynomial.C y) at h
    rw [wideCommonRamificationRealization_right, wideCommonRamificationRealization_right,
      Polynomial.map_C, Polynomial.map_C] at h
    exact (KummerExtension.toLaurent k q).injective (Polynomial.C_injective (formalBaseEmbedding_injective h))
  have hRel (p : H₀ →ₐ[k] k) : p.comp (r : G →ₐ[k] H₀) =
      E (SemidirectProduct.inl (φ := φ) p) := by
    change p.comp (r : G →ₐ[k] H₀) = E ⟨p, (1, 1)⟩
    exact actualAdjoint_relativeDeckPoint hq ζ hζ j r hr p _ (hE' p 1 1)
  obtain ⟨_, g, π, _, hMark, hg, hβ, hπ, _, _, _, _, hCoOld⟩ :=
    exists_markedProperAdjointLowerProduct pianzolaForKummerAlgebras T A T₀ f hf hρT
      e j.symm j₀ hj₀ aLog hf₀ r φ E hRel ℓ hℓ hℓOne hℓComp bK hbK hq ζ hζ hRoot ρ₀
      (fun x => (hρ x).symm)
  let mLog (a : Multiplicative k) := (Polynomial.aeval a.toAdd).comp aLog
  have hTrans := properQuotient_log_eval₂_injective T A T₀ f hρT φ E j₀ hj₀ mLog ℓ hℓOne
    hℓComp (ramifiedRelativeLog k q S₀) (fun p c a => hLog p (c, a))
  obtain ⟨B, ringB, hopfB, domB, ftB, hUFD, hAll, v, hv, hFinite, hEtale, hFlat⟩ :=
    exists_finiteEtaleFaithfullyFlatFactorialCover_of_killingLie («k» := k) (H := J)
  letI : CommRing B := ringB
  letI : HopfAlgebra k B := hopfB
  letI : IsDomain B := domB
  letI : Algebra.FiniteType k B := ftB
  letI : UniqueFactorizationMonoid B := hUFD
  have hFin : (v : J →ₐ[k] B).toRingHom.Finite := hFinite
  obtain ⟨c, hc, hζc⟩ := exists_kummerLogDeckBranch_generator hq ζ hζ
  let ζu := Units.mk0 ζ (hζ.ne_zero hq.ne')
  have hζu : IsPrimitiveRoot ζu q := IsPrimitiveRoot.coe_units_iff.mp hζ
  have hPeriod := coverGroupActionIterate_inverseDeckPullback_period θ₀ hθOne hθMul hc
  obtain ⟨θB, hθB, _⟩ := exists_cyclicLift_of_factorialFiniteHopfCover v hv hFin hUnits
    (θ₀ c⁻¹) hq hPeriod
  obtain ⟨p, e₀, he₀, ξ, E₁, D₁, hξ, _, _, hp, hpCo, hFix, hE₁, hD₁, hED₁, hCo₁, hFρ⟩ :=
    exists_actualCyclicDifferentialLift pianzolaForKummerAlgebras T₀ uΓ hq e.symm π hπ g hg ζu hζu
      (fun d => algebraMap k J (ζ ^ (e.symm d).val)) (fun _ => rfl) hβ ℓ θ θ₀ hθ hθOne hθMul
      hℓ hℓOne hℓMul (fun a ha => exists_algHom_ne_zero_of_finiteType («k» := k) ha)
      c hc hζc v hFinite hEtale hFlat θB hθB δ hTD
  let S := R ⊗[k] B
  let F : A →ₐ[k] S := (Algebra.TensorProduct.map (kummerAlgHom k e₀) (v : J →ₐ[k] B)).comp p.toAlgHom
  let coverAlgebra : Algebra A S := F.toAlgebra
  letI : Algebra A S := coverAlgebra
  letI : SMul A S := coverAlgebra.toSMul
  letI : IsScalarTower k A S := IsScalarTower.of_algHom F
  letI : IsDomain S := centralKummerProduct_isDomain B
  have hLowerDom : IsDomain A := Function.Injective.isDomain A.val Subtype.val_injective
  letI : IsDomain A := hLowerDom
  letI : Module.Finite A S := (markedCentralProductExtension p v hFinite hEtale hFlat he₀).1
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
  let a₀ := (wideCommonRamificationRealization S₀ q hq).comp (A.val.restrictScalars k)
  have ha₀ : Injective a₀ := (wideCommonRamificationRealization_injective S₀ q hq).comp Subtype.val_injective
  let d₀' := formalAmbientDerivation («k» := k) q hq.ne'
  have haD (x : A) : d₀' (a₀ x) = a₀ (δ x) :=
    (wideCommonRamificationRealization_differential S₀ q hq
      (wideFrobeniusAlgebra_stable (frames n)) (A.val x)).trans (congrArg _ (hδ x).symm)
  have hFInj : Injective F :=
    (tensorAlgMap_injective (B := k) (kummerAlgHom k e₀) (v : J →ₐ[k] B)
      (kummerAlgHom_injective k he₀) hv).comp p.injective
  have hConst₁ := exactCoverConstants_of_integral_of_lowerPoint hFInj δ D₁ hD₁ a₀ ha₀ d₀' haD
    (fun x => (formalAmbientDerivation_constants q hq.ne' x).mp)
  obtain ⟨_, hEtaleA, hBase, hKummer, ⟨upper⟩⟩ :=
    exists_actualUpperTorsor T₀ hq he₀ g p hp v hv hFin hEtale hFlat δ D₁ hδR hTD hConst₁
      (ξ : k) (IsPrimitiveRoot.coe_units_iff.mpr hξ) E₁ hE₁ hED₁ hCo₁ hD₁
  letI : Algebra.Etale A S := hEtaleA
  let a : R →ₐ[k] A := (g.restrictScalars k).comp
    { (KummerExtension.toLaurent k q).symm.toRingHom with commutes' := fun _ => rfl }
  let σ : A →ₐ[k] A ⊗[k] J :=
    affineHopfTransportedCoactionOnGround T₀ (π : J₀ →ₐ[k] J)
  let kummerAlgebra : Algebra R S :=
    Algebra.TensorProduct.leftAlgebra («R» := k) («S» := R) (A := KummerExtension k (q * e₀)) (B := B)
  letI : Algebra R S := kummerAlgebra
  letI : SMul R S := kummerAlgebra.toSMul
  have hβ₀ : A.val (a (LaurentPolynomial.T 1)) = ramifiedRelativeCoordinate k q S₀ :=
    AlgHom.congr_fun hMark β
  have hβ₁ : F (a (LaurentPolynomial.T 1)) =
      ((LaurentPolynomial.T 1 : R) ⊗ₜ[k] (1 : B)) ^ e₀ := by
    change F (g β) = _
    have h := hKummer β
    change F (g β) = WideE.kummer k e₀ (LaurentPolynomial.T 1) ⊗ₜ[k] (1 : B) at h
    rw [h]
    simp only [WideE.kummer_T, Algebra.TensorProduct.tmul_pow, one_pow, LaurentPolynomial.T_pow, mul_one]
  have hUpper (x : A) : productConstantCoaction k R B (F x) =
      Algebra.TensorProduct.map F (v : J →ₐ[k] B) (σ x) := by
    change _ = ((Algebra.TensorProduct.map F (v : J →ₐ[k] B)).comp
      (Algebra.TensorProduct.map (AlgHom.id k A) (π : J₀ →ₐ[k] J))) (T₀.coaction x)
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    exact hFρ x
  obtain ⟨jCandidate, hjCandidate, hjCandidateVal, hjCandidateD, hjCandidateBase⟩ :=
    exists_properLowerCandidateEmbedding W A δ hδ
  obtain ⟨m, hm, t, wB, hSquare, hMarked⟩ :=
    exists_widePVMarkedCoverArithmetic frames stages n hClass hFC hV hCoverage (hInf n)
      (A.val.restrictScalars k) δ
      jCandidate hjCandidate hjCandidateVal hjCandidateD hjCandidateBase Y₀ C₀'
      hY₀ hGen₀ ζu hζ he₀ (ξ : k) (IsPrimitiveRoot.coe_units_iff.mpr hξ) E₁ hE₁ a F
      (fun _ => rfl) (fun x => (hBase x).symm) hβ₀ hβ₁
      hFix D₁ hD₁ hED₁ hCo₁ hTrans p σ hpCo j₀ v hCoOld hUpper upper
  exact ⟨Q, hQ, hDetect, J, ringJ, hopfJ, domJ, ftJ, hUnits, i, hi, hKer, hLiteral,
    B, ringB, hopfB, domB, ftB, hUFD, hAll K, v, hv, hFin, m, hm, t, wB, hSquare, hMarked⟩

end

end EValuesFactorization
