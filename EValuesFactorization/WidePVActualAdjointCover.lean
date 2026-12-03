import EValuesFactorization.WidePVAbsoluteStage
import EValuesFactorization.ChosenProperAdjoint
import EValuesFactorization.DifferentialFrameQuotient
import EValuesFactorization.DerivedAdjointFactorialCover
import EValuesFactorization.FactorialCoverCyclicLift
import EValuesFactorization.MarkedProperAdjointLowerProduct
import EValuesFactorization.ActualCyclicLiftConstruction
import EValuesFactorization.DeckPullbackPeriod
import EValuesFactorization.ExactDifferentialConstantsOfFiniteCover
import EValuesFactorization.ProperLowerGeneratingFrame
import EValuesFactorization.ProperQuotientLog
import EValuesFactorization.WidePVMarkedCoverArithmetic
import EValuesFactorization.WidePVAdjointFactorialLocalization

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
  have hρ₀ := widePVPublicStageCoaction_apply W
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
  have hE' (p : H₀ →ₐ[k] k) (c : Γ) (a : Multiplicative k) :
      E ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp j.symm.toAlgHom :=
    hE p (c, a)
  obtain ⟨Q, hQ, hDetect, J, ringJ, hopfJ, domJ, ftJ, hKilling, hUnits, i, hi, hKer,
    aLog, θ₀, θ, I, hI, f, ℓ, hθ, hθOne, hθMul, hf, hf₀, hℓ, hℓOne, hℓMul, hℓComp⟩ :=
    exists_chosenProperAdjoint e j.symm φ E hE'
  letI : CommRing J := ringJ
  letI : HopfAlgebra k J := hopfJ
  letI : IsDomain J := domJ
  letI : Algebra.FiniteType k J := ftJ
  letI : IsKilling k (hopfInvariantDerivations k J) := hKilling
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  letI : Group (J →ₐ[k] k) := hopfPointGroup
  let J₀ := Γ → J
  have hJ₀ : letI : Algebra k J₀ := I.toBialgebra.toAlgebra; Algebra.FiniteType k J₀ := by
    letI : Algebra k J₀ := Pi.algebra Γ (fun _ => J)
    have hStd : Algebra.FiniteType k J₀ :=
      Algebra.FiniteType.trans (S := J) inferInstance inferInstance
    exact congrArg (fun a : Algebra k J₀ => @Algebra.FiniteType k J₀ _ _ a) hI.symm ▸ hStd
  letI : Algebra k J₀ := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k J₀ := I
  letI : Algebra.FiniteType k J₀ := hJ₀
  let uΓ := @AlgEquiv.ofRingEquiv k J₀ J₀ _ _ _
    I.toBialgebra.toAlgebra (Pi.algebra Γ (fun _ => J)) (RingEquiv.refl _) (fun b =>
      RingHom.congr_fun (congrArg (fun A : Algebra k J₀ => A.algebraMap) hI) b)
  letI : Algebra.Smooth k J := hopfSmooth_of_isReduced
  letI : ConnectedSpace (PrimeSpectrum J) := inferInstance
  let j₀ : J →ₐc[k] H₀ := Q.projection.comp i
  have hj₀ : Injective j₀ := Q.projection_injective.comp hi
  let D₀ := wideCommonRamificationDerivation S₀ q hq (wideFrobeniusAlgebra_stable (frames n))
  let dS := wideStageEulerDerivation S₀ (wideFrobeniusAlgebra_stable (frames n))
  have hdS (x : R) : dS (algebraMap R S₀ x) = algebraMap R S₀ (laurentEulerDerivation x) :=
    wideStageEulerDerivation_algebraMap S₀ (wideFrobeniusAlgebra_stable (frames n)) x
  have hD₀ (x : R) : D₀ (algebraMap R P₀ x) = algebraMap R P₀ (laurentEulerDerivation x) := by
    change ramifiedRelativeStageEulerDerivation k hq dS hdS
      ((algebraMap R S₀ x) ⊗ₜ[R] (1 : Z₀)) =
      (algebraMap R S₀ (laurentEulerDerivation x)) ⊗ₜ[R] (1 : Z₀)
    rw [ramifiedRelativeStageEulerDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero,
      add_zero, hdS]
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing k
  letI : IsDomain P₀ := wideCommonRamification_isDomain S₀ q hq
  have hConst := wideCommonRamification_constants S₀ q hq (wideFrobeniusAlgebra_stable (frames n))
  obtain ⟨d₀, U, Y, C₀, T₀, δ, _, _, hY, hδR, hδ, hρT, hTD, _⟩ :=
    exists_differentialFrameQuotient T f hf laurentEulerDerivation D₀ hD₀ hT hConst
  let A := coverFrameSubalgebra R Y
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
    rw [hr, absoluteDeckRelativeRestriction_comp_point]
    have he : e.symm (1 : Γ) = ⟨0, hq⟩ := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (kummerLogDeckBranches_zero hq ζ hζ).symm
    have h := hE' p 1 1
    rw [he] at h
    exact h.symm
  obtain ⟨_, g, π, _, hMark, hg, hβ, hπ, _, _, _, _, hCoOld⟩ :=
    exists_markedProperAdjointLowerProduct pianzolaForKummerAlgebras T A T₀ f hf hρT
      e j.symm j₀ hj₀ aLog hf₀ r φ E hRel ℓ hℓ hℓOne hℓComp bK hbK hq ζ hζ hRoot ρ₀
      (fun x => (hρ x).symm)
  let mLog (a : Multiplicative k) := (Polynomial.aeval a.toAdd).comp aLog
  have hTrans := properQuotient_log_eval₂_injective T A T₀ f hρT φ E j₀ hj₀ mLog ℓ hℓOne
    hℓComp (ramifiedRelativeLog k q S₀) (fun p c a => hLog p (c, a))
  obtain ⟨B, ringB, hopfB, domB, ftB, hUFD, hAll, v, hv, hFinite, hEtale, hFlat⟩ :=
    exists_finiteEtaleFaithfullyFlatFactorialCover_of_killingLie (k := k) (H := J)
  letI : CommRing B := ringB
  letI : HopfAlgebra k B := hopfB
  letI : IsDomain B := domB
  letI : Algebra.FiniteType k B := ftB
  letI : UniqueFactorizationMonoid B := hUFD
  have hFin : (v : J →ₐ[k] B).toRingHom.Finite := hFinite
  obtain ⟨c, hc, hζc⟩ := exists_kummerLogDeckBranch_generator hq ζ hζ
  let ζu := Units.mk0 ζ (hζ.ne_zero hq.ne')
  have hζu : IsPrimitiveRoot ζu q := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hPeriod := coverGroupActionIterate_inverseDeckPullback_period θ₀ hθOne hθMul hc
  obtain ⟨θB, hθB, _⟩ := exists_cyclicLift_of_factorialFiniteHopfCover v hv hFin hUnits
    (θ₀ c⁻¹) hq hPeriod
  obtain ⟨p, e₀, he₀, ξ, E₁, D₁, hξ, _, _, hp, hpCo, hFix, hE₁, hD₁, hED₁, hCo₁, hFρ⟩ :=
    exists_actualCyclicDifferentialLift pianzolaForKummerAlgebras T₀ uΓ hq e.symm π hπ g hg ζu hζu
      (fun d => algebraMap k J (ζ ^ (e.symm d).val)) (fun _ => rfl) hβ ℓ θ θ₀ hθ hθOne hθMul
      hℓ hℓOne hℓMul (fun a ha => exists_algHom_ne_zero_of_finiteType (k := k) ha)
      c hc hζc v hFinite hEtale hFlat θB hθB δ hTD
  let S := R ⊗[k] B
  let F : A →ₐ[k] S := (Algebra.TensorProduct.map (kummerAlgHom k e₀) (v : J →ₐ[k] B)).comp p.toAlgHom
  letI : Algebra A S := F.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom F
  letI : IsDomain S := centralKummerProduct_isDomain B
  have hLowerDom : IsDomain A := Function.Injective.isDomain A.val Subtype.val_injective
  letI : IsDomain A := hLowerDom
  letI : Module.Finite A S := (markedCentralProductExtension p v hFinite hEtale hFlat he₀).1
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
  let a₀ := (wideCommonRamificationRealization S₀ q hq).comp (A.val.restrictScalars k)
  have ha₀ : Injective a₀ := (wideCommonRamificationRealization_injective S₀ q hq).comp Subtype.val_injective
  let d₀' := formalAmbientDerivation (k := k) q hq.ne'
  have haD (x : A) : d₀' (a₀ x) = a₀ (δ x) :=
    (wideCommonRamificationRealization_differential S₀ q hq
      (wideFrobeniusAlgebra_stable (frames n)) (A.val x)).trans (congrArg _ (hδ x).symm)
  have hFInj : Injective F :=
    (tensorAlgMap_injective (B := k) (kummerAlgHom k e₀) (v : J →ₐ[k] B)
      (kummerAlgHom_injective he₀) hv).comp p.injective
  have hConst₁ := exactCoverConstants_of_integral_of_lowerPoint hFInj δ D₁ hD₁ a₀ ha₀ d₀' haD
    (fun x => (formalAmbientDerivation_constants q hq.ne' x).mp)
  obtain ⟨hFinA, hEtaleA, hBase, hKummer, ⟨upper⟩⟩ :=
    exists_actualUpperTorsor T₀ hq he₀ g p hp v hv hFin hEtale hFlat δ D₁ hδR hTD hConst₁
      (ξ : k) (IsPrimitiveRoot.coe_units_iff.mp hξ) E₁ hE₁ hED₁ hCo₁ hD₁
  let a : R →ₐ[k] A := (g.restrictScalars k).comp
    { (KummerExtension.toLaurent k q).symm.toRingHom with commutes' := fun _ => rfl }
  let σ : A →ₐ[k] A ⊗[k] J :=
    (Algebra.TensorProduct.map (AlgHom.id k A) (π : J₀ →ₐ[k] J)).comp (T₀.coaction.restrictScalars k)
  letI : Algebra R S :=
    ((Algebra.TensorProduct.includeLeft : R →ₐ[k] S).comp (kummerAlgHom k (q * e₀))).toAlgebra
  letI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun x => (hBase x).symm
  have hβ₀ : A.val (a (T 1)) = ramifiedRelativeCoordinate k q S₀ := AlgHom.congr_fun hMark β
  have hβ₁ : F (a (T 1)) = ((T 1 : R) ⊗ₜ[k] (1 : B)) ^ e₀ := by
    rw [show a (T 1) = g β from rfl, hKummer]
    change WideE.kummer k e₀ (T 1) ⊗ₜ[k] (1 : B) = _
    rw [WideE.kummer_T, mul_one, Algebra.TensorProduct.tmul_pow, pow_one, LaurentPolynomial.T_pow, one_mul]
  let w := (widePVActualStageGroupEquiv W).toAlgEquiv.toAlgHom
  have hOld (x : A) : (widePVActualStageTorsor W).coaction (A.val x) =
      Algebra.TensorProduct.map A.val
        ((widePVActualStageGroupEquiv W).symm.toBialgHom.comp j₀ : J →ₐ[k] _) (σ x) := by
    have h := hCoOld x
    rw [hρ₀] at h
    let w' := (widePVActualStageGroupEquiv W).symm.toAlgEquiv.toAlgHom
    apply (tensorAlgMap_injective (AlgHom.id k P₀) w (fun _ _ h => h)
      (widePVActualStageGroupEquiv W).toAlgEquiv.injective)
    change _ = ((Algebra.TensorProduct.map (AlgHom.id k P₀) w).comp
      (Algebra.TensorProduct.map A.val (w'.comp (j₀ : J →ₐ[k] H₀)))) (σ x)
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    have hw : w.comp (w'.comp (j₀ : J →ₐ[k] H₀)) = j₀ :=
      AlgHom.ext fun y => (widePVActualStageGroupEquiv W).toAlgEquiv.apply_symm_apply (j₀ y)
    rwa [hw]
  have hUpper (x : A) : productConstantCoaction k R B (F x) =
      Algebra.TensorProduct.map F (v : J →ₐ[k] B) (σ x) := by
    change _ = ((Algebra.TensorProduct.map F (v : J →ₐ[k] B)).comp
      (Algebra.TensorProduct.map (AlgHom.id k A) (π : J₀ →ₐ[k] J))) (T₀.coaction x)
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    exact hFρ x
  obtain ⟨m, hm, t, wB, hSquare, hMarked⟩ :=
    exists_widePVMarkedCoverArithmetic frames stages n hClass hFC hV hCoverage (hInf n) A δ hδ Y₀ C₀'
      hY₀ hGen₀ ζu hζ he₀ (ξ : k) (IsPrimitiveRoot.coe_units_iff.mp hξ) E₁ hE₁ a F hβ₀ hβ₁
      hFix D₁ hD₁ hED₁ hCo₁ hTrans p σ hpCo j₀ v hOld hUpper upper
  exact ⟨Q, hQ, hDetect, J, ringJ, hopfJ, domJ, ftJ, hUnits, i, hi, hKer,
    B, ringB, hopfB, domB, ftB, hUFD, hAll K, v, hv, hFin, m, hm, t, wB, hSquare, hMarked⟩

end

end EValuesFactorization
