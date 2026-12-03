import EValuesFactorization.ActualUpperTorsor
import EValuesFactorization.ActualProperCoverArithmeticQuotient
import EValuesFactorization.MarkedWidePVFormalCoverPoints
import EValuesFactorization.MarkedFormalKummerBase
import EValuesFactorization.NormalizedMarkedCoverOrigin
import EValuesFactorization.ProperLowerCandidateEmbedding
import EValuesFactorization.ProperLowerFourierDeck
import EValuesFactorization.ProperLowerRefinementRealization
import EValuesFactorization.ProperQuotientCommonBaseDiagram
import EValuesFactorization.ProperQuotientLogExpansion
import EValuesFactorization.RefinedAdjoinedCoverPoint

/-! Realize the actual marked proper-cover square in a later numerical
stage using the selected origin and infinity points. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped LaurentSeries Matrix TensorProduct Polynomial WideE BigOperators

local notation "k" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k
local notation "Qi" => RamifiedLogBase k
local notation "Q" => LaurentLogBase k
local notation "P" => RamifiedRelativeStage k
local notation "L" => LaurentSeries k
local notation "V" => RatFunc L
local notation "O" => L[X]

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
attribute [local instance 3000] actualPVCandidateRing actualPVCandidateAlgebra actualPVCandidateGround
  actualPVCandidateGroundTower actualPVConstantsRing actualPVConstantsAlgebra

local instance markedCoverGroundClosed : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed

variable {ds : ℕ → ℕ} (frames : ∀ i, BroadArithmeticFrame (Fin (ds i)))
  (stages : ∀ i, RamifiedFundamental (frames i) 0) (n : ℕ)
  {J H : Type} [CommRing J] [HopfAlgebra k J] [Algebra.FiniteType k J]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

local notation "W" => stages n
local notation "q" => W.degree
local notation "S₀" => wideFrobeniusAlgebra (frames n)
local notation "P₀" => P q S₀
local notation "D₀" => wideCommonRamificationDerivation S₀ q
  (Nat.pos_of_ne_zero W.positive) (wideFrobeniusAlgebra_stable (frames n))
local notation "H₀" => pvConstantAlgebra (ramifiedLogEulerDerivation k q) D₀
  (widePVActualStageDerivation_algebraMap W)
local notation "S" => R ⊗[k] H
local notation "β" => ((T 1 : R) ⊗ₜ[k] (1 : H))
local notation "ρ" => productConstantCoaction k R H

local instance markedCoverOldGroup : HopfAlgebra k (widePVGroup W) := widePVGroupHopf W
local instance markedCoverNativeGroup : HopfAlgebra k H₀ := widePVActualStageHopf W

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxRecDepth 4096 in
/-- The literal differential cover of the proper lower quotient is
realized in a later marked arithmetic stage of the same tower. -/
theorem exists_widePVMarkedCoverArithmetic
    {C : Subalgebra R WidePunctured} (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (hFC : ∀ a, wideFrobeniusAlgebra (frames a) ≤ C)
    (hV : Monotone fun a => wideFrobeniusAlgebra (frames a))
    (hCoverage : ∀ u : C, (∃ a, (u : WidePunctured) ∈ wideFrobeniusAlgebra (frames a)))
    (hInf : HasArithmeticInfinityFrame (frames n).system)
    (A : Subalgebra R P₀) (δ : Derivation k A A)
    (hδ : ∀ a, A.val (δ a) = D₀ (A.val a))
    {d₀ : ℕ} (Y₀ : (Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) A)ˣ)
    (C₀ : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) R)
    (hY₀ : matrixDerivative δ Y₀.val = C₀.map (algebraMap R A) * Y₀.val)
    (hGen₀ : Algebra.adjoin R (Set.range fun ij : Fin (d₀ + 1) × Fin (d₀ + 1) =>
      Y₀.val ij.1 ij.2) = ⊤)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    {e : ℕ} (he : 0 < e) (ξ : k) (hξ : IsPrimitiveRoot ξ (q * e))
    (E : S ≃ₐ[k] S) (hE : E β = (LaurentPolynomial.C ξ * T 1) ⊗ₜ[k] (1 : H))
    (a : R →ₐ[k] A) (F : A →ₐ[k] S)
    (hβ₀ : A.val (a (T 1)) = ramifiedRelativeCoordinate k q S₀)
    (hβ₁ : F (a (T 1)) = β ^ e)
    (hFix : ∀ x, (E ^ q) (F x) = F x)
    (D : Derivation k S S) (hD : ∀ x, D (F x) = F (δ x))
    (hED : ∀ x, D (E x) = E (D x))
    (hρ : ∀ x, tensorDerivation D (ρ x) = ρ (D x))
    (hTrans : Injective (Polynomial.eval₂RingHom A.val.toRingHom (ramifiedRelativeLog k q S₀)))
    (p : A ≃ₐ[k] R ⊗[k] J) (σ : A →ₐ[k] A ⊗[k] J)
    (hp : ∀ x, productConstantCoaction k R J (p x) =
      Algebra.TensorProduct.map p.toAlgHom (AlgHom.id k J) (σ x))
    (j₀ : J →ₐc[k] widePVGroup W) (j₁ : J →ₐc[k] H)
    (h₀ : ∀ x, (widePVActualStageTorsor W).coaction (A.val x) =
      Algebra.TensorProduct.map A.val
        ((widePVActualStageGroupEquiv W).symm.toBialgHom.comp j₀ : J →ₐ[k] H₀) (σ x))
    (h₁ : ∀ x, ρ (F x) = Algebra.TensorProduct.map F (j₁ : J →ₐ[k] H) (σ x)) :
    letI : Algebra R S :=
      ((Algebra.TensorProduct.includeLeft : R →ₐ[k] S).comp (kummerAlgHom k (q * e))).toAlgebra
    letI : Algebra A S := F.toAlgebra
    letI : IsScalarTower k A S := IsScalarTower.of_algHom F
    ∀ [IsScalarTower R A S] [Module.Finite A S] [Algebra.Etale A S],
    ActualUpperTorsorData D ρ →
    ∃ (m : ℕ) (hm : n ≤ m),
      letI : HopfAlgebra k (widePVGroup (stages m)) := widePVGroupHopf (stages m)
      ∃ (t : widePVGroup W →ₐc[k] widePVGroup (stages m))
        (v : H →ₐc[k] widePVGroup (stages m)),
        v.comp j₁ = t.comp j₀ ∧ IsWidePVNumericalTransition W (stages m) (hV hm) t := by
  intro hTower hFinite hEtale upper
  letI : Algebra R S :=
    ((Algebra.TensorProduct.includeLeft : R →ₐ[k] S).comp (kummerAlgHom k (q * e))).toAlgebra
  letI : Algebra A S := F.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom F
  letI : IsScalarTower R A S := hTower
  letI : Module.Finite A S := hFinite
  letI : Algebra.Etale A S := hEtale
  classical
  let hq := Nat.pos_of_ne_zero W.positive
  letI : IsDomain S := centralKummerProduct_isDomain H
  letI : Nontrivial upper.kernel := (Bialgebra.counitAlgHom k upper.kernel).toRingHom.domain_nontrivial
  let r := Module.finrank k upper.kernel
  have hr : 0 < r := Module.finrank_pos
  let l := e * r
  have hl : 0 < l := Nat.mul_pos he hr
  have hN := Nat.mul_pos hq hl
  letI : NeZero (q * l) := ⟨hN.ne'⟩
  letI : NeZero ((q * l : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ξ₀, hξ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (q * l)
  let ζ₀ := Units.mk0 ξ₀ (hξ₀.ne_zero hN.ne')
  obtain ⟨j, hj, hjVal, hjD, hjBase⟩ := exists_properLowerCandidateEmbedding W A δ hδ
  let t₀ : A := algebraMap R A (T (-1))
  obtain ⟨qi, ν, hqi, wt, D', b, s, si, hwt, hb, hbD, hD', hsMatch, hsD, hsInj, hsiD,
    hsBase, hsiBase⟩ :=
    exists_markedWidePVFormalCoverPoints W upper.torsor upper.abelian δ t₀ j hj hjD (hjBase _) hjBase
      hInf (m := l) hl (dvd_mul_left r e)
  obtain ⟨D'', hD'', hUnique⟩ := existsUnique_derivationOverConstants_of_formallyEtale (S := S) δ
  have hDD' : D' = D := (hUnique D' hD').trans (hUnique D hD).symm
  subst D'
  let p₀ := wideCommonRamificationRealization S₀ q hq
  have hb₀ (x : A) : stage38_logAmbient (b x) = p₀ (A.val x) := by
    rw [hb x, hjVal x]
    exact wideRamifiedStageEquiv_coe W (A.val x)
  have hRoot₀ : p₀ (A.val (a (T 1))) = formalBaseEmbedding (Polynomial.C (T 1)) := by
    rw [hβ₀, ramifiedRelativeCoordinate, wideCommonRamificationRealization_right, Polynomial.map_C]
    rfl
  have hRootPow : stage38_logAmbient (s β) ^ e =
      formalBaseEmbedding (Polynomial.C (T ((e * r : ℕ) : ℤ)))) := by
    have hMatch := (selectedCoverOrigin_to_ambient hq hl δ D b s hbD hsD hsMatch).2.2
    rw [← map_pow, ← map_pow, ← hβ₁, hMatch, hb₀, hRoot₀]
    exact formalKummerLog_refinement_on_coordinate k hq hl
  obtain ⟨s', hs'Inj, hs'Mark, hs'Eq, hs'D⟩ := exists_normalizedMarkedCoverOrigin F s hsInj
    hq he ξ hξ E hE hFix hRootPow D (formalLaurentLogDerivation (q * l)) hsD hED
  have hs' (x : A) : s' (algebraMap A S x) = stage38_logRamification l hl.ne' (b x) :=
    (AlgHom.congr_fun hs'Eq x).trans (hsMatch x)
  have hs'Base (x : R) : s' (algebraMap R S x) =
      Polynomial.C (TateDisk.formalLaurentExpand k (q * l) hN (laurentPolynomialToSeries x)) := by
    have h := AlgHom.congr_fun hs'Eq (algebraMap R A x)
    change s' (algebraMap A S (algebraMap R A x)) = s (algebraMap A S (algebraMap R A x)) at h
    rw [← IsScalarTower.algebraMap_apply R A S] at h
    exact h.trans (hsBase x)
  let b₀ := stage38_logAmbient.comp b
  let b₁ := stage38_logAmbient.comp s'
  obtain ⟨hb₀D, hb₁D, hMatch⟩ := selectedCoverOrigin_to_ambient hq hl δ D b s' hbD hs'D hs'
  have hLog₀ : p₀ (ramifiedRelativeLog k q S₀) = (RatFunc.X : V) := by
    rw [ramifiedRelativeLog, wideCommonRamificationRealization_right, Polynomial.map_X]
    exact formalBaseEmbedding_X
  have hb₁Trans : Injective (Polynomial.eval₂RingHom b₁.toRingHom (RatFunc.X : V)) := by
    let g := TateDisk.formalRatFuncExpand k l hl
    have hCoeff : b₁.toRingHom.comp (algebraMap A S) = g.comp (p₀.toRingHom.comp A.val.toRingHom) :=
      RingHom.ext fun x => (hMatch x).trans (congrArg g (hb₀ x))
    have hG : Injective (g.comp p₀.toRingHom) :=
      g.injective.comp (wideCommonRamificationRealization_injective S₀ q hq)
    have hx := polynomial_eval₂_injective_of_embedding_and_finite_coefficients
      A.val.toRingHom _ hTrans (g.comp p₀.toRingHom) hG b₁.toRingHom hCoeff
    rwa [RingHom.comp_apply, hLog₀, TateDisk.formalRatFuncExpand_X l hl] at hx
  obtain ⟨X, Drel, aRel, pRel, hpRel, hUpper, hRelBase, hRelD, hRelCo, hRelIncl⟩ :=
    exists_refinedAdjoinedCoverPoint hN hr D b₁
      (stage38_logAmbient_injective.comp hs'Inj) hb₁D hρ hs'Mark hb₁Trans
  let i := (ramifiedRelativeStageRefinement k (dvd_mul_right q l) (AlgHom.id R S₀)).restrictScalars k
  let a₀ := i.comp (A.val.restrictScalars k)
  let a₁ := aRel.comp F
  let v₀ := wideCommonRamificationRealization S₀ (q * l) hN
  have hA (x : A) : v₀ (a₀ x) = pRel (a₁ x) := by
    change v₀ (ramifiedRelativeStageRefinement k (dvd_mul_right q l) (AlgHom.id R S₀) (A.val x)) =
      (pRel.comp aRel) (F x)
    rw [hUpper, wideCommonRamificationRealization_refinement S₀ hq hl]
    exact (congrArg _ (hb₀ x).symm).trans (hMatch x).symm
  have hQ (x : Q) : v₀ (algebraMap Q (P (q * l) S₀) x) = pRel (algebraMap Q _ x) := by
    rw [hRelBase]
    change v₀ ((1 : S₀) ⊗ₜ[R] (x : Qi (q * l))) = formalBaseEmbedding x
    rw [wideCommonRamificationRealization_right]
    exact congrArg formalBaseEmbedding (Polynomial.map_id x)
  let λ₀ := (widePVActualStageGroupEquiv W).symm.toBialgHom.comp j₀
  let ρ₀ := ramifiedRelativeNativeCoaction (dvd_mul_right q l) (widePVActualStageTorsor W)
  have h₀' (x : A) : ρ₀ (a₀ x) = Algebra.TensorProduct.map a₀ (λ₀ : J →ₐ[k] H₀) (σ x) := by
    change ρ₀ (i (A.val x)) = _
    rw [ramifiedRelativeNativeCoaction_native, h₀ x]
    change ((Algebra.TensorProduct.map i (AlgHom.id k H₀)).comp
      (Algebra.TensorProduct.map A.val (λ₀ : J →ₐ[k] H₀))) (σ x) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have h₁' (x : A) : X.coaction (a₁ x) = Algebra.TensorProduct.map a₁ (j₁ : J →ₐ[k] H) (σ x) := by
    change X.coaction (aRel (F x)) = _
    rw [hRelIncl, h₁]
    change ((Algebra.TensorProduct.map aRel (AlgHom.id k H)).comp
      (Algebra.TensorProduct.map F (j₁ : J →ₐ[k] H))) (σ x) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  obtain ⟨Z, i₀, i₁, hi₀, hi₁, hLower⟩ :=
    exists_properQuotient_commonBaseDiagram_of_product p σ hp a₀ a₁ ρ₀ X.coaction
      (λ₀ : J →ₐ[k] H₀) (j₁ : J →ₐ[k] H) h₀' h₁' v₀ pRel hQ hA
  obtain ⟨lower, V₀, hDegree, _, hNorm₀, hTaylor₀⟩ :=
    exists_properLowerFourierDeck W δ j hjD hjBase hInf ζ hζ b hbD hb Y₀ C₀ hY₀
  let A₁ := (((T (-1) : R) • upper.system)ᵀ)
  let YOrigin := Units.map s'.toRingHom.mapMatrix.toMonoidHom upper.frame
  let YInf := Units.map si.toRingHom.mapMatrix.toMonoidHom upper.frame
  have hEq := evaluatedCoverFrame_equations D upper.frame upper.system upper.equation hN hqi
    wt s' si hs'D hsiD hs'Base hsiBase
  letI : NeZero qi := ⟨hqi.ne'⟩
  letI : NeZero (qi : k) := ⟨Nat.cast_ne_zero.mpr hqi.ne'⟩
  obtain ⟨ξi, hξi⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k qi
  let ζi := Units.mk0 ξi (hξi.ne_zero hqi.ne')
  have hOrd (v : upper.index) : upper.orders v ∣ l := by
    have h : upper.orders v ∣ r := by
      change upper.orders v ∣ Module.finrank k upper.kernel
      rw [← upper.orders_product]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    exact h.trans (dvd_mul_left r e)
  have hTaylor (u v) : ∃ f : C, wideLaurentTaylor f.val = lower.prefactor.val u v := by
    obtain ⟨f, hf⟩ := hTaylor₀ u v
    exact ⟨⟨f.val, hFC n f.property⟩, hf⟩
  have hBase (x : R) : b₀ (algebraMap R A x) =
      formalBaseEmbedding (stage17_laurentBasePullback k q x) := by
    change stage38_logAmbient (b (algebraMap R A x)) = _
    rw [hb, hjBase]
    rfl
  have hY := coverFrame_map_stage_of_coaction aRel ρ (X.coaction.restrictScalars k)
    hRelIncl upper.frame.val upper.connectedMatrix.val upper.connectedEquivariance
  have hCompare := exists_actualCoverGroupQuotient_over_properLower_of_tameFormalCoverPoints
    (Base := R) (R := A) (S := S) (H := upper.kernel) (ι := upper.index) (α := Fin ν)
    lower hDegree hq upper.torsor upper.orders upper.splitIn upper.splitOut upper.split upper.splitTensor
    hl hOrd δ D hD upper.differential b₀ b₁ hb₀D hb₁D hMatch
    (stage17_laurentBasePullback k q) hBase Y₀.val hGen₀ 1 V₀
    (by simpa only [Units.val_one, Matrix.map_one, one_mul] using hNorm₀)
    upper.kernelMatrix upper.frame upper.kernelEquivariance hqi ζ₀ ζi hξ₀ hξi wt hwt A₁ YOrigin YInf
    rfl hEq.1 hEq.2 frames stages n hFC hV hCoverage hClass hTaylor (dvd_mul_right q l)
    X Drel hRelCo aRel pRel hpRel hUpper hRelD Z i₀ i₁ (fun x => (hLower x).symm)
    upper.connectedMatrix upper.connectedGeneration hY j₀ j₁ hi₀ hi₁
  obtain ⟨m, hm, t, v, _, _, hSquare, hMarked⟩ := hCompare
  exact ⟨m, hm, t, v, hSquare, hMarked⟩

end

end EValuesFactorization
