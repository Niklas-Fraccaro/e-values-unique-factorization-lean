import EValuesFactorization.ActualUpperTorsor
import EValuesFactorization.ActualProperCoverArithmeticQuotient
import EValuesFactorization.MarkedWidePVFormalCoverPoints
import EValuesFactorization.MarkedFormalKummerBase
import EValuesFactorization.NormalizedMarkedCoverOrigin
import EValuesFactorization.ProperLowerFourierDeck
import EValuesFactorization.ProperLowerRefinementRealization
import EValuesFactorization.ProperQuotientCommonBaseDiagram
import EValuesFactorization.ProperQuotientLogExpansion
import EValuesFactorization.RefinedAdjoinedCoverPoint
import EValuesFactorization.TorsorGroupTransport
import EValuesFactorization.WidePVAbsoluteStage

/-! Realize the actual marked proper-cover square in a later numerical
stage using the selected origin and infinity points. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped LaurentSeries Matrix TensorProduct Polynomial WideE BigOperators

local notation "k" => WideE.AlgebraicComplex
local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R" => LaurentPolynomial k
local notation "Qi" => RamifiedLogBase k
local notation "Q" => LaurentLogBase k
local notation "P" => RamifiedRelativeStage k
local notation "L" => LaurentSeries k
local notation "V" => RatFunc L

private def coverPrimitiveRoot {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (hn : 0 < n) : {ζ : Kˣ // IsPrimitiveRoot (ζ : K) n} := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have h := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  let a := Classical.choose h
  have ha := Classical.choose_spec h
  exact ⟨Units.mk0 a (ha.ne_zero hn.ne'), ha⟩

private theorem tensor_eq_of_right_relabeling {K A B J G H : Type} [Field K]
    [CommRing A] [CommRing B] [CommRing J] [CommRing G] [CommRing H]
    [Algebra K A] [Algebra K B] [Algebra K J] [Algebra K G] [Algebra K H]
    (f : A →ₐ[K] B) (e : G ≃ₐ[K] H) (j : J →ₐ[K] H) {x : B ⊗[K] G} {y : A ⊗[K] J}
    (h : Algebra.TensorProduct.map (AlgHom.id K B) e.toAlgHom x = Algebra.TensorProduct.map f j y) :
    x = Algebra.TensorProduct.map f (e.symm.toAlgHom.comp j) y := by
  apply (tensorAlgMap_injective (AlgHom.id K B) e.toAlgHom (fun _ _ hx => hx) e.injective)
  change Algebra.TensorProduct.map (AlgHom.id K B) e.toAlgHom x =
    ((Algebra.TensorProduct.map (AlgHom.id K B) e.toAlgHom).comp
      (Algebra.TensorProduct.map f (e.symm.toAlgHom.comp j))) y
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have he : e.toAlgHom.comp (e.symm.toAlgHom.comp j) = j :=
    AlgHom.ext fun z => e.apply_symm_apply (j z)
  rw [he]
  exact h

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

private def markedCoverPrimitiveRoot {n : ℕ} (hn : 0 < n) :
    {ζ : kˣ // IsPrimitiveRoot (ζ : k) n} :=
  @coverPrimitiveRoot k inferInstance inferInstance markedCoverGroundClosed n hn

private theorem markedCover_baseRealization (T : Subalgebra R WidePunctured) {q : ℕ}
    (hq : 0 < q) (x : Qi q) :
    wideCommonRamificationRealization T q hq (algebraMap (Qi q) (P q T) x) =
      formalBaseEmbedding (x : Q) := by
  change wideCommonRamificationRealization T q hq ((1 : T) ⊗ₜ[R] x) = _
  rw [wideCommonRamificationRealization_right]
  change formalBaseEmbedding ((x : Q).map (RingHom.id R)) = formalBaseEmbedding (x : Q)
  rw [Polynomial.map_id]

variable {ds : ℕ → ℕ} (frames : ∀ i, BroadArithmeticFrame (Fin (ds i)))
  (stages : ∀ i, RamifiedFundamental (frames i) 0) (n : ℕ)
  {J H : Type} [CommRing J] [HopfAlgebra k J] [Algebra.FiniteType k J]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

local notation "W" => stages n
local notation "q₀" => RamifiedFundamental.degree W
local notation "S₀" => wideFrobeniusAlgebra (frames n)
local notation "P₀" => P q₀ S₀
local notation "D₀" => wideCommonRamificationDerivation S₀ q₀
  (Nat.pos_of_ne_zero (RamifiedFundamental.positive W)) (wideFrobeniusAlgebra_stable (frames n))
local notation "H₀" => pvConstantAlgebra (ramifiedLogEulerDerivation k q₀) D₀
  (widePVActualStageDerivation_algebraMap W)
local notation "S" => R ⊗[k] H
local notation "β" => ((T 1 : R) ⊗ₜ[k] (1 : H))
local notation "ρ" => productConstantCoaction k R H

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
    {A : Type} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    (incl : A →ₐ[k] P₀) (δ : Derivation k A A)
    (j : A →ₐ[k] (W).candidate) (hj : Injective j)
    (hjVal : ∀ x, j x = widePVActualStageEquiv W (incl x))
    (hjD : ∀ x, widePVCandidateDerivation W (j x) = j (δ x))
    (hjBase : ∀ x : R, j (algebraMap R A x) =
      algebraMap Q (W).candidate (stage17_laurentBasePullback k q₀ x))
    {d₀ : ℕ} (Y₀ : (Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) A)ˣ)
    (C₀ : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) R)
    (hY₀ : matrixDerivative δ Y₀.val = C₀.map (algebraMap R A) * Y₀.val)
    (hGen₀ : Algebra.adjoin R (Set.range fun ij : Fin (d₀ + 1) × Fin (d₀ + 1) =>
      Y₀.val ij.1 ij.2) = ⊤)
    (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q₀)
    {e : ℕ} (he : 0 < e) (ξ : k) (hξ : IsPrimitiveRoot ξ (q₀ * e))
    (E : S ≃ₐ[k] S) (hE : E β = (LaurentPolynomial.C ξ * T 1) ⊗ₜ[k] (1 : H))
    (a : R →ₐ[k] A) (F : A →ₐ[k] S)
    [Algebra R S] [Algebra A S] [IsScalarTower k A S]
    [Module.Finite A S] [Algebra.Etale A S]
    (hFA : ∀ x : A, algebraMap A S x = F x)
    (hBaseS : ∀ x : R, algebraMap R S x = algebraMap A S (algebraMap R A x))
    (hβ₀ : incl (a (T 1)) = ramifiedRelativeCoordinate k q₀ S₀)
    (hβ₁ : F (a (T 1)) = β ^ e)
    (hFix : ∀ x, (E ^ q₀) (F x) = F x)
    (D : Derivation k S S) (hD : ∀ x, D (F x) = F (δ x))
    (hED : ∀ x, D (E x) = E (D x))
    (hρ : ∀ x, tensorDerivation D (ρ x) = ρ (D x))
    (hTrans : Injective (Polynomial.eval₂RingHom incl.toRingHom (ramifiedRelativeLog k q₀ S₀)))
    (p : A ≃ₐ[k] R ⊗[k] J) (σ : A →ₐ[k] A ⊗[k] J)
    (hp : ∀ x, productConstantCoaction k R J (p x) =
      Algebra.TensorProduct.map p.toAlgHom (AlgHom.id k J) (σ x)) :
    letI : HopfAlgebra k (widePVGroup W) := widePVGroupHopf W
    ∀ (j₀ : J →ₐc[k] widePVGroup W) (j₁ : J →ₐc[k] H),
      (∀ x : A, widePVPublicStageCoaction W (incl x) =
        Algebra.TensorProduct.map incl (j₀ : J →ₐ[k] widePVGroup W) (σ x)) →
      (∀ x, ρ (F x) = Algebra.TensorProduct.map F (j₁ : J →ₐ[k] H) (σ x)) →
      ActualUpperTorsorData (A := A) D ρ →
      ∃ (m : ℕ) (hm : n ≤ m),
        letI : HopfAlgebra k (widePVGroup (stages m)) := widePVGroupHopf (stages m)
        ∃ (t : widePVGroup W →ₐc[k] widePVGroup (stages m))
          (v : H →ₐc[k] widePVGroup (stages m)),
          v.comp j₁ = t.comp j₀ ∧ IsWidePVNumericalTransition W (stages m) (hV hm) t := by
  letI : HopfAlgebra k (widePVGroup W) := widePVGroupHopf W
  intro j₀ j₁ h₀ h₁ upper
  classical
  let absoluteLaurentAlgebra := inferInstanceAs (Algebra R S)
  letI : SMul A S := (inferInstanceAs (Algebra A S)).toSMul
  letI : SMul R S := absoluteLaurentAlgebra.toSMul
  have absoluteTower : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq hBaseS
  letI : IsScalarTower R A S := absoluteTower
  have hDAlgebra (x : A) : D (algebraMap A S x) = algebraMap A S (δ x) :=
    (congrArg D (hFA x)).trans ((hD x).trans (hFA (δ x)).symm)
  let hq := Nat.pos_of_ne_zero (W).positive
  letI : IsDomain S := centralKummerProduct_isDomain H
  letI : Nontrivial upper.kernel := (Bialgebra.counitAlgHom k upper.kernel).toRingHom.domain_nontrivial
  have hFiniteDegree : ∃ r : ℕ, Module.finrank k upper.kernel = r ∧ 0 < r :=
    ⟨Module.finrank k upper.kernel, rfl, Module.finrank_pos⟩
  obtain ⟨r, hRank, hr⟩ := hFiniteDegree
  let l := e * r
  have hl : 0 < l := Nat.mul_pos he hr
  have hN := Nat.mul_pos hq hl
  have hKernelDvd : Module.finrank k upper.kernel ∣ l :=
    (congrArg (fun degree : ℕ => degree ∣ l) hRank).mpr (dvd_mul_left r e)
  -- The formal-point lemmas present the coefficient field as its underlying subfield.
  letI : Algebra κ A := inferInstanceAs (Algebra k A)
  letI : Algebra κ S := inferInstanceAs (Algebra k S)
  letI : Algebra (LaurentPolynomial κ) A := inferInstanceAs (Algebra R A)
  letI : Algebra (LaurentPolynomial κ) S := inferInstanceAs (Algebra R S)
  letI : SMul κ A := (inferInstanceAs (Algebra κ A)).toSMul
  letI : SMul κ S := (inferInstanceAs (Algebra κ S)).toSMul
  letI : SMul (LaurentPolynomial κ) A := (inferInstanceAs (Algebra (LaurentPolynomial κ) A)).toSMul
  letI : SMul (LaurentPolynomial κ) S := (inferInstanceAs (Algebra (LaurentPolynomial κ) S)).toSMul
  letI : IsScalarTower κ A S := IsScalarTower.of_algebraMap_eq fun c =>
    ((hFA (algebraMap k A c)).trans (F.commutes c)).symm
  letI : IsScalarTower (LaurentPolynomial κ) A S := IsScalarTower.of_algebraMap_eq hBaseS
  letI : HopfAlgebra κ upper.kernel := inferInstanceAs (HopfAlgebra k upper.kernel)
  letI : Module.Finite κ upper.kernel := inferInstanceAs (Module.Finite k upper.kernel)
  let t₀ : A := algebraMap R A (T (-1))
  have hFormal :=
    exists_markedWidePVFormalCoverPoints W (H := upper.kernel) («R» := A) («S» := S)
      upper.torsor upper.abelian δ t₀ j hj hjD (hjBase _) hjBase hInf (m := l) hl hKernelDvd
  obtain ⟨qi, ν, hqi, wt, D', b, s, si, hwt, hb, hbD, hD', hsMatch, hsD, hsInj, hsiD,
    hsBase, hsiBase⟩ := hFormal
  have hbValue (x : A) : stage38_logAmbient (b x) = (j x).val := hb x
  have hLowerFrame :=
    @exists_properLowerFourierDeck (ds n) (frames n) 0 W A
      (inferInstance : CommRing A) (inferInstance : Algebra k A) (inferInstance : Algebra R A)
      δ j hjD hjBase hInf ζ hζ b hbD hbValue d₀ Y₀ C₀ hY₀
  obtain ⟨lower, V₀, hDegree, _, hNorm₀, hTaylor₀⟩ := hLowerFrame
  have hDD' : D' = D := ExistsUnique.unique
    (existsUnique_derivationOverConstants_of_formallyEtale («S» := S) δ) hD' hDAlgebra
  rw [hDD'] at hsD hsiD
  let p₀ := wideCommonRamificationRealization S₀ q₀ hq
  have hb₀ (x : A) : stage38_logAmbient (b x) = p₀ (incl x) := by
    have hEval : (widePVActualStageEquiv W (incl x)).val = p₀ (incl x) :=
      wideRamifiedStageEquiv_coe W (incl x)
    exact (hbValue x).trans ((congrArg (fun y : (W).candidate => y.val) (hjVal x)).trans hEval)
  have hRoot₀ : p₀ (incl (a (T 1))) = formalBaseEmbedding (Polynomial.C (T 1)) := by
    rw [hβ₀, ramifiedRelativeCoordinate, wideCommonRamificationRealization_right, Polynomial.map_C]
    rfl
  have hRootPow : stage38_logAmbient (s β) ^ e =
      formalBaseEmbedding (Polynomial.C (T (l : ℤ))) := by
    let w : S →ₐ[k] V := stage38_logAmbient.comp s
    let u : A := a (T 1)
    let g := TateDisk.formalRatFuncExpand k l hl
    have hMatch := (selectedCoverOrigin_to_ambient hq hl δ D b s hbD hsD hsMatch).2.2
    change w β ^ e = _
    calc
      _ = w (β ^ e) := (map_pow w β e).symm
      _ = w (F u) := congrArg w hβ₁.symm
      _ = g (stage38_logAmbient (b u)) := (congrArg w (hFA u).symm).trans (hMatch u)
      _ = g (formalBaseEmbedding (Polynomial.C (T 1))) :=
        congrArg g ((hb₀ u).trans hRoot₀)
      _ = _ := formalKummerLog_refinement_on_coordinate k hq hl
  have hNormalized :=
    exists_normalizedMarkedCoverOrigin («k» := k) (A := A) (H := H) (q := q₀) (e := e) (r := r)
      F s hsInj hq he ξ hξ E hE hFix hRootPow D (formalLaurentLogDerivation (q₀ * l)) hsD hED
  obtain ⟨s', hs'Inj, hs'Mark, hs'Eq, hs'D⟩ := hNormalized
  have hSame (x : A) : s' (algebraMap A S x) = s (algebraMap A S x) :=
    (congrArg s' (hFA x)).trans ((AlgHom.congr_fun hs'Eq x).trans (congrArg s (hFA x).symm))
  have hs' (x : A) : s' (algebraMap A S x) = stage38_logRamification l hl.ne' (b x) :=
    (hSame x).trans (hsMatch x)
  have hs'Base (x : R) : s' (algebraMap R S x) =
      Polynomial.C (TateDisk.formalLaurentExpand k (q₀ * l) hN (laurentPolynomialToSeries x)) :=
    (congrArg s' (hBaseS x)).trans ((hSame (algebraMap R A x)).trans
      ((congrArg s (hBaseS x).symm).trans (hsBase x)))
  let b₀ := stage38_logAmbient.comp b
  let b₁ := stage38_logAmbient.comp s'
  have hAmbient := selectedCoverOrigin_to_ambient (Rold := A) («S» := S) (q := q₀) (m := l)
    hq hl δ D b s' hbD hs'D hs'
  have hb₀D := hAmbient.1
  have hb₁D := hAmbient.2.1
  have hMatch := hAmbient.2.2
  have hLog₀ : p₀ (ramifiedRelativeLog k q₀ S₀) = (RatFunc.X : V) := by
    rw [ramifiedRelativeLog, wideCommonRamificationRealization_right, Polynomial.map_X]
    exact formalBaseEmbedding_X
  have hb₁Trans : Injective (Polynomial.eval₂RingHom b₁.toRingHom (RatFunc.X : V)) := by
    let g := TateDisk.formalRatFuncExpand k l hl
    have hCoeff : b₁.toRingHom.comp (algebraMap A S) = g.comp (p₀.toRingHom.comp incl.toRingHom) :=
      RingHom.ext fun x => (hMatch x).trans (congrArg g (hb₀ x))
    have hG : Injective (g.comp p₀.toRingHom) :=
      g.injective.comp (wideCommonRamificationRealization_injective S₀ q₀ hq)
    have hLogImage : (g.comp p₀.toRingHom) (ramifiedRelativeLog k q₀ S₀) = (RatFunc.X : V) :=
      (congrArg g hLog₀).trans (TateDisk.formalRatFuncExpand_X l hl)
    have hx := polynomial_eval₂_injective_of_embedding_and_finite_coefficients
      incl.toRingHom _ hTrans (g.comp p₀.toRingHom) hG b₁.toRingHom hCoeff
    exact (congrArg (fun z : V => Injective (Polynomial.eval₂RingHom b₁.toRingHom z)) hLogImage).mp hx
  have hRelativePoint :=
    exists_refinedAdjoinedCoverPoint («k» := k) (H := H) (N := q₀ * l) (r := r) hN hr D b₁
      (stage38_logAmbient_injective.comp hs'Inj) hb₁D hρ hs'Mark hb₁Trans
  obtain ⟨X, Drel, aRel, pRel, hpRel, hUpper, hRelBase, hRelD, hRelCo, hRelIncl⟩ := hRelativePoint
  let i := (ramifiedRelativeStageRefinement k (dvd_mul_right q₀ l) (AlgHom.id R S₀)).restrictScalars k
  let a₀ := i.comp incl
  let a₁ := aRel.comp F
  let v₀ := wideCommonRamificationRealization S₀ (q₀ * l) hN
  have hA (x : A) : v₀ (a₀ x) = pRel (a₁ x) := by
    let g := TateDisk.formalRatFuncExpand k l hl
    change v₀ (a₀ x) = pRel (aRel (F x))
    have hUpperEval : pRel (aRel (F x)) = b₁ (F x) := AlgHom.congr_fun hUpper (F x)
    calc
      _ = g (p₀ (incl x)) := wideCommonRamificationRealization_refinement S₀ hq hl (incl x)
      _ = g (b₀ x) := congrArg g (hb₀ x).symm
      _ = b₁ (algebraMap A S x) := (hMatch x).symm
      _ = b₁ (F x) := congrArg b₁ (hFA x)
      _ = _ := hUpperEval.symm
  -- The relative tensor uses the ordinary Laurent action on its second factor.
  let relativeLaurentAlgebra : Algebra R S := Algebra.TensorProduct.leftAlgebra
  let P₁ : Type := by
    letI : Algebra R S := relativeLaurentAlgebra
    exact Q ⊗[R] S
  letI : CommRing P₁ := by
    letI : Algebra R S := relativeLaurentAlgebra
    exact Algebra.TensorProduct.instCommRing («R» := R) (A := Q) («B» := S)
  let upperGround : Algebra k P₁ := by
    letI : Algebra R S := relativeLaurentAlgebra
    exact Algebra.TensorProduct.leftAlgebra («R» := R) («S» := k) (A := Q) (B := S)
  letI : Algebra k P₁ := upperGround
  letI : SMul k P₁ := upperGround.toSMul
  let upperBase : Algebra Q P₁ := by
    letI : Algebra R S := relativeLaurentAlgebra
    exact Algebra.TensorProduct.leftAlgebra («R» := R) («S» := Q) (A := Q) (B := S)
  letI : Algebra Q P₁ := upperBase
  letI : SMul Q P₁ := upperBase.toSMul
  letI : Algebra (Qi (q₀ * l)) P₁ := upperBase
  letI : SMul (Qi (q₀ * l)) P₁ := upperBase.toSMul
  letI : IsScalarTower k (Qi (q₀ * l)) P₁ := by
    letI : Algebra R S := relativeLaurentAlgebra
    exact coverLeftTensorGroundTower k R Q S
  letI : CommRing (P₁ ⊗[k] H) :=
    Algebra.TensorProduct.instCommRing («R» := k) (A := P₁) («B» := H)
  letI : SMulCommClass k Q P₁ := ⟨fun a b z => by
    simp only [Algebra.smul_def]
    ac_rfl⟩
  letI : Algebra (Qi (q₀ * l)) (P₁ ⊗[k] H) :=
    Algebra.TensorProduct.leftAlgebra («R» := k) («S» := Q) (A := P₁) (B := H)
  have hQ (x : Qi (q₀ * l)) : v₀ (algebraMap (Qi (q₀ * l)) (P (q₀ * l) S₀) x) =
      pRel (algebraMap (Qi (q₀ * l)) P₁ x) :=
    (markedCover_baseRealization S₀ hN x).trans (hRelBase (x : Q)).symm
  letI : HopfAlgebra k H₀ := widePVActualStageHopf W
  let ρ₀ := ramifiedRelativeNativeCoaction (dvd_mul_right q₀ l) (widePVActualStageTorsor W)
  let w := (widePVActualStageGroupEquiv W).toAlgEquiv
  let jNative := w.symm.toAlgHom.comp (j₀ : J →ₐ[k] widePVGroup W)
  have hPublic (x : A) :=
    (widePVPublicStageCoaction_apply W (incl x)).symm.trans (h₀ x)
  have hOld (x : A) :=
    tensor_eq_of_right_relabeling incl w (j₀ : J →ₐ[k] widePVGroup W) (hPublic x)
  have mapAfter {K A' B' C' J' H' : Type} [Field K]
      [CommRing A'] [CommRing B'] [CommRing C'] [CommRing J'] [CommRing H']
      [Algebra K A'] [Algebra K B'] [Algebra K C'] [Algebra K J'] [Algebra K H']
      (f : A' →ₐ[K] B') (g : B' →ₐ[K] C') (j : J' →ₐ[K] H') (z : A' ⊗[K] J') :
      Algebra.TensorProduct.map g (AlgHom.id K H') (Algebra.TensorProduct.map f j z) =
        Algebra.TensorProduct.map (g.comp f) j z := by
    change ((Algebra.TensorProduct.map g (AlgHom.id K H')).comp (Algebra.TensorProduct.map f j)) z = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hNative (x : A) :=
    ramifiedRelativeNativeCoaction_native («k» := k) («S» := S₀) (H := H₀)
      (p := q₀) (q := q₀ * l) (dvd_mul_right q₀ l) (widePVActualStageTorsor W) (incl x)
  have h₀' (x : A) :=
    (hNative x).trans ((congrArg (Algebra.TensorProduct.map i (AlgHom.id k H₀)) (hOld x)).trans
      (mapAfter incl i jNative (σ x)))
  have h₁' (x : A) :=
    (hRelIncl (F x)).trans ((congrArg (Algebra.TensorProduct.map aRel (AlgHom.id k H)) (h₁ x)).trans
      (mapAfter F aRel (j₁ : J →ₐ[k] H) (σ x)))
  have hDiagram :=
    exists_properQuotient_commonBaseDiagram_of_product («k» := k) («Q» := Qi (q₀ * l))
      (A := A) («P₀» := P (q₀ * l) S₀) (P₁ := P₁) (D := J) («H₀» := H₀) (H₁ := H) («V» := V)
      p σ hp a₀ a₁ ρ₀ X.coaction
      jNative (j₁ : J →ₐ[k] H) h₀' h₁' v₀ pRel hQ hA
  obtain ⟨Z, i₀, i₁, hi₀, hi₁, hLower⟩ := hDiagram
  letI : Algebra R S := absoluteLaurentAlgebra
  letI : SMul R S := absoluteLaurentAlgebra.toSMul
  letI : IsScalarTower R A S := absoluteTower
  let A₁ := (((T (-1) : R) • upper.system)ᵀ)
  let YOrigin := Units.map s'.toRingHom.mapMatrix.toMonoidHom upper.frame
  let YInf := Units.map si.toRingHom.mapMatrix.toMonoidHom upper.frame
  have hsiEuler (x : S) :
      phaseDerivation (formalInfinityLaurentLogDerivation qi) wt (si x) =
        si (algebraMap R S (T (-1)) * D x) :=
    (hsiD x).trans (congrArg (fun z : S => si (z * D x)) (hBaseS (T (-1))).symm)
  have hEq := evaluatedCoverFrame_equations D upper.frame upper.system upper.equation hN hqi
    wt s' si hs'D hsiEuler hs'Base hsiBase
  have hOrd (v : upper.index) : upper.orders v ∣ l := by
    have h : upper.orders v ∣ ∏ i, upper.orders i :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hrank := congrArg (fun degree : ℕ => upper.orders v ∣ degree) (upper.orders_product.trans hRank)
    exact (hrank.mp h).trans (dvd_mul_left r e)
  have hTaylor (u v) : ∃ f : C, wideLaurentTaylor f.val = lower.prefactor.val u v := by
    obtain ⟨f, hf⟩ := hTaylor₀ u v
    exact ⟨⟨f.val, hFC n f.property⟩, hf⟩
  have hBase (x : R) : b₀ (algebraMap R A x) =
      formalBaseEmbedding (stage17_laurentBasePullback k q₀ x) := by
    change stage38_logAmbient (b (algebraMap R A x)) = _
    rw [hb, hjBase]
    rfl
  have hY := coverFrame_map_stage_of_coaction aRel ρ (affineHopfCoactionOnGround X)
    hRelIncl upper.frame.val upper.connectedMatrix.val upper.connectedEquivariance
  let ζ₀ := markedCoverPrimitiveRoot hN
  let ζi := markedCoverPrimitiveRoot hqi
  have hCompare := exists_actualCoverGroupQuotient_over_properLower_of_tameFormalCoverPoints
    (d₀ := d₀) (d₁ := upper.rank) («q₀» := q₀) (m := l)
    (Base := R) («R» := A) («S» := S) (H := upper.kernel) (ι := upper.index) (α := Fin ν)
    (Arel := P₁) (Hcover := H) (K := J)
    lower hDegree hq upper.torsor upper.orders upper.splitIn upper.splitOut upper.split upper.splitTensor
    hl hOrd δ D hDAlgebra upper.differential b₀ b₁ hb₀D hb₁D hMatch
    (stage17_laurentBasePullback k q₀) hBase Y₀.val hGen₀ 1 V₀
    (by simpa only [Units.val_one, Matrix.map_one, map_zero, map_one, one_mul] using hNorm₀)
    upper.kernelMatrix upper.frame upper.kernelEquivariance hqi ζ₀.val ζi.val ζ₀.property ζi.property
    wt hwt A₁ YOrigin YInf
    (Matrix.ext fun _ _ => rfl) hEq.1 hEq.2 frames stages n hFC hV hCoverage hClass hTaylor (dvd_mul_right q₀ l)
    X Drel hRelCo aRel pRel hpRel hUpper hRelD Z i₀ i₁ (fun x => (hLower x).symm)
    upper.connectedMatrix upper.connectedGeneration hY j₀ j₁ hi₀ hi₁
  obtain ⟨m, hm, t, v, _, _, hSquare, hMarked⟩ := hCompare
  exact ⟨m, hm, t, v, hSquare, hMarked⟩

end

end EValuesFactorization
