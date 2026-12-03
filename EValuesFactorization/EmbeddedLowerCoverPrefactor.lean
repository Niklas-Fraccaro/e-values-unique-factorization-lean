import EValuesFactorization.FormalCoverDeckArithmeticNormalization
import EValuesFactorization.ActualLowerLaurentPrefactor
import EValuesFactorization.WidePVValueFiber

/-! Normalize an exact lower quotient frame in the original marked coefficient chart. -/

noncomputable section

open HahnSeries StrictEUnit WideEIntegralClosed WideE
open scoped LaurentSeries Matrix TensorProduct WideE

namespace EValuesFactorization

local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q" => LaurentLogBase κ
local notation "R" => LaurentPolynomial κ
local notation "L" => LaurentSeries κ
local notation "E" => RatFunc L
local notation "B" => Polynomial L
local notation "I" d:max => Fin (d + 1)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorLaurentAction wideCommonPrefactorScalarAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure

local instance (priority := 4000) embeddedLowerTensorMul
    (S : Subalgebra (LaurentPolynomial WideE.AlgebraicComplex) WidePunctured) (q : ℕ) :
    Mul (RamifiedRelativeStage WideE.AlgebraicComplex q S) := (wideCommonTensorRing S q).toMul

variable {n : ℕ} {F : BroadArithmeticFrame (Fin n)}
  {G : Matrix (Fin n) (Fin n) (subfieldEntireFunctionAlgebra κ)}
  (W : RamifiedFundamental F G)

local instance embeddedLowerCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance embeddedLowerCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The exact lower frame supplies a deck packet with a finite right factor.
Its prefactor entries are Taylor images of the original marked stage because
the recorded embedding sends the entries of that same lower frame into it. -/
theorem exists_embeddedLowerCoverPrefactor
    {Rold : Type*} [CommRing Rold] [Algebra κ Rold] {d qi : ℕ} {α : Type*}
    (hqi : 0 < qi) (ζ ζi : κˣ) (hζ : IsPrimitiveRoot (ζ : κ) W.degree)
    (hζi : IsPrimitiveRoot (ζi : κ) qi)
    (wt : (α →₀ ℤ) →+ κ) (hwt : Function.Injective wt)
    (j : Rold →ₐ[κ] W.candidate) (b : Rold →ₐ[κ] B)
    (hb : ∀ a, stage38_logAmbient (b a) = (j a : E))
    (U : (Matrix (I d) (I d) Rold)ˣ) (Yi : (Matrix (I d) (I d) (LaurentLattice α B))ˣ)
    (A : Matrix (I d) (I d) R)
    (hOrigin : matrixDerivative (formalLaurentLogDerivation W.degree) (U.val.map b.toRingHom) =
      (((single (1 : ℤ) (1 : κ) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand κ W.degree (Nat.pos_of_ne_zero W.positive))).map Polynomial.C) *
          U.val.map b.toRingHom)
    (hInfinity : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation qi) wt) Yi.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* LaurentLattice α B).mapMatrix
        (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
          (TateDisk.formalLaurentExpand κ qi hqi)).map Polynomial.C) * Yi.val) :
    ∃ (deck : FourierCoverDeckFrame κ d) (V : (Matrix (I d) (I d) Q)ˣ),
      deck.originDegree = W.degree ∧ deck.infinityDegree = qi ∧ deck.connection = A ∧
      U.val.map (stage38_logAmbient.comp b).toRingHom =
        deck.prefactor.val.map ((RatFunc.C : L →+* E).comp
          (TateDisk.formalLaurentExpand κ W.degree (Nat.pos_of_ne_zero W.positive))) *
          V.val.map formalBaseEmbedding.toRingHom ∧
      (∀ i j, ∃ s : wideFrobeniusAlgebra F, wideLaurentTaylor s.val = deck.prefactor.val i j) := by
  letI : IsAlgClosed κ := stage17_algebraicTaylorField_isAlgClosed
  let q := W.degree
  let hq : 0 < q := Nat.pos_of_ne_zero W.positive
  let Y₀ := Units.map b.toRingHom.mapMatrix.toMonoidHom U
  obtain ⟨deck, V, hd₀, hdi, hA, hFactor⟩ := exists_fourierCoverDeckFrame_of_formalCoverPoints
    hq hqi ζ ζi hζ hζi wt hwt A Y₀ Yi hOrigin hInfinity
  have hNorm : U.val.map (stage38_logAmbient.comp b).toRingHom =
      deck.prefactor.val.map ((RatFunc.C : L →+* E).comp (TateDisk.formalLaurentExpand κ q hq)) *
        V.val.map formalBaseEmbedding.toRingHom :=
    formalCover_ambientFactorization hq Y₀.val deck.prefactor.val V.val hFactor
  let T := RamifiedRelativeStage WideE.AlgebraicComplex q (wideFrobeniusAlgebra F)
  let e := wideRamifiedStageEquiv W
  let M : Matrix (I d) (I d) T := fun i l => e.symm (j (U.val i l))
  let φ := wideRamifiedStageMap W
  have hM : M.map φ =
      U.val.map (stage38_logAmbient.comp b).toRingHom := by
    apply Matrix.ext
    intro i l
    let c := j (U.val i l)
    have hEval : (e (e.symm c)).val = φ (e.symm c) :=
      wideRamifiedStageEquiv_coe W (e.symm c)
    exact hEval.symm.trans ((congrArg Subtype.val (e.apply_symm_apply c)).trans (hb (U.val i l)).symm)
  refine ⟨deck, V, hd₀, hdi, hA, hNorm, ?_⟩
  apply exists_wideLaurentTaylor_of_lowerAmbientFactorization (wideFrobeniusAlgebra F) hq M deck.prefactor.val 1 V
  have hOne : (1 : Matrix (I d) (I d) (LaurentLogBase WideE.AlgebraicComplex)).map
      (formalBaseEmbedding (k := WideE.AlgebraicComplex)).toRingHom = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  change M.map φ = _
  rw [hM, hNorm, Units.val_one, hOne, one_mul] <;> rfl

end EValuesFactorization
