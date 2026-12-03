import EValuesFactorization.MarkedWidePVGenerators
import EValuesFactorization.OriginLaurentBaseEvaluation
import EValuesFactorization.RamifiedInfinityLogBase
import EValuesFactorization.EmbeddedLowerCoverPrefactor

/-! The two points of a marked lower arithmetic stage normalize its literal generators. -/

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

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {n : ℕ} {F : BroadArithmeticFrame (Fin n)}
  {Y : Matrix (Fin n) (Fin n) (subfieldEntireFunctionAlgebra κ)}
  (W : RamifiedFundamental F Y) {α : Type*}

local instance markedCoverCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance markedCoverCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra
local instance markedCoverCandidateGroundAction : SMul κ W.candidate :=
  (markedCoverCandidateGround W).toSMul

local notation "P" => LaurentLattice α B

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The two differential points of the exact marked candidate give one lower
deck packet. The underlying matrix generates that candidate by its entries,
and its literal prefactor belongs to the original Laurent coefficient chart. -/
theorem exists_markedLowerCoverPrefactor {m : ℕ} (hm : 0 < m)
    (ζ ζi : κˣ) (hζ : IsPrimitiveRoot (ζ : κ) W.degree)
    (hζi : IsPrimitiveRoot (ζi : κ) (W.degree * m))
    (wt : (α →₀ ℤ) →+ κ) (hwt : Function.Injective wt)
    (b₀ : W.candidate →ₐ[κ] B) (bi : W.candidate →ₐ[κ] P)
    (hb₀ : ∀ a, formalLaurentLogDerivation W.degree (b₀ a) = b₀ (widePVCandidateDerivation W a))
    (hbAmbient : ∀ a, stage38_logAmbient (b₀ a) = (a : E))
    (hbi : ∀ a, phaseDerivation (formalInfinityLaurentLogDerivation (W.degree * m)) wt (bi a) =
      bi (algebraMap Q W.candidate (stage17_laurentBasePullback κ W.degree (LaurentPolynomial.T (-1))) *
        widePVCandidateDerivation W a))
    (hbiBase : ∀ a : Q, bi (algebraMap Q W.candidate a) = ramifiedInfinityPhaseBase (k := κ) (α := α) m hm a) :
    ∃ (U : (Matrix (Fin (n + 1)) (Fin (n + 1)) W.candidate)ˣ)
      (deck : FourierCoverDeckFrame κ n) (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) Q)ˣ),
      Algebra.adjoin Q (Set.range fun ij : Fin (n + 1) × Fin (n + 1) => U.val ij.1 ij.2) = ⊤ ∧
      deck.originDegree = W.degree ∧ deck.infinityDegree = W.degree * m ∧
      deck.connection = (((LaurentPolynomial.T (-1) : R) • determinantInverseFinConnection F.system)ᵀ) ∧
      U.val.map (stage38_logAmbient.comp b₀).toRingHom =
        deck.prefactor.val.map ((RatFunc.C : L →+* E).comp
          (TateDisk.formalLaurentExpand κ W.degree (Nat.pos_of_ne_zero W.positive))) *
          V.val.map formalBaseEmbedding.toRingHom ∧
      (∀ i j, ∃ s : wideFrobeniusAlgebra F, wideLaurentTaylor s.val = deck.prefactor.val i j) := by
  letI : IsAlgClosed κ := stage17_algebraicTaylorField_isAlgClosed
  obtain ⟨U, hGen, hU⟩ := exists_markedWidePVGeneratingFrame W
  let q := W.degree
  let hq : 0 < q := Nat.pos_of_ne_zero W.positive
  let hqi : 0 < q * m := Nat.mul_pos hq hm
  let C := determinantInverseFinConnection F.system
  let t : R := LaurentPolynomial.T (-1)
  let A := (t • C)ᵀ
  let r := (algebraMap Q W.candidate).comp (stage17_laurentBasePullback κ q)
  let Y₀ := Units.map b₀.toRingHom.mapMatrix.toMonoidHom U
  let Yi := Units.map bi.toRingHom.mapMatrix.toMonoidHom U
  let D := widePVCandidateDerivation W
  let D₀ := formalLaurentLogDerivation (k := κ) q
  let Di := phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) wt
  have hU' : matrixDerivative D U.val = r.mapMatrix C * U.val := hU
  have hOriginBase (a : Q) : b₀ (algebraMap Q W.candidate a) = laurentLogToSeriesPolynomial a := by
    apply stage38_logAmbient_injective
    rw [hbAmbient]
    rfl
  have hOriginCoeff (a : R) : b₀ (r a) =
      Polynomial.C (TateDisk.formalLaurentExpand κ q hq (laurentPolynomialToSeries a)) := by
    change b₀ (algebraMap Q W.candidate (stage17_laurentBasePullback κ q a)) = _
    rw [hOriginBase, originLaurentBaseEvaluation_pullback hq]
  have hOrigin : matrixDerivative D₀ Y₀.val =
      (((single (1 : ℤ) (1 : κ) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand κ q hq)).map Polynomial.C) * Y₀.val := by
    have hMap : matrixDerivative D₀ Y₀.val = b₀.toRingHom.mapMatrix (matrixDerivative D U.val) :=
      Matrix.ext fun i j => hb₀ (U.val i j)
    rw [hMap, hU', map_mul, show single (1 : ℤ) (1 : κ) • (A.map laurentPolynomialToSeries)ᵀ =
      C.map laurentPolynomialToSeries from originEulerMatrix_of_ordinaryCoverConnection C]
    congr 1
    exact Matrix.ext fun i j => hOriginCoeff (C i j)
  have hScaled : (matrixDerivative D U.val).map (fun c => r t * c) =
      r.mapMatrix (t • C) * U.val := by
    rw [hU']
    apply Matrix.ext
    intro i j
    change r t * (r.mapMatrix C * U.val) i j = (r.mapMatrix (t • C) * U.val) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change r t * (r (C i l) * U.val l j) = r (t * C i l) * U.val l j
    rw [map_mul, mul_assoc]
  have hInfinityCoeff (a : R) : bi (r a) =
      AddMonoidAlgebra.single 0 (Polynomial.C (infinityLaurentEvaluation (q * m) hqi a)) := by
    change bi (algebraMap Q W.candidate (stage17_laurentBasePullback κ q a)) = _
    rw [hbiBase]
    change AddMonoidAlgebra.single 0 (ramifiedInfinityLogEvaluation m hm (stage17_laurentBasePullback κ q a)) = _
    rw [ramifiedInfinityLogEvaluation_pullback q m hq hm]
  have hInfinity : matrixDerivative Di Yi.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix
        (((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map
          (TateDisk.formalLaurentExpand κ (q * m) hqi)).map Polynomial.C) * Yi.val := by
    have hMap : matrixDerivative Di Yi.val =
        bi.toRingHom.mapMatrix ((matrixDerivative D U.val).map (fun c => r t * c)) :=
      Matrix.ext fun i j => hbi (U.val i j)
    rw [hMap, hScaled, map_mul, show Aᵀ = t • C from Matrix.transpose_transpose _]
    congr 1
    exact Matrix.ext fun i j => hInfinityCoeff ((t • C) i j)
  obtain ⟨deck, V, hd₀, hdi, hA, hNorm, hTaylor⟩ := exists_embeddedLowerCoverPrefactor W
    hqi ζ ζi hζ hζi wt hwt (AlgHom.id κ W.candidate) b₀ hbAmbient U Yi A hOrigin hInfinity
  exact ⟨U, deck, V, hGen, hd₀, hdi, hA, hNorm, hTaylor⟩

end EValuesFactorization
