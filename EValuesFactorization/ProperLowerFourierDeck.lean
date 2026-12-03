import EValuesFactorization.ActualCoverEvaluatedFrame
import EValuesFactorization.ArithmeticInfinityFrame
import EValuesFactorization.EmbeddedLowerCoverPrefactor
import EValuesFactorization.OriginLaurentBaseEvaluation
import EValuesFactorization.WidePVInfinityPoint

/-! Normalize the frame of the proper quotient using the original marked
stage, including the origin point selected for the upper finite cover. -/

namespace EValuesFactorization

noncomputable section

open HahnSeries WideE StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix TensorProduct WideE

local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q" => LaurentLogBase κ
local notation "R" => LaurentPolynomial κ
local notation "L" => LaurentSeries κ
local notation "E" => RatFunc L
local notation "B" => Polynomial L
local notation "I" => fun d : ℕ => Fin (d + 1)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {n : ℕ} {F : BroadArithmeticFrame (Fin n)}
  {Y : Matrix (Fin n) (Fin n) (subfieldEntireFunctionAlgebra κ)}
  (W : RamifiedFundamental F Y)

local instance properLowerDeckCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance properLowerDeckCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The marked proper quotient frame has a literal Laurent prefactor in the
same original stage. Its lower origin point can be the point chosen in the
upper finite-cover calculation. -/
theorem exists_properLowerFourierDeck
    {A : Type} [CommRing A] [Algebra κ A] [Algebra R A]
    (δ : Derivation κ A A) (j : A →ₐ[κ] W.candidate)
    (hD : ∀ a, widePVCandidateDerivation W (j a) = j (δ a))
    (hBase : ∀ a : R, j (algebraMap R A a) =
      algebraMap Q W.candidate (stage17_laurentBasePullback κ W.degree a))
    (hFrame : HasArithmeticInfinityFrame F.system)
    (ζ : κˣ) (hζ : IsPrimitiveRoot (ζ : κ) W.degree)
    (b₀ : A →ₐ[κ] B) (hb₀ : ∀ a, formalLaurentLogDerivation W.degree (b₀ a) = b₀ (δ a))
    (hb : ∀ a, stage38_logAmbient (b₀ a) = (j a : E))
    {d : ℕ} (U : (Matrix (I d) (I d) A)ˣ) (C : Matrix (I d) (I d) R)
    (hU : matrixDerivative δ U.val = C.map (algebraMap R A) * U.val) :
    ∃ (deck : FourierCoverDeckFrame κ d) (V : (Matrix (I d) (I d) Q)ˣ),
      deck.originDegree = W.degree ∧
      deck.connection = (((LaurentPolynomial.T (-1) : R) • C)ᵀ) ∧
      U.val.map (stage38_logAmbient.comp b₀).toRingHom =
        deck.prefactor.val.map ((RatFunc.C : L →+* E).comp
          (TateDisk.formalLaurentExpand κ W.degree (Nat.pos_of_ne_zero W.positive))) *
          V.val.map formalBaseEmbedding.toRingHom ∧
      ∀ i j, ∃ s : wideFrobeniusAlgebra F, wideLaurentTaylor s.val = deck.prefactor.val i j := by
  letI : IsAlgClosed κ := stage17_algebraicTaylorField_isAlgClosed
  obtain ⟨m, hm, ν, w, Vinf, hw, hV⟩ := hFrame
  change (Fin ν →₀ ℤ) →+ κ at w
  let q := W.degree
  let hq : 0 < q := Nat.pos_of_ne_zero W.positive
  let hqi : 0 < q * m := Nat.mul_pos hq hm
  letI : NeZero (q * m : ℕ) := ⟨hqi.ne'⟩
  letI : NeZero ((q * m : ℕ) : κ) := ⟨Nat.cast_ne_zero.mpr hqi.ne'⟩
  obtain ⟨ζi, hζi⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (q * m)
  let ζi' := Units.mk0 ζi (hζi.ne_zero hqi.ne')
  let P := LaurentLattice (Fin ν) B
  letI : IsDomain P := laurentLattice_isDomain (Fin ν) B
  let wt : (Fin ν →₀ ℤ) →+ κ := (q : κ)⁻¹ • w
  have hwt : Function.Injective wt := by
    intro a b h
    change (q : κ)⁻¹ * w a = (q : κ)⁻¹ * w b at h
    exact hw (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')) h)
  obtain ⟨bi₀, hbi₀, hbiBase⟩ := exists_widePVCandidateInfinityPoint_of_frame W hm w hw Vinf hV
  let bi : A →ₐ[κ] P := bi₀.comp j
  let r : R →+* A := algebraMap R A
  let t : R := LaurentPolynomial.T (-1)
  let A₀ := (t • C)ᵀ
  let Yi := Units.map bi.toRingHom.mapMatrix.toMonoidHom U
  have hOriginCoeff (a : R) : b₀ (r a) =
      Polynomial.C (TateDisk.formalLaurentExpand κ q hq (laurentPolynomialToSeries a)) := by
    rw [← originLaurentBaseEvaluation_pullback hq]
    apply stage38_logAmbient_injective
    rw [hb, show j (r a) = _ from hBase a]
    rfl
  have hInfinityCoeff (a : R) : bi (r a) =
      AddMonoidAlgebra.single 0 (Polynomial.C (infinityLaurentEvaluation (q * m) hqi a)) := by
    change bi₀ (j (algebraMap R A a)) = _
    rw [hBase, hbiBase]
    change AddMonoidAlgebra.single 0 (ramifiedInfinityLogEvaluation m hm (stage17_laurentBasePullback κ q a)) = _
    rw [ramifiedInfinityLogEvaluation_pullback q m hq hm]
  have hInfDer (a : A) : phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) wt (bi a) =
      bi (r t * δ a) := by
    change phaseDerivation (formalInfinityLaurentLogDerivation (q * m)) wt (bi₀ (j a)) =
      bi₀ (j (r t * δ a))
    exact (hbi₀ (j a)).trans (congrArg bi₀ (by
      rw [map_mul, show j (r t) = _ from hBase t, hD]))
  have hEq := evaluatedCoverFrame_equations δ U C hU hq hqi wt b₀ bi hb₀ hInfDer
    hOriginCoeff hInfinityCoeff
  obtain ⟨deck, V, hd₀, _, hConn, hNorm, hTaylor⟩ :=
    exists_embeddedLowerCoverPrefactor W hqi ζ ζi' hζ hζi wt hwt j b₀ hb U Yi A₀ hEq.1 hEq.2
  exact ⟨deck, V, hd₀, hConn, hNorm, hTaylor⟩

end

end EValuesFactorization
