import EValuesFactorization.ArithmeticInfinityFrame
import EValuesFactorization.SelectedFormalCoverPoints
import EValuesFactorization.WidePVInfinityPoint
import EValuesFactorization.WidePVOriginPoint
import EValuesFactorization.OriginLaurentBaseEvaluation

/-! The two local evaluations of a chosen lower quotient restrict from
the same original marked stage and lift to the same finite cover. -/

noncomputable section

open StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Polynomial WideE

namespace EValuesFactorization

local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q" => LaurentLogBase κ
local notation "L" => RatFunc (LaurentSeries κ)
local notation "B" => (LaurentSeries κ)[X]
local notation "R₀" => LaurentPolynomial κ

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra κ)}
  (W : RamifiedFundamental F Y)

local instance markedCoverCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance markedCoverCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A lower quotient with its prescribed differential embedding in the
original stage has the two formal points needed for the finite-cover
realization. -/
theorem exists_markedWidePVFormalCoverPoints
    {H R S : Type} [CommRing H] [CommRing R] [CommRing S] [IsDomain S]
    [Algebra κ R] [Algebra κ S] [Algebra R S] [IsScalarTower κ R S]
    [Algebra R₀ R] [Algebra R₀ S] [IsScalarTower R₀ R S]
    [HopfAlgebra κ H] [Module.Finite κ H] [Module.Finite R S] [Algebra.Etale R S]
    (T : AffineHopfTorsor κ R S H)
    (hAbelian : ∀ a b : H →ₐ[κ] κ, hopfPointMul a b = hopfPointMul b a)
    (δ : Derivation κ R R) (z : R) (j : R →ₐ[κ] W.candidate) (hj : Function.Injective j)
    (hD : ∀ a, widePVCandidateDerivation W (j a) = j (δ a))
    (hz : j z = algebraMap Q W.candidate
      (stage17_laurentBasePullback κ W.degree (LaurentPolynomial.T (-1))))
    (hBase : ∀ a : R₀, j (algebraMap R₀ R a) =
      algebraMap Q W.candidate (stage17_laurentBasePullback κ W.degree a))
    (hFrame : HasArithmeticInfinityFrame F.system)
    {m : ℕ} (hm : 0 < m) (hOrder : Module.finrank κ H ∣ m) :
    ∃ (qi ν : ℕ) (hqi : 0 < qi) (wt : (Fin ν →₀ ℤ) →+ κ) (D : Derivation κ S S)
      (b : R →ₐ[κ] B) (s₀ : S →ₐ[κ] B) (si : S →ₐ[κ] LaurentLattice (Fin ν) B),
      Function.Injective wt ∧
      (∀ a, stage38_logAmbient (b a) = (j a : L)) ∧
      (∀ a, formalLaurentLogDerivation W.degree (b a) = b (δ a)) ∧
      (∀ a, D (algebraMap R S a) = algebraMap R S (δ a)) ∧
      (∀ a, s₀ (algebraMap R S a) = stage38_logRamification m hm.ne' (b a)) ∧
      (∀ a, formalLaurentLogDerivation (W.degree * m) (s₀ a) = s₀ (D a)) ∧
      Function.Injective s₀ ∧
      (∀ a, phaseDerivation (formalInfinityLaurentLogDerivation qi) wt (si a) =
        si (algebraMap R S z * D a)) ∧
      (∀ a : R₀, s₀ (algebraMap R₀ S a) = Polynomial.C
        (TateDisk.formalLaurentExpand κ (W.degree * m) (Nat.mul_pos (Nat.pos_of_ne_zero W.positive) hm)
          (laurentPolynomialToSeries a))) ∧
      ∀ a : R₀, si (algebraMap R₀ S a) = infinityPhaseBaseEvaluation qi hqi a := by
  letI : IsAlgClosed κ := stage17_algebraicTaylorField_isAlgClosed
  obtain ⟨q, hq, ν, w, V, hw, hV⟩ := hFrame
  change (Fin ν →₀ ℤ) →+ κ at w
  letI : IsDomain (LaurentLattice (Fin ν) B) := laurentLattice_isDomain (Fin ν) B
  obtain ⟨bo, hbo, hInc⟩ := exists_widePVCandidateOriginPoint W
  obtain ⟨bi, hbi, hbiBase⟩ := exists_widePVCandidateInfinityPoint_of_frame W hq w hw V hV
  let o := bo.comp j
  let i := bi.comp j
  let w' : (Fin ν →₀ ℤ) →+ κ := (W.degree : κ)⁻¹ • w
  have hoInj : Function.Injective o := by
    intro a b hab
    apply hj
    apply Subtype.ext
    exact (hInc (j a)).symm.trans ((congrArg (fun x : B => stage38_logAmbient x) hab).trans (hInc (j b)))
  have ho (a : R) : formalLaurentLogDerivation W.degree (o a) = o (δ a) := by
    change formalLaurentLogDerivation W.degree (bo (j a)) = bo (j (δ a))
    rw [hbo, hD]
  have hi (a : R) : phaseDerivation (formalInfinityLaurentLogDerivation (W.degree * q)) w' (i a) =
      i (z * δ a) := by
    change phaseDerivation (formalInfinityLaurentLogDerivation (W.degree * q)) w' (bi (j a)) =
      bi (j (z * δ a))
    rw [hbi, ← hz, hD, map_mul j]
  obtain ⟨D, s₀, si, hLift, h₀, hd₀, hInj, hsi, hdi⟩ :=
    exists_sameDifferentialFormalCoverPoints T hAbelian W.degree (W.degree * q) hm hOrder w' δ z o hoInj ho i hi
  let wt : (Fin ν →₀ ℤ) →+ κ := (m : κ)⁻¹ • w'
  have hwt : Function.Injective wt := by
    intro a b h
    change ((m : κ)⁻¹ * ((W.degree : κ)⁻¹ * w a)) =
      ((m : κ)⁻¹ * ((W.degree : κ)⁻¹ * w b)) at h
    exact hw (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr W.positive))
      (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')) h))
  let hN := Nat.pos_of_ne_zero W.positive
  let hNq := Nat.mul_pos hN hq
  have hoBase (a : R₀) : o (algebraMap R₀ R a) = Polynomial.C
      (TateDisk.formalLaurentExpand κ W.degree hN (laurentPolynomialToSeries a)) := by
    rw [← originLaurentBaseEvaluation_pullback hN]
    apply stage38_logAmbient_injective
    change stage38_logAmbient (bo (j (algebraMap R₀ R a))) = _
    rw [hInc, hBase]
    rfl
  have hiBase (a : R₀) : i (algebraMap R₀ R a) = AddMonoidAlgebra.single 0
      (Polynomial.C (infinityLaurentEvaluation (W.degree * q) hNq a)) := by
    change bi (j (algebraMap R₀ R a)) = _
    rw [hBase, hbiBase]
    change AddMonoidAlgebra.single 0
      (ramifiedInfinityLogEvaluation q hq (stage17_laurentBasePullback κ W.degree a)) = _
    rw [ramifiedInfinityLogEvaluation_pullback W.degree q hN hq]
  refine ⟨W.degree * q * m, ν, Nat.mul_pos hNq hm, wt, D, o, s₀, si,
    hwt, fun a => hInc (j a), ho, hLift, h₀, hd₀, hInj, hdi, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply R₀ R S, h₀, hoBase]
    change (Polynomial.C (TateDisk.formalLaurentExpand κ W.degree hN (laurentPolynomialToSeries a))).map
      (TateDisk.formalLaurentExpand κ m hm) = _
    rw [Polynomial.map_C, formalLaurentExpand_comp_apply hN hm]
  · intro a
    rw [IsScalarTower.algebraMap_apply R₀ R S, hsi, hiBase, formalPhasePowerCover_single,
      nsmul_zero, Polynomial.map_C]
    exact congrArg (fun c : LaurentSeries κ => AddMonoidAlgebra.single 0 (Polynomial.C c))
      (formalLaurentExpand_comp_apply hNq hm (laurentPolynomialToSeriesAtInfinity a))

end EValuesFactorization
