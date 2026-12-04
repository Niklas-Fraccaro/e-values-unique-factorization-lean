import EValuesFactorization.LiteralDerivedAdjointCoordinates
import EValuesFactorization.NumericalCharacterKernelRealizedStage
import EValuesFactorization.WidePVKernelFactorialLocalization
import EValuesFactorization.WidePVMarkedNumericalComparison

/-! The proper-quotient realizations in one marked arithmetic tower give
factoriality of the localization of its numerical union. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "E₀" => exponentialAlgebra
local notation "K" => FractionRing E₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

local instance widePVAdjointCoefficientAlgebra : Algebra k₀ E₀ := exponentialAlgebra.algebra
local instance widePVAdjointGroundClosed : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance widePVAdjointStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) := widePVGroupHopf (P n)
local instance widePVAdjointStageDomain (n : ℕ) : IsDomain (Hₙ n) := widePVGroup_isDomain (P n)
local instance widePVAdjointStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

private def FactorialAdjointStageRealization (L H : Type) (J : ℕ → Type)
    [Field L] [Algebra k₀ L] [CommRing H] [HopfAlgebra k₀ H]
    [∀ m, CommRing (J m)] [∀ m, HopfAlgebra k₀ (J m)]
    (n : ℕ) (Marked : ∀ (m : ℕ), n ≤ m → (H →ₐc[k₀] J m) → Prop) : Prop :=
  ∃ (Q : UnitriangularKernelQuotient k₀ H),
    Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
    ∃ (D : Type) (rD : CommRing D),
      letI : CommRing D := rD
      ∃ (hD : HopfAlgebra k₀ D) (_dD : IsDomain D),
        letI : HopfAlgebra k₀ D := hD
        letI : HopfAlgebra k₀ Q.base := Q.isHopf.hopfAlgebra
        Algebra.FiniteType k₀ D ∧ (∀ u : Dˣ, ∃ a : k₀, algebraMap k₀ D a = (u : D)) ∧
        ∃ i : D →ₐc[k₀] Q.base, Injective i ∧
          (hopfInvariantDerivationsMap i).ker = center k₀ (hopfInvariantDerivations k₀ Q.base) ∧
          HasLiteralDerivedAdjointCoordinates i ∧
          ∃ (B : Type) (rB : CommRing B),
            letI : CommRing B := rB
            ∃ (hB : HopfAlgebra k₀ B) (dB : IsDomain B),
              letI : HopfAlgebra k₀ B := hB
              letI : IsDomain B := dB
              Algebra.FiniteType k₀ B ∧ UniqueFactorizationMonoid B ∧
              UniqueFactorizationMonoid (L ⊗[k₀] B) ∧
              ∃ j : D →ₐc[k₀] B, Injective j ∧ (j : D →ₐ[k₀] B).toRingHom.Finite ∧
                ∃ (m : ℕ) (h : n ≤ m) (t : H →ₐc[k₀] J m) (v : B →ₐc[k₀] J m),
                  v.comp j = t.comp (Q.projection.comp i) ∧ Marked m h t

/-- Realization over the proper adjoint quotient, with the original
comparison and the factoriality required at the scalar field. -/
def HasFactorialAdjointCoverRealization (hV : Monotone Vₙ) (n : ℕ) : Prop :=
  FactorialAdjointStageRealization K (Hₙ n) Hₙ n
    (fun m h t => IsWidePVNumericalTransition (P n) (P m) (hV h) t)

private def NumericalEvaluationTransition
    {H J : Type} [CommRing H] [CommRing J] [HopfAlgebra k₀ H] [HopfAlgebra k₀ J]
    (ev : H →ₐ[k₀] ℂ) (ev' : J →ₐ[k₀] ℂ) (t : H →ₐc[k₀] J) : Prop :=
  ev'.comp (t : H →ₐ[k₀] J) = ev

private theorem numericalEvaluationTransition_of_apply
    {H J : Type} [CommRing H] [CommRing J] [HopfAlgebra k₀ H] [HopfAlgebra k₀ J]
    (ev : H →ₐ[k₀] ℂ) (ev' : J →ₐ[k₀] ℂ) (t : H →ₐc[k₀] J)
    (h : ∀ x, ev' (t x) = ev x) : NumericalEvaluationTransition ev ev' t :=
  AlgHom.ext h

private theorem numericalCharacterKernelRealizations_of_adjoint
    {J : ℕ → Type} [∀ n, CommRing (J n)] [∀ n, HopfAlgebra k₀ (J n)]
    [∀ n, IsDomain (J n)] [∀ n, Algebra.FiniteType k₀ (J n)]
    (ev : ∀ n, J n →ₐ[k₀] ℂ) (hev : ∀ n, Injective (ev n))
    (cl : ∀ n (u : (J n)ˣ), IsAlgebraicScalarExp (ev n (u : J n)))
    (Marked : ∀ n m, n ≤ m → (J n →ₐc[k₀] J m) → Prop)
    (compatible : ∀ n m (h : n ≤ m) (t : J n →ₐc[k₀] J m),
      Marked n m h t → NumericalEvaluationTransition (ev n) (ev m) t)
    (covers : ∀ n, FactorialAdjointStageRealization K (J n) J n (Marked n)) :
    HasNumericalCharacterKernelRealizations ev hev cl := by
  intro hDomain hInjective n
  obtain ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnitsD, i, hi, hAdj, _, B, ringB, hopfB,
    domB, ftB, hUFD, hScalar, j, hj, hFin, m, hm, t, v, hSquare, hMarked⟩ := covers n
  letI : CommRing D := ringD
  letI : CommRing B := ringB
  letI : HopfAlgebra k₀ D := hopfD
  letI : HopfAlgebra k₀ B := hopfB
  letI : IsDomain D := domD
  letI : IsDomain B := domB
  letI : Algebra.FiniteType k₀ D := ftD
  letI : Algebra.FiniteType k₀ B := ftB
  letI : HopfAlgebra k₀ Q.base := Q.isHopf.hopfAlgebra
  letI := hDomain n
  letI := hDomain m
  have ht : (ev m).comp (t : J n →ₐ[k₀] J m) = ev n := compatible n m hm t hMarked
  obtain ⟨S, hS, hFactorial⟩ := exists_factorialNumericalCharacterKernelStage
    (H := J n) (J := J m) («K» := K) Q hQ hDetect i hi hAdj j hj hFin hUnitsD hUFD hScalar t v hSquare
    (ev n) (ev m) (hev n) (hev m) (cl n) (cl m) ht (hInjective n m t ht)
  exact ⟨m, t, ht, S, hS, hFactorial⟩

private theorem numericalEvaluation_comp_of_markedTransition
    (hV : Monotone Vₙ) (p : ∀ n, Dₙ n →ₐ[k₀] k₀)
    (hP : ∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n)
    (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ)
    (he : ∀ n x, ev n x = widePVActualNumericalEmbedding (P n) (p n) x)
    (n m : ℕ) (hm : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m)
    (hMarked : IsWidePVNumericalTransition (P n) (P m) (hV hm) t) :
    @NumericalEvaluationTransition (Hₙ n) (Hₙ m)
      (widePVGroupCoordinateRing (P n)) (widePVGroupCoordinateRing (P m))
      (widePVGroupHopf (P n)) (widePVGroupHopf (P m)) (ev n) (ev m) t := by
  let values : ℕ → Subalgebra k₀ ℂ := Dₙ
  have hMonotone : Monotone values := fun _ _ h => wideStageValues_mono (hV h)
  have hSuccessor (a : ℕ) :
      (p (a + 1)).comp (Subalgebra.inclusion (hMonotone a.le_succ)) = p a := hP a
  have hp : (p m).comp (Subalgebra.inclusion (wideStageValues_mono (hV hm))) = p n :=
    @subalgebra_points_comp_of_le k₀ ℂ _ _ _ values hMonotone p hSuccessor n m hm
  refine @numericalEvaluationTransition_of_apply (Hₙ n) (Hₙ m)
    (widePVGroupCoordinateRing (P n)) (widePVGroupCoordinateRing (P m))
    (widePVGroupHopf (P n)) (widePVGroupHopf (P m)) (ev n) (ev m) t ?_
  intro x
  let lower : ℂ := widePVActualNumericalEmbedding (P n) (p n) x
  let upper : ℂ := widePVActualNumericalEmbedding (P m) (p m) (t x)
  have hUpper : ev m (t x) = upper := he m (t x)
  have hLower : ev n x = lower := he n x
  have hTransition : upper = lower :=
    widePVNumericalEmbedding_apply_of_markedTransition (P n) (P m) (hV hm) (p n) (p m) hp
      (t : Hₙ n →ₐ[k₀] Hₙ m) hMarked x
  exact hUpper.trans (hTransition.trans hLower.symm)

/-- On the original arithmetic stages, every marked comparison preserves
the numerical evaluations at compatible points. -/
theorem widePVNumericalEvaluation_comp_of_markedTransition
    (hV : Monotone Vₙ) (p : ∀ n, Dₙ n →ₐ[k₀] k₀)
    (hP : ∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n)
    (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ)
    (he : ∀ n x, ev n x = widePVActualNumericalEmbedding (P n) (p n) x)
    {n m : ℕ} (hm : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m)
    (hMarked : IsWidePVNumericalTransition (P n) (P m) (hV hm) t) :
    (ev m).comp (t : Hₙ n →ₐ[k₀] Hₙ m) = ev n :=
  numericalEvaluation_comp_of_markedTransition F P hV p hP ev he n m hm t hMarked

/-- Realizing a factorial adjoint cover for each of the chosen marked stages
gives factoriality of the literal scalar localization. -/
theorem scalarLocalization_factorial_of_widePVAdjointCoverRealizations
    (A : Subalgebra k₀ ℂ) (hB : E₀ ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n)
    (hUnits : ∀ x : A, IsUnit x → ∃ z : E₀, Subalgebra.inclusion hB z = x)
    (hCovers : ∀ n, HasFactorialAdjointCoverRealization F P hV n) :
    let f := (Subalgebra.inclusion hB).toRingHom
    letI : IsDomain (Localization (scalarDenominators f)) := IsLocalization.isDomain_of_le_nonZeroDivisors _
      (scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB))
    UniqueFactorizationMonoid (Localization (scalarDenominators f)) := by
  refine scalarLocalization_factorial_of_widePVNumericalCharacterCovers F P A hB hV hD cover phase hUnits ?_
  intro p hP ev hev he cl
  let marked (n m : ℕ) (h : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m) : Prop :=
    IsWidePVNumericalTransition (P n) (P m) (hV h) t
  refine @numericalCharacterKernelRealizations_of_adjoint Hₙ
    (fun n => widePVGroupCoordinateRing (P n)) (fun n => widePVGroupHopf (P n))
    (fun n => widePVGroup_isDomain (P n)) (fun n => widePVGroup_finiteType (P n)) ev hev cl marked ?_ ?_
  · exact numericalEvaluation_comp_of_markedTransition F P hV p hP ev he
  · exact hCovers

end

end EValuesFactorization
