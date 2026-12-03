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

/-- Realization over the proper adjoint quotient, with the original
comparison and the factoriality required at the scalar field. -/
def HasFactorialAdjointCoverRealization (hV : Monotone Vₙ) (n : ℕ) : Prop :=
  ∃ (Q : UnitriangularKernelQuotient k₀ (Hₙ n)),
    Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
    ∃ (D : Type) (rD : CommRing D),
      letI : CommRing D := rD
      ∃ (hD : HopfAlgebra k₀ D) (_dD : IsDomain D),
        letI : HopfAlgebra k₀ D := hD
        letI : HopfAlgebra k₀ Q.base := Q.isHopf.hopfAlgebra
        Algebra.FiniteType k₀ D ∧ (∀ u : Dˣ, ∃ a : k₀, algebraMap k₀ D a = (u : D)) ∧
        ∃ i : D →ₐc[k₀] Q.base, Injective i ∧
          (hopfInvariantDerivationsMap i).ker = center k₀ (hopfInvariantDerivations k₀ Q.base) ∧
          ∃ (B : Type) (rB : CommRing B),
            letI : CommRing B := rB
            ∃ (hB : HopfAlgebra k₀ B) (dB : IsDomain B),
              letI : HopfAlgebra k₀ B := hB
              letI : IsDomain B := dB
              Algebra.FiniteType k₀ B ∧ UniqueFactorizationMonoid B ∧
              UniqueFactorizationMonoid (K ⊗[k₀] B) ∧
              ∃ j : D →ₐc[k₀] B, Injective j ∧ (j : D →ₐ[k₀] B).toRingHom.Finite ∧
                ∃ (m : ℕ) (h : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m) (v : B →ₐc[k₀] Hₙ m),
                  v.comp j = t.comp (Q.projection.comp i) ∧
                  IsWidePVNumericalTransition (P n) (P m) (hV h) t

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
  apply scalarLocalization_factorial_of_widePVNumericalCharacterCovers F P A hB hV hD cover phase hUnits
  intro p hP ev hev he cl hDomain hInjective n
  obtain ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnitsD, i, hi, hAdj, B, ringB, hopfB,
    domB, ftB, hUFD, hScalar, j, hj, hFin, m, hm, t, v, hSquare, hMarked⟩ := hCovers n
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
  have ht : (ev m).comp (t : Hₙ n →ₐ[k₀] Hₙ m) = ev n := by
    have hp := subalgebra_points_comp_of_le Dₙ (wideStageValues_mono.comp hV) p hP hm
    have h := widePVNumericalEmbedding_comp_of_markedTransition (P n) (P m) (hV hm)
      (p n) (p m) hp (t : Hₙ n →ₐ[k₀] Hₙ m) hMarked
    apply AlgHom.ext
    intro x
    exact (he m (t x)).trans ((AlgHom.congr_fun h x).trans (he n x).symm)
  obtain ⟨S, hS, hFactorial⟩ := exists_factorialNumericalCharacterKernelStage
    (K := K) Q hQ hDetect i hi hAdj j hj hFin hUnitsD hUFD hScalar t v hSquare
    (ev n) (ev m) (hev n) (hev m) (cl n) (cl m) ht (hInjective n m t ht)
  exact ⟨m, t, ht, S, hS, hFactorial⟩

end

end EValuesFactorization
