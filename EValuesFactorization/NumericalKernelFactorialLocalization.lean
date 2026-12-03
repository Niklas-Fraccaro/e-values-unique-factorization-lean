import EValuesFactorization.NumericalCharacterKernelCover
import EValuesFactorization.NumericalKernelHopfTower
import EValuesFactorization.ScalarLocalizationCofinalHopf

/-! Compatible factorial realizations in later finite stages give the
factoriality of the localization of the numerical union. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance numericalFactorialCoefficientAlgebra : Algebra k₀ B := exponentialAlgebra.algebra
local instance numericalFactorialGroundClosed : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed

set_option synthInstance.maxHeartbeats 130000

section Realizations

variable {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  (ev : ∀ n, H n →ₐ[k₀] ℂ) (hev : ∀ n, Injective (ev n))
  (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev n (u : H n)))

local notation "b" => (fun n => numericalCharacterGroupBialgHom (ev n) (classify n) (hev n))
local notation "Q" => (fun n => H n ⧸ hopfKernelIdeal (b n))
local notation "t" => (fun n m v hv =>
  numericalCharacterKernelTransition (ev n) (ev m) (hev n) (hev m) (classify n) (classify m) v hv)

/-- Every finite character-kernel stage embeds into a factorial Hopf
subalgebra of some later stage through the original numerical comparison. -/
def HasNumericalCharacterKernelRealizations : Prop :=
  letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  ∀ (_hDom : ∀ n, IsDomain (Q n))
    (_hInj : ∀ n m (v : H n →ₐc[k₀] H m)
      (hv : (ev m).comp (v : H n →ₐ[k₀] H m) = ev n), Injective (t n m v hv)) n,
  ∃ (m : ℕ) (v : H n →ₐc[k₀] H m) (hv : (ev m).comp (v : H n →ₐ[k₀] H m) = ev n)
    (S : Subalgebra k₀ (Q m)),
    (t n m v hv : Q n →ₐ[k₀] Q m).range ≤ S ∧ IsFactorialHopfStage (FractionRing B) S

end Realizations

variable {A : Type} [CommRing A] [HopfAlgebra k₀ A] [IsDomain A]
  {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
  (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
  (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))

local notation "evₙ" => (fun n => ev.comp (j n : H n →ₐ[k₀] A))
local notation "hej" => (fun n => hev.comp (hj n))
local notation "b" => (fun n => numericalCharacterGroupBialgHom (evₙ n) (classify n) (hej n))
local notation "Q" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Factorial Hopf realizations may be chosen at different later indices for
different stages. The numerical compatibility determines their comparison
with the same character-kernel limit. -/
theorem scalarLocalization_factorial_of_numericalCharacterCovers
    (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
    (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
    (hCover : ∀ a : A, ∃ n x, j n x = a)
    (coverV : ∀ a : k₀, ∃ n, a ∈ numericalCharacterLattice (evₙ n) (classify n))
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val)
    (hInj : Injective jB)
    (hUnits : ∀ x : A, IsUnit x → ∃ z : B, jB z = x)
    (hRealized : HasNumericalCharacterKernelRealizations evₙ hej classify) :
    letI : IsDomain (Localization (scalarDenominators jB.toRingHom)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ (scalarDenominators_le_nonZeroDivisors hInj)
    UniqueFactorizationMonoid (Localization (scalarDenominators jB.toRingHom)) := by
  letI : Algebra B A := jB.toRingHom.toAlgebra
  obtain ⟨f, e, g, hDom, he, hAll, hComp, hMark, ⟨T⟩⟩ :=
    exists_numericalCharacterKernelHopfTower ev hev i hi j hj hStep hCover classify coverV jB hjB
  let C := A ⧸ hopfKernelIdeal f
  letI : HopfAlgebra k₀ C := (hopfKernelIdeal_isHopf f).quotientHopf
  letI : IsDomain C := hDom
  letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  letI : ∀ n, Algebra.FiniteType k₀ (Q n) := fun n =>
    Algebra.FiniteType.of_surjective inferInstance (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)))
      (Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)))
  have hTransition (n m : ℕ) (v : H n →ₐc[k₀] H m)
      (hv : (evₙ m).comp (v : H n →ₐ[k₀] H m) = evₙ n) :
      (e m).comp (numericalCharacterKernelTransition (evₙ n) (evₙ m) (hej n) (hej m)
        (classify n) (classify m) v hv) = e n := by
    apply BialgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)) x
    change e m (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b m)) (v a)) =
      e n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) a)
    rw [hMark, hMark]
    apply congrArg (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f))
    exact hev (AlgHom.congr_fun hv a)
  have hDomQ (m : ℕ) : IsDomain (Q m) := Function.Injective.isDomain (e m : Q m →ₐ[k₀] C) (he m)
  have hInjQ n m v hv : Injective (numericalCharacterKernelTransition (evₙ n) (evₙ m) (hej n) (hej m)
      (classify n) (classify m) v hv) := by
    have h : Injective ((e m).comp (numericalCharacterKernelTransition (evₙ n) (evₙ m) (hej n) (hej m)
        (classify n) (classify m) v hv)) := by
      rw [hTransition n m v hv]
      exact he n
    exact Injective.of_comp h
  refine scalarLocalization_factorial_of_realizedFactorialHopfKernels T hInj hUnits e he g hComp hAll ?_
  intro n
  obtain ⟨m, v, hv, S, hS, hFactorial⟩ := hRealized hDomQ hInjQ n
  letI : IsDomain (Q m) := hDomQ m
  letI : HopfAlgebra k₀ S := hFactorial.hopf.hopfAlgebra
  letI : Algebra.FiniteType k₀ S := hFactorial.finiteType
  let s : S →ₐc[k₀] C := (e m).comp hFactorial.hopf.bialgHom
  let t := numericalCharacterKernelTransition (evₙ n) (evₙ m) (hej n) (hej m)
    (classify n) (classify m) v hv
  have hs : Injective s := (he m).comp Subtype.val_injective
  refine ⟨(s : S →ₐ[k₀] C).range, ?_,
    isFactorialHopfStage_range s hs hFactorial.factorial hFactorial.scalarFactorial⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨t x, hS ⟨x, rfl⟩⟩, ?_⟩
  exact DFunLike.congr_fun (hTransition n m v hv) x

end

end EValuesFactorization
