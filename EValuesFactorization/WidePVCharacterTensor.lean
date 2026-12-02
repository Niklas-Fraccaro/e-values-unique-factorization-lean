import EValuesFactorization.ActualValueAlgebras
import EValuesFactorization.WidePVCoherentTower
import EValuesFactorization.WidePVNumericalHopfLimit
import EValuesFactorization.WidePVActualCharacterPhases
import EValuesFactorization.NumericalCharacterKernelStages

/-! The character tensor splitting of the actual strict and broad value rings. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing
attribute [local instance 4000] Algebra.toModule

local instance widePVTensorCoefficientAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem exists_characterKernelStages_of_stageCharts
    {A : Type} [CommRing A] [HopfAlgebra k₀ A] [IsDomain A]
    {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
    [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
    (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
    (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
    (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
    (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
    (hCover : ∀ a : A, ∃ n x, j n x = a)
    (e : ∀ n, H n →ₐ[k₀] ℂ) (he : ∀ n x, ev (j n x) = e n x)
    (hunit : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (e n (u : H n)))
    (hphase : ∀ b : k₀, ∃ (n : ℕ) (χ : normalizedGrouplikeUnits (k := k₀) (H := H n))
      (c : k₀), c ≠ 0 ∧ e n (χ.val : H n) = (c : ℂ) * Complex.exp (b : ℂ))
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        ∃ S : ℕ → Subalgebra k₀ C,
          IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧
          (∀ n, Algebra.FiniteType k₀ (S n)) ∧ Nonempty ((B ⊗[k₀] C) ≃ₐ[B] A) := by
  have classify (n : ℕ) (u : (H n)ˣ) : IsAlgebraicScalarExp (ev (j n (u : H n))) := by
    rw [he]
    exact hunit n u
  have cover (b : k₀) : ∃ n, b ∈ numericalCharacterLattice
      (ev.comp (j n : H n →ₐ[k₀] A)) (classify n) := by
    obtain ⟨n, χ, c, hc, hχ⟩ := hphase b
    refine ⟨n, Additive.ofMul χ, ?_⟩
    exact exponentialPhaseOfUnit_eq _ (classify n) χ.val hc ((he n (χ.val : H n)).trans hχ)
  obtain ⟨f, S, hDomain, hMono, hAll, hStages, hEquiv⟩ :=
    exists_numericalCharacterKernelStages ev hev i hi j hj hStep hCover classify cover jB hjB
  exact ⟨A ⧸ hopfKernelIdeal f, inferInstance, inferInstance, S, hDomain, hMono, hAll,
    fun n => (hStages n).1, hEquiv⟩

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance tensorLimitStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) := widePVGroupHopf (P n)
local instance tensorLimitStageDomain (n : ℕ) : IsDomain (Hₙ n) := widePVGroup_isDomain (P n)
local instance tensorLimitStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

private theorem exists_phase_in_numericalStages
    (p : ∀ n, Dₙ n →ₐ[k₀] k₀)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n)
    (b : k₀) :
    ∃ (n : ℕ) (χ : normalizedGrouplikeUnits (k := k₀) (H := Hₙ n)) (c : k₀), c ≠ 0 ∧
      widePVActualNumericalEmbedding (P n) (p n) (χ.val : Hₙ n) =
        (c : ℂ) * Complex.exp (b : ℂ) := by
  refine Exists.imp ?_ (phase b)
  intro n h
  exact exists_widePVActualNormalizedGrouplike_with_phase (F := F n) (Y := 0) (P n) (p n) b h.1 h.2

include P in
/-- The actual numerical tower gives an exhaustive sequence of finite-type
character-kernel stages in the right factor of its tensor splitting. -/
theorem exists_widePVCharacterKernelStages
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n) :
    letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        ∃ S : ℕ → Subalgebra k₀ C,
          IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧
          (∀ n, Algebra.FiniteType k₀ (S n)) ∧ Nonempty ((B ⊗[k₀] C) ≃ₐ[B] A) := by
  let p₀ : Dₙ 0 →ₐ[k₀] k₀ := (Bialgebra.counitAlgHom k₀ (Hₙ 0)).comp (widePVValueAlgEquiv (P 0)).toAlgHom
  obtain ⟨i, p, _, _, hi, hChart⟩ := exists_coherentWidePVNumericalCharts F P hV p₀
  obtain ⟨hopf, ev, j, hVal, hj, hCover, hStep, hEval⟩ :=
    exists_widePVNumericalHopfLimit F P A hV hD cover p i hChart
  let inc : B →+* A := (Subalgebra.inclusion hB).toRingHom
  have hinc (c : B) : (inc c : ℂ) = (c : ℂ) := rfl
  letI : HopfAlgebra k₀ A := hopf
  letI : Algebra k₀ A := hopf.toBialgebra.toAlgebra
  have hev : Injective ev := fun x y h =>
    Subtype.ext ((hVal x).symm.trans (h.trans (hVal y)))
  let jB : B →ₐ[k₀] A :=
    { toRingHom := inc
      commutes' := fun c => hev (by
        change ev (inc (algebraMap k₀ B c)) = ev (algebraMap k₀ A c)
        rw [ev.commutes, hVal, hinc]
        exact exponentialAlgebra.val.commutes c) }
  have hjB : ev.comp jB = exponentialAlgebra.val := by
    apply AlgHom.ext
    intro c
    change ev (jB c) = (c : ℂ)
    exact (hVal (jB c)).trans (hinc c)
  exact exists_characterKernelStages_of_stageCharts (H := fun n => ↥(Hₙ n)) ev hev i hi j hj hStep hCover
    (fun n => widePVActualNumericalEmbedding (P n) (p n))
    (fun n x => (hVal (j n x)).trans (hEval n x))
    (fun n => widePVActualNumericalEmbedding_unit (P n) (p n))
    (exists_phase_in_numericalStages F P p phase) jB hjB

include P in
/-- Every cofinal tower containing both exponential phases gives the tensor
splitting over the actual exponential coefficient algebra. -/
theorem exists_widePVCharacterTensor
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n) :
    letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        Nonempty ((B ⊗[k₀] C) ≃ₐ[B] A) := by
  obtain ⟨C, ring, coeff, _, _, _, _, _, hEquiv⟩ :=
    exists_widePVCharacterKernelStages F P A hB hV hD cover phase
  exact ⟨C, ring, coeff, hEquiv⟩

/-- The finite character kernels exhaust the right factor for strict values. -/
theorem exists_strictValueCharacterKernelStages :
    letI : Algebra B strictEValueSubring := exponentialToStrict.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        ∃ S : ℕ → Subalgebra k₀ C,
          IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧
          (∀ n, Algebra.FiniteType k₀ (S n)) ∧
          Nonempty ((B ⊗[k₀] C) ≃ₐ[B] strictEValueSubring) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_strictNumericalFrobeniusTower
  exact exists_widePVCharacterKernelStages F P strictNumericalValueAlgebra
    exponentialAlgebra_le_strictNumerical hV hD hCover hPhase

/-- The finite character kernels exhaust the right factor for broad values. -/
theorem exists_wideValueCharacterKernelStages :
    letI : Algebra B WideE.valueSubring := exponentialToWide.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        ∃ S : ℕ → Subalgebra k₀ C,
          IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧
          (∀ n, Algebra.FiniteType k₀ (S n)) ∧
          Nonempty ((B ⊗[k₀] C) ≃ₐ[B] WideE.valueSubring) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_wideNumericalFrobeniusTower
  exact exists_widePVCharacterKernelStages F P wideNumericalValueAlgebra
    exponentialAlgebra_le_wideNumerical hV hD hCover hPhase

/-- The strict value ring splits over the exponential coefficient ring. -/
theorem exists_strictValueCharacterTensor :
    letI : Algebra B strictEValueSubring := exponentialToStrict.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        Nonempty ((B ⊗[k₀] C) ≃ₐ[B] strictEValueSubring) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_strictNumericalFrobeniusTower
  exact exists_widePVCharacterTensor F P strictNumericalValueAlgebra
    exponentialAlgebra_le_strictNumerical hV hD hCover hPhase

/-- The broad value ring splits over the exponential coefficient ring. -/
theorem exists_wideValueCharacterTensor :
    letI : Algebra B WideE.valueSubring := exponentialToWide.toAlgebra
    ∃ (C : Type) (ring : CommRing C),
      letI : CommRing C := ring
      ∃ (coeff : Algebra k₀ C),
        letI : Algebra k₀ C := coeff
        Nonempty ((B ⊗[k₀] C) ≃ₐ[B] WideE.valueSubring) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_wideNumericalFrobeniusTower
  exact exists_widePVCharacterTensor F P wideNumericalValueAlgebra
    exponentialAlgebra_le_wideNumerical hV hD hCover hPhase

end

end EValuesFactorization
