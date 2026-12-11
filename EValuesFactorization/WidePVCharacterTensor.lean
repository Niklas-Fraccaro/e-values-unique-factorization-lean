import EValuesFactorization.ActualValueAlgebras
import EValuesFactorization.WidePVCoherentTower
import EValuesFactorization.WidePVNumericalHopfLimit
import EValuesFactorization.WidePVActualCharacterPhases
import EValuesFactorization.NumericalCharacterKernelStages
import EValuesFactorization.NumericalCharacterNormalizedSection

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

/-- A specified right tensor factor exhausts the displayed stages over the
original exponential coefficient algebra. -/
def IsCompatibleCharacterTensorModel (A C : Type) [CommRing A] [Algebra B A]
    [CommRing C] [Algebra k₀ C] (T : ℕ → Subalgebra B A) : Prop :=
  ∃ (S : ℕ → Subalgebra k₀ C),
    IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧ (∀ n, Algebra.FiniteType k₀ (S n)) ∧
      ∃ (E : (B ⊗[k₀] C) ≃ₐ[B] A),
        ∀ n, ∃ Eₙ : (B ⊗[k₀] S n) ≃ₐ[B] T n,
          ∀ z, (Eₙ z : A) = E (Algebra.TensorProduct.map (AlgHom.id B B) (S n).val z)

/-- The tensor decomposition restricts to the displayed stages. -/
def HasCompatibleCharacterTensor (A : Type) [CommRing A] [Algebra B A]
    (T : ℕ → Subalgebra B A) : Prop :=
  ∃ (C : Type) (ring : CommRing C),
    letI : CommRing C := ring
    ∃ (coeff : Algebra k₀ C),
      letI : Algebra k₀ C := coeff
      IsCompatibleCharacterTensorModel A C T

/-- The same Hopf section determines the normalized phases and the quotient
used by the global and finite tensor charts. -/
def HasCompatibleCharacterHopfTensor {A : Type} [CommRing A] [HopfAlgebra k₀ A] [Algebra B A]
    (jB : B →ₐ[k₀] A) (T : ℕ → Subalgebra B A) : Prop :=
  ∃ (f : AddMonoidAlgebra k₀ k₀ →ₐc[k₀] A) (r : A →ₐc[k₀] AddMonoidAlgebra k₀ k₀),
    r.comp f = BialgHom.id k₀ _ ∧
    (∀ β, f (AddMonoidAlgebra.single β 1) = normalizedExponential jB (Bialgebra.counitAlgHom k₀ A) β) ∧
    IsCompatibleCharacterTensorModel A (A ⧸ hopfKernelIdeal f) T

theorem HasCompatibleCharacterHopfTensor.hasCompatibleCharacterTensor
    {A : Type} [CommRing A] [HopfAlgebra k₀ A] [Algebra B A]
    {jB : B →ₐ[k₀] A} {T : ℕ → Subalgebra B A} (h : HasCompatibleCharacterHopfTensor jB T) :
    HasCompatibleCharacterTensor A T := by
  obtain ⟨f, _, _, _, hTensor⟩ := h
  exact ⟨A ⧸ hopfKernelIdeal f, inferInstance, inferInstance, hTensor⟩

private theorem exists_tensorStageEquiv_of_range
    {k R A C D : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra R A] [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
    (S : Subalgebra k C) (T : Subalgebra R A) (E : (R ⊗[k] C) ≃ₐ[R] A)
    (u : D ≃ₐ[k] S)
    (hT : (E.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R R) (S.val.comp u.toAlgHom))).range = T) :
    ∃ e : (R ⊗[k] S) ≃ₐ[R] T,
      ∀ z, (e z : A) = E (Algebra.TensorProduct.map (AlgHom.id R R) S.val z) := by
  let t : (R ⊗[k] S) →ₐ[R] R ⊗[k] C := Algebra.TensorProduct.map (AlgHom.id R R) S.val
  let ψ := E.toAlgHom.comp t
  let U : (R ⊗[k] D) ≃ₐ[R] (R ⊗[k] S) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) u
  have hψ : ψ.comp U.toAlgHom = E.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R R) (S.val.comp u.toAlgHom)) := by
    change E.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id R R) S.val).comp
      (Algebra.TensorProduct.map (AlgHom.id R R) u.toAlgHom)) = _
    rw [← Algebra.TensorProduct.map_id_comp]
  have hRange : ψ.range = T := by
    rw [← hT, ← hψ]
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := U.surjective z
      exact ⟨x, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨U z, hz⟩
  have htMap : (t.restrictScalars k).toLinearMap =
      TensorProduct.map (LinearMap.id : R →ₗ[k] R) S.val.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have ht : Function.Injective t := by
    change Function.Injective (t.restrictScalars k).toLinearMap
    rw [htMap]
    exact TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id Subtype.val_injective
  let e := (AlgEquiv.ofInjective ψ (E.injective.comp ht)).trans (Subalgebra.equivOfEq _ _ hRange)
  exact ⟨e, fun _ => rfl⟩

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
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val)
    (stage : ℕ → Set A) (hRange : ∀ n, Set.range (j n) = stage n) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    HasCompatibleCharacterHopfTensor jB (fun n => Algebra.adjoin B (stage n)) := by
  letI : Algebra B A := jB.toRingHom.toAlgebra
  have classify (n : ℕ) (u : (H n)ˣ) : IsAlgebraicScalarExp (ev (j n (u : H n))) := by
    rw [he]
    exact hunit n u
  have cover (b : k₀) : ∃ n, b ∈ numericalCharacterLattice
      (ev.comp (j n : H n →ₐ[k₀] A)) (classify n) := by
    obtain ⟨n, χ, c, hc, hχ⟩ := hphase b
    refine ⟨n, Additive.ofMul χ, ?_⟩
    exact exponentialPhaseOfUnit_eq _ (classify n) χ.val hc ((he n (χ.val : H n)).trans hχ)
  obtain ⟨f, S, hDomain, hMono, hAll, hStages, E, hImage, hf⟩ :=
    exists_numericalCharacterKernelStages_with_phase_maps ev hev i hi j hj hStep hCover classify cover jB hjB
  obtain ⟨g, r, hrg, _, hg⟩ :=
    exists_numericalCharacterHopfSection_with_stages ev hev i hi j hj hStep hCover classify cover
  have hfg := numericalCharacterSection_eq_of_stage_maps ev hev j hj classify cover f g hf hg
  have hrf : r.comp f = BialgHom.id k₀ _ := by
    rw [hfg]
    exact hrg
  refine ⟨f, r, hrf, numericalCharacterSection_single_eq_normalizedExponential ev hev j hj classify
    cover jB hjB f hf, S, hDomain, hMono, hAll, fun n => (hStages n).1, E, ?_⟩
  intro n
  obtain ⟨_, _, u, hu⟩ := hStages n
  exact exists_tensorStageEquiv_of_range (S n) (Algebra.adjoin B (stage n)) E u
    ((hImage n ((S n).val.comp u.toAlgHom) hu).trans (congrArg (Algebra.adjoin B) (hRange n)))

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
/-- The marked numerical tower gives a Hopf retraction with the exact
normalized phases and the compatible tensor charts on its kernel. -/
theorem exists_widePVCharacterHopfTensor_with_stageImages
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n) :
    let inc := (Subalgebra.inclusion hB).toRingHom
    letI : Algebra B A := inc.toAlgebra
    ∃ hopf : HopfAlgebra k₀ A,
      letI : HopfAlgebra k₀ A := hopf
      letI : Algebra k₀ A := hopf.toBialgebra.toAlgebra
      ∃ jB : B →ₐ[k₀] A, jB.toRingHom = inc ∧
        HasCompatibleCharacterHopfTensor jB
          (fun n => Algebra.adjoin B {x : A | (x : ℂ) ∈ Dₙ n}) := by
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
  have hRange (n : ℕ) : Set.range (j n) = {x : A | (x : ℂ) ∈ Dₙ n} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      change (j n t : ℂ) ∈ Dₙ n
      rw [hEval]
      exact ((widePVActualNumericalChart (P n) (p n)).symm t).property
    · intro hx
      let z : Dₙ n := ⟨x, hx⟩
      refine ⟨widePVActualNumericalChart (P n) (p n) z, Subtype.ext ?_⟩
      rw [hEval, widePVActualNumericalEmbedding_chart]
  refine ⟨hopf, jB, rfl, ?_⟩
  exact exists_characterKernelStages_of_stageCharts (H := fun n => ↥(Hₙ n)) ev hev i hi j hj hStep hCover
    (fun n => widePVActualNumericalEmbedding (P n) (p n))
    (fun n x => (hVal (j n x)).trans (hEval n x))
    (fun n => widePVActualNumericalEmbedding_unit (P n) (p n))
    (exists_phase_in_numericalStages F P p phase) jB hjB _ hRange

include P in
/-- The actual numerical tower has compatible tensor charts at every stage. -/
theorem exists_widePVCharacterTensor_with_stageImages
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n) :
    letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
    HasCompatibleCharacterTensor A (fun n => Algebra.adjoin B {x : A | (x : ℂ) ∈ Dₙ n}) := by
  obtain ⟨hopf, jB, _, h⟩ := exists_widePVCharacterHopfTensor_with_stageImages F P A hB hV hD cover phase
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : HopfAlgebra k₀ A := hopf
  letI : Algebra k₀ A := hopf.toBialgebra.toAlgebra
  exact h.hasCompatibleCharacterTensor

include P in
/-- The numerical tower exhausts the finite-type right factor in its
character tensor decomposition. -/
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
  obtain ⟨C, ring, coeff, S, hDomain, hMono, hAll, hFinite, E, _⟩ :=
    exists_widePVCharacterTensor_with_stageImages F P A hB hV hD cover phase
  exact ⟨C, ring, coeff, S, hDomain, hMono, hAll, hFinite, ⟨E⟩⟩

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

/-- A cofinal strict numerical tower with its compatible character tensor
decomposition on every stage after adjoining exponential scalars. -/
theorem exists_strictValueCharacterTensor_with_stageImages :
    letI : Algebra B strictEValueSubring := exponentialToStrict.toAlgebra
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
        (_ : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ a : strictEValueSubring, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      HasCompatibleCharacterTensor strictEValueSubring
        (fun n => Algebra.adjoin B {x : strictEValueSubring | (x : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))}) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_strictNumericalFrobeniusTower
  exact ⟨d, F, P, hV, hCover, exists_widePVCharacterTensor_with_stageImages F P strictNumericalValueAlgebra
    exponentialAlgebra_le_strictNumerical hV hD hCover hPhase⟩

/-- A cofinal broad numerical tower with its compatible character tensor
decomposition on every stage after adjoining exponential scalars. -/
theorem exists_wideValueCharacterTensor_with_stageImages :
    letI : Algebra B WideE.valueSubring := exponentialToWide.toAlgebra
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
        (_ : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ a : WideE.valueSubring, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      HasCompatibleCharacterTensor WideE.valueSubring
        (fun n => Algebra.adjoin B {x : WideE.valueSubring | (x : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))}) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_wideNumericalFrobeniusTower
  exact ⟨d, F, P, hV, hCover, exists_widePVCharacterTensor_with_stageImages F P wideNumericalValueAlgebra
    exponentialAlgebra_le_wideNumerical hV hD hCover hPhase⟩

/-- Proposition 5 for the strict value ring, with normalized phase values
and compatible charts on all the actual enlarged stages. -/
theorem exists_strictValueCharacterHopfTensor_with_stageImages :
    letI : Algebra B strictEValueSubring := exponentialToStrict.toAlgebra
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
        (_ : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ a : strictEValueSubring, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      ∃ hopf : HopfAlgebra k₀ strictEValueSubring,
        letI : HopfAlgebra k₀ strictEValueSubring := hopf
        letI : Algebra k₀ strictEValueSubring := hopf.toBialgebra.toAlgebra
        ∃ jB : B →ₐ[k₀] strictEValueSubring, jB.toRingHom = exponentialToStrict ∧
          HasCompatibleCharacterHopfTensor jB
            (fun n => Algebra.adjoin B
              {x : strictEValueSubring | (x : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))}) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_strictNumericalFrobeniusTower
  exact ⟨d, F, P, hV, hCover, exists_widePVCharacterHopfTensor_with_stageImages F P strictNumericalValueAlgebra
    exponentialAlgebra_le_strictNumerical hV hD hCover hPhase⟩

/-- Proposition 5 for the broad value ring, with normalized phase values
and compatible charts on all the actual enlarged stages. -/
theorem exists_wideValueCharacterHopfTensor_with_stageImages :
    letI : Algebra B WideE.valueSubring := exponentialToWide.toAlgebra
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
        (_ : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ a : WideE.valueSubring, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      ∃ hopf : HopfAlgebra k₀ WideE.valueSubring,
        letI : HopfAlgebra k₀ WideE.valueSubring := hopf
        letI : Algebra k₀ WideE.valueSubring := hopf.toBialgebra.toAlgebra
        ∃ jB : B →ₐ[k₀] WideE.valueSubring, jB.toRingHom = exponentialToWide ∧
          HasCompatibleCharacterHopfTensor jB
            (fun n => Algebra.adjoin B
              {x : WideE.valueSubring | (x : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))}) := by
  obtain ⟨d, F, P, hV, hD, hCover, hPhase⟩ := exists_wideNumericalFrobeniusTower
  exact ⟨d, F, P, hV, hCover, exists_widePVCharacterHopfTensor_with_stageImages F P wideNumericalValueAlgebra
    exponentialAlgebra_le_wideNumerical hV hD hCover hPhase⟩

end

end EValuesFactorization
