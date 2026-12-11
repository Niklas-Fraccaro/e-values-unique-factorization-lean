import EValuesFactorization.NormalStageUnion
import EValuesFactorization.NormalizationFractionBaseChange
import EValuesFactorization.HeightOneFiniteExtension
import EValuesFactorization.TensorNormalizationEtaleCriterion
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! A finite normalization model from an exhaustive tower of flat normality-preserving stages. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A finite field extension and its normalization descend to one stage of the exhaustion. -/
theorem exists_normalizationModel_of_flat_exhaustion
    {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    {L : Type} [Field L] [Algebra (FractionRing S) L] [Algebra S L]
    [IsScalarTower S (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] [Algebra.IsSeparable (FractionRing S) L]
    (stage : ℕ → Subring S) (hMono : Monotone stage) (cover : ∀ s : S, ∃ i, s ∈ stage i)
    (hNoeth : ∀ i, IsNoetherianRing (stage i)) (hFactorial : ∀ i, UniqueFactorizationMonoid (stage i))
    (hLimitFlat : ∀ i, Module.Flat (stage i) S)
    (hStageFlat : ∀ {i j : ℕ} (hij : i ≤ j),
      letI : Algebra (stage i) (stage j) := (Subring.inclusion (hMono hij)).toAlgebra
      Module.Flat (stage i) (stage j))
    (hNormal : ∀ {i j : ℕ} (hij : i ≤ j) {N : Type} [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
      [Algebra (stage i) N] (_hN : Function.Injective (algebraMap (stage i) N)),
      letI : Algebra (stage i) (stage j) := (Subring.inclusion (hMono hij)).toAlgebra
      ∀ [IsDomain (N ⊗[stage i] stage j)], IsIntegrallyClosed (N ⊗[stage i] stage j)) :
    (∃ i : ℕ,
      let A := stage i
      let K := embeddedFractionStage (FractionRing S) A
      ∃ (f : Polynomial K), f.Monic ∧ Irreducible f ∧
        letI : Algebra A (AdjoinRoot f) := ((algebraMap K (AdjoinRoot f)).comp (algebraMap A K)).toAlgebra
        Nonempty (S ⊗[A] integralClosure A (AdjoinRoot f) ≃ₐ[S] integralClosure S L)) ∧
    Module.Finite S (integralClosure S L) ∧ Algebra.FinitePresentation S (integralClosure S L) := by
  let F₀ := FractionRing S
  obtain ⟨_, i, f, φ, hm, hi, _, _, _⟩ :=
    exists_stage_for_finite_field_extension (L := L) F₀ stage hMono cover
  let A := stage i
  let K := embeddedFractionStage F₀ A
  let L₀ := AdjoinRoot f
  letI : Fact (Irreducible f) := ⟨hi⟩
  letI : Module.Finite K L₀ := hm.finite_adjoinRoot
  letI : Algebra.IsSeparable K L₀ := inferInstance
  letI : Algebra A L₀ := ((algebraMap K L₀).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K L₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra A F₀ := ((algebraMap S F₀).comp A.subtype).toAlgebra
  letI : IsScalarTower A S F₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A K F₀ := IsScalarTower.of_algebraMap_eq fun a => (embeddedFractionStage_algebraMap F₀ A a).symm
  let hBase := IsLocalization.algebraTensorEquiv A⁰ K F₀ L₀
  let eBase : F₀ ⊗[A] L₀ ≃ₐ[F₀] F₀ ⊗[K] L₀ :=
    AlgEquiv.ofRingEquiv (f := hBase.symm.toRingEquiv) (by intro a; rfl)
  let eL := eBase.trans φ
  let N := integralClosure A L₀
  letI : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension (R := A) K (L := L₀)
  have hNinj : Function.Injective (algebraMap A N) := fun _ _ he =>
    (IsFractionRing.injective A K) ((algebraMap K L₀).injective (congrArg Subtype.val he))
  letI : Module.Flat A S := hLimitFlat i
  letI : Module.Free K L₀ := Module.Free.of_divisionRing K L₀
  letI : Module.Flat A K := IsLocalization.flat K A⁰
  letI : Module.Flat A L₀ := Module.Flat.trans A K L₀
  let j := normalizationTensorFieldMap (B := S) eL
  letI : IsDomain (S ⊗[A] N) := Function.Injective.isDomain j (normalizationTensorFieldMap_injective eL)
  let swap := Algebra.TensorProduct.comm A N S
  letI : IsDomain (N ⊗[A] S) := Function.Injective.isDomain swap.toRingHom swap.injective
  let B (m : ℕ) := stage (i + m)
  letI (m : ℕ) : Algebra A (B m) := (Subring.inclusion (hMono (Nat.le_add_right i m))).toAlgebra
  letI (m : ℕ) : IsScalarTower A (B m) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hB : Monotone B := fun _ _ hab => hMono (Nat.add_le_add_left hab i)
  have hcover (s : S) : ∃ m, s ∈ B m := by
    obtain ⟨m, hm⟩ := cover s
    exact ⟨m, hMono (Nat.le_add_left m i) hm⟩
  have hBflat (m : ℕ) : Module.Flat A (B m) := hStageFlat (Nat.le_add_right i m)
  have hBnormal (m : ℕ) [IsDomain (N ⊗[A] B m)] : IsIntegrallyClosed (N ⊗[A] B m) :=
    hNormal (Nat.le_add_right i m) hNinj
  letI : IsIntegrallyClosed (N ⊗[A] S) :=
    isIntegrallyClosed_tensor_of_subring_exhaustion B hB hcover hBflat hNinj hBnormal
  letI : IsIntegrallyClosed (S ⊗[A] N) :=
    isIntegrallyClosed_of_equiv (A := N ⊗[A] S) swap.toRingEquiv
  letI : IsNoetherianRing A := hNoeth i
  letI : UniqueFactorizationMonoid A := hFactorial i
  have hAS : Function.Injective (algebraMap A S) := Subtype.val_injective
  have equiv := normalizationEquiv_of_flat_field_model (K := K) (L := L₀) (B := S) (E := L) hAS eL
  exact ⟨⟨i, f, hm, hi, ⟨equiv⟩⟩, (normalization_of_flat_field_model (K := K) hAS eL).2⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The finite model furnished by the exhaustion gives the full height-one criterion
over the union if the lower stages satisfy purity. -/
theorem normalization_etale_iff_heightOne_of_flat_exhaustion
    {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    {L : Type} [Field L] [Algebra (FractionRing S) L] [Algebra S L]
    [IsScalarTower S (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] [Algebra.IsSeparable (FractionRing S) L]
    (stage : ℕ → Subring S) (hMono : Monotone stage) (cover : ∀ s : S, ∃ i, s ∈ stage i)
    (hNoeth : ∀ i, IsNoetherianRing (stage i)) (hFactorial : ∀ i, UniqueFactorizationMonoid (stage i))
    (hLimitFlat : ∀ i, Module.Flat (stage i) S)
    (hStageFlat : ∀ {i j : ℕ} (hij : i ≤ j),
      letI : Algebra (stage i) (stage j) := (Subring.inclusion (hMono hij)).toAlgebra
      Module.Flat (stage i) (stage j))
    (hNormal : ∀ {i j : ℕ} (hij : i ≤ j) {N : Type} [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
      [Algebra (stage i) N] (_hN : Function.Injective (algebraMap (stage i) N)),
      letI : Algebra (stage i) (stage j) := (Subring.inclusion (hMono hij)).toAlgebra
      ∀ [IsDomain (N ⊗[stage i] stage j)], IsIntegrallyClosed (N ⊗[stage i] stage j))
    (hPurity : ∀ i, HeightOnePurityForFiniteNormalDomains (stage i)) :
    Algebra.Etale S (integralClosure S L) ↔ ∀ Q : PrimeSpectrum (integralClosure S L),
      Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt S Q.asIdeal := by
  obtain ⟨⟨i, f, hm, hf, ⟨e⟩⟩, _⟩ :=
    exists_normalizationModel_of_flat_exhaustion (L := L)
      stage hMono cover hNoeth hFactorial hLimitFlat hStageFlat hNormal
  let A := stage i
  let K := embeddedFractionStage (FractionRing S) A
  let M := AdjoinRoot f
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI : Module.Finite K M := hm.finite_adjoinRoot
  letI : Algebra A M := ((algebraMap K M).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure A M
  letI : IsNoetherianRing A := hNoeth i
  letI : UniqueFactorizationMonoid A := hFactorial i
  letI : Module.Finite A C := IsIntegralClosure.finite A K M C
  letI : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have hInj : Function.Injective (algebraMap A C) := normalization_algebraMap_injective (K := K)
  let B (n : ℕ) := stage (i + n)
  have hAB (n : ℕ) : A ≤ B n := hMono (Nat.le_add_right i n)
  have hB : Monotone B := fun _ _ hab => hMono (Nat.add_le_add_left hab i)
  have hBcover (s : S) : ∃ n, s ∈ B n := by
    obtain ⟨n, hn⟩ := cover s
    exact ⟨n, hMono (Nat.le_add_left n i) hn⟩
  letI : Module.Flat (B 0) S := hLimitFlat i
  have hBflat (n : ℕ) :
      letI : Algebra A (B n) := (Subring.inclusion (hAB n)).toAlgebra
      Module.Flat A (B n) := hStageFlat (Nat.le_add_right i n)
  have hBnormal (n : ℕ) :
      letI : Algebra A (B n) := (Subring.inclusion (hAB n)).toAlgebra
      ∀ [IsDomain ((B n) ⊗[A] C)], IsIntegrallyClosed ((B n) ⊗[A] C) := by
    letI : Algebra A (B n) := (Subring.inclusion (hAB n)).toAlgebra
    change ∀ [IsDomain ((B n) ⊗[A] C)], IsIntegrallyClosed ((B n) ⊗[A] C)
    intro _
    let swap := Algebra.TensorProduct.comm A C (B n)
    letI : IsDomain (C ⊗[A] (B n)) := Function.Injective.isDomain swap.toRingHom swap.injective
    letI : IsIntegrallyClosed (C ⊗[A] (B n)) := hNormal (Nat.le_add_right i n) hInj
    exact isIntegrallyClosed_of_equiv (A := C ⊗[A] (B n)) swap.toRingEquiv
  exact etale_iff_heightOne_of_embeddedTensorStages hInj e B hAB hB hBcover
    (fun n => hNoeth (i + n)) hBflat (fun h => hStageFlat (Nat.add_le_add_left h i))
    hBnormal (fun n => hPurity (i + n))

end

end EValuesFactorization
