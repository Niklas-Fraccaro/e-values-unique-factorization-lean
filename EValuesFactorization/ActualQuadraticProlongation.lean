import EValuesFactorization.ActualValueQuadraticExample

/-! The vertical valuation in the quadratic example on the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex

local instance quadraticGroundField : Field k₀ := inferInstance
attribute [local instance 4000] Algebra.toSMul Algebra.toModule

/-- The monic quadratic chart describes every prolongation of the original DVR
to the field of the radical. Its normalized index is two. -/
def HasQuadraticUniformizerProlongation {R K : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (π : R) : Prop :=
  let f : R[X] := X ^ 2 - C π
  let g := f.map (algebraMap R K)
  let B := AdjoinRoot f
  let L := AdjoinRoot g
  let j : B →ₐ[R] L := adjoinRootGenericMap f
  ∃ (hg : Irreducible g), letI : Fact (Irreducible g) := ⟨hg⟩
    letI : Algebra B L := j.toRingHom.toAlgebra
    letI : IsDomain B := Function.Injective.isDomain j
      (adjoinRootGenericMap_injective f (monic_X_pow_sub_C _ (by decide)))
    letI : IsFractionRing B L := isFractionRing_adjoinRootGenericMap f (monic_X_pow_sub_C _ (by decide))
    ∃ (hDVR : IsDiscreteValuationRing B), letI := hDVR
      IsDiscreteValuationRing.addVal B (algebraMap R B π) = 2 ∧
        ∀ W : ValuationSubring L,
          W.comap (algebraMap K L) = valuationSubringOfFractionRing R K ↔
            W = valuationSubringOfFractionRing B L

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The localization at the chosen vertical prime has a unique prolongation in
the quadratic example, and the original uniformizer has value two there. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic_prolongation
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A) (hQ : Q.asIdeal.height = 1),
      (x : ℂ) = Complex.exp 1 - 1 ∧ x ∈ Q.asIdeal ∧ x ≠ 0 ∧
      let R := Localization.AtPrime Q.asIdeal
      let F := FractionRing A
      letI : Algebra R F := fractionFieldAlgebraAtPrime Q.asIdeal
      letI : IsScalarTower (↥A) R F := IsScalarTower.of_algebraMap_eq fun a =>
        (IsLocalization.lift_eq (M := Q.asIdeal.primeCompl) _ a).symm
      letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.asIdeal.primeCompl R F
      letI : IsDiscreteValuationRing R := h.isDVR_at_height_one Q.asIdeal hQ
      HasQuadraticUniformizerProlongation (K := F) (algebraMap A R x) := by
  obtain ⟨x, Q, hQ, hx, hπ, hg, _⟩ := h.exists_exp_one_sub_one_quadratic_extension
  let R := Localization.AtPrime Q.asIdeal
  letI : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime Q.asIdeal))
  let F := FractionRing A
  let π := algebraMap A R x
  letI : Algebra R F := fractionFieldAlgebraAtPrime Q.asIdeal
  letI : IsScalarTower (↥A) R F := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (M := Q.asIdeal.primeCompl) _ a).symm
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.asIdeal.primeCompl R F
  letI : IsDiscreteValuationRing R := h.isDVR_at_height_one Q.asIdeal hQ
  have hxQ : x ∈ Q.asIdeal := by
    by_contra hn
    exact hπ.not_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff R Q.asIdeal x).mpr hn)
  have hx₀ : x ≠ 0 := fun hzero => hπ.ne_zero (by rw [hzero, map_zero])
  have hmap : algebraMap R F π = algebraMap A F x := (IsScalarTower.algebraMap_apply (↥A) R F x).symm
  have hf : Irreducible (((X : R[X]) ^ 2 - C π).map (algebraMap R F)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hmap]
    exact hg
  letI : Fact (Irreducible (((X : R[X]) ^ 2 - C π).map (algebraMap R F))) := ⟨hf⟩
  refine ⟨x, Q, hQ, hx, hxQ, hx₀, hf, ?_⟩
  exact valuationProlongation_adjoinRoot_uniformizer_radical π hπ 2 (by decide)

/-- A quadratic root in a specified field realizes the vertical DVR model. -/
def HasQuadraticUniformizerProlongationOver {R K L : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] (π : R) (θ : L) : Prop :=
  let f : R[X] := X ^ 2 - C π
  let g := f.map (algebraMap R K)
  ∃ (hg : Irreducible g), letI : Fact (Irreducible g) := ⟨hg⟩
    let B := AdjoinRoot f
    let j : B →ₐ[R] AdjoinRoot g := adjoinRootGenericMap f
    letI : Algebra B (AdjoinRoot g) := j.toRingHom.toAlgebra
    letI : IsDomain B := Function.Injective.isDomain j
      (adjoinRootGenericMap_injective f (monic_X_pow_sub_C _ (by decide)))
    letI : IsFractionRing B (AdjoinRoot g) :=
      isFractionRing_adjoinRootGenericMap f (monic_X_pow_sub_C _ (by decide))
    ∃ (e : AdjoinRoot g ≃ₐ[K] L) (hDVR : IsDiscreteValuationRing B), letI := hDVR
      e (AdjoinRoot.root g) = θ ∧ IsDiscreteValuationRing.addVal B (algebraMap R B π) = 2 ∧
        ∀ W : ValuationSubring L, W.comap (algebraMap K L) = valuationSubringOfFractionRing R K ↔
          W = (valuationSubringOfFractionRing B (AdjoinRoot g)).comap e.symm.toRingEquiv.toRingHom

set_option maxHeartbeats 1000000 in
theorem HasQuadraticUniformizerProlongation.in_extension
    {R K L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    {π : R} {θ : L} (h : HasQuadraticUniformizerProlongation (K := K) π)
    (hRank : Module.finrank K L = 2) (hθ : θ ^ 2 = algebraMap K L (algebraMap R K π)) :
    HasQuadraticUniformizerProlongationOver (K := K) π θ := by
  obtain ⟨hg, hDVR, hVal, hUnique⟩ := h
  let f : R[X] := X ^ 2 - C π
  let g := f.map (algebraMap R K)
  letI : Fact (Irreducible g) := ⟨hg⟩
  let B := AdjoinRoot f
  let j : B →ₐ[R] AdjoinRoot g := adjoinRootGenericMap f
  letI : Algebra B (AdjoinRoot g) := j.toRingHom.toAlgebra
  letI : IsDomain B := Function.Injective.isDomain j
    (adjoinRootGenericMap_injective f (monic_X_pow_sub_C _ (by decide)))
  letI : IsFractionRing B (AdjoinRoot g) :=
    isFractionRing_adjoinRootGenericMap f (monic_X_pow_sub_C _ (by decide))
  letI : IsDiscreteValuationRing B := hDVR
  have heq : g = X ^ 2 - C (algebraMap R K π) := by
    simp only [g, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hEval : aeval θ g = 0 := by
    rw [heq]
    simp only [map_sub, map_pow, aeval_X, aeval_C, hθ, sub_self]
  let l := AdjoinRoot.liftHom g θ hEval
  have hMonic : g.Monic := (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)).map _
  have hRank' : Module.finrank K (AdjoinRoot g) = 2 := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hMonic).basis, Fintype.card_fin]
    change g.natDegree = 2
    rw [heq, Polynomial.natDegree_X_pow_sub_C]
  letI : Module.Finite K (AdjoinRoot g) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hMonic).basis
  letI : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hRank.symm ▸ (by decide : 0 < (2 : ℕ)))
  let e : AdjoinRoot g ≃ₐ[K] L := AlgEquiv.ofBijective l
    ⟨l.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := l.toLinearMap) (hRank'.trans hRank.symm)).mp l.injective⟩
  refine ⟨hg, e, hDVR, AdjoinRoot.liftHom_root g hEval, hVal, ?_⟩
  intro W
  have he : e.toRingEquiv.toRingHom.comp (algebraMap K (AdjoinRoot g)) = algebraMap K L :=
    RingHom.ext fun a => e.commutes a
  have hrw := (hUnique (W.comap e.toRingEquiv.toRingHom))
  rw [ValuationSubring.comap_comap, he] at hrw
  constructor
  · intro hw
    rw [← hrw.mp hw, ValuationSubring.comap_comap]
    exact ValuationSubring.ext _ _ fun a => by
      change a ∈ W ↔ e (e.symm a) ∈ W
      rw [e.apply_symm_apply]
  · intro hw
    apply hrw.mpr
    rw [hw, ValuationSubring.comap_comap]
    exact ValuationSubring.ext _ _ fun a => by
      change e.symm (e a) ∈ valuationSubringOfFractionRing B (AdjoinRoot g) ↔ a ∈ _
      rw [e.symm_apply_apply]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The vertical DVR condition at a specified height-one prime of a value ring. -/
def HasQuadraticUniformizerProlongationAt
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB)
    {L : Type} [Field L] [Algebra (FractionRing A) L]
    (x : A) (Q : PrimeSpectrum A) (hQ : Q.asIdeal.height = 1) (θ : L) : Prop :=
  let R := Localization.AtPrime Q.asIdeal
  let F := FractionRing A
  letI : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime Q.asIdeal))
  letI : Algebra A R := inferInstanceAs (Algebra (↥A) (Localization.AtPrime Q.asIdeal))
  letI : Algebra A F := inferInstanceAs (Algebra (↥A) (FractionRing A))
  letI : Algebra R F := fractionFieldAlgebraAtPrime Q.asIdeal
  letI : IsScalarTower (↥A) R F := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (M := Q.asIdeal.primeCompl) _ a).symm
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.asIdeal.primeCompl R F
  letI : IsDiscreteValuationRing R := h.isDVR_at_height_one Q.asIdeal hQ
  HasQuadraticUniformizerProlongationOver (R := R) (K := F) (algebraMap A R x) θ

set_option maxHeartbeats 1150000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- The same quadratic extension is unramified at every horizontal prime and
has a unique prolongation of index two at the chosen vertical prime. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic_example
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} [Countable A] (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A) (hQ : Q.asIdeal.height = 1),
      (x : ℂ) = Complex.exp 1 - 1 ∧ x ∈ Q.asIdeal ∧ x ≠ 0 ∧
      let F := FractionRing A
      ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra A L) (_ : IsScalarTower A F L)
        (θ : L), Module.finrank F L = 2 ∧ θ ^ 2 = algebraMap A L x ∧
        (∀ (q : Ideal (integralClosure A L)) [q.IsPrime],
          (∀ b : exponentialAlgebra, b ≠ 0 → Subalgebra.inclusion hB b ∉ q.under A) →
          Algebra.IsUnramifiedAt A q) ∧
        HasQuadraticUniformizerProlongationAt h x Q hQ θ := by
  obtain ⟨x, Q, hQ, hx, hxQ, hx₀, hv⟩ := h.exists_exp_one_sub_one_quadratic_prolongation
  obtain ⟨y, hy, L, hL, hFL, hAL, hTower, θ, hRank, hθ, hUnram⟩ :=
    h.exists_exp_one_sub_one_quadratic_horizontal
  have hyx : y = x := Subtype.ext (hy.trans hx.symm)
  subst y
  let R := Localization.AtPrime Q.asIdeal
  let F := FractionRing A
  letI : Algebra R F := fractionFieldAlgebraAtPrime Q.asIdeal
  letI : IsScalarTower (↥A) R F := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (M := Q.asIdeal.primeCompl) _ a).symm
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.asIdeal.primeCompl R F
  letI : IsDiscreteValuationRing R := h.isDVR_at_height_one Q.asIdeal hQ
  letI : Field L := hL
  letI : Algebra F L := hFL
  letI : Algebra A L := hAL
  letI : IsScalarTower A F L := hTower
  have eθ : θ ^ 2 = algebraMap F L (algebraMap R F (algebraMap A R x)) :=
    (hθ.trans (IsScalarTower.algebraMap_apply (↥A) F L x)).trans
      (congrArg (algebraMap F L) (IsScalarTower.algebraMap_apply (↥A) R F x))
  refine ⟨x, Q, hQ, hx, hxQ, hx₀, L, hL, hFL, hAL, hTower, θ, hRank, hθ, hUnram, ?_⟩
  change HasQuadraticUniformizerProlongationOver (R := R) (K := F) (algebraMap A R x) θ
  exact HasQuadraticUniformizerProlongation.in_extension (R := R) (K := F) (L := L) hv hRank eθ

end

end EValuesFactorization
