import WideE.Punctured
import WideE.Taylor
import Stage16PuncturedEntireLocalization
import ActualRamifiedTaylor

/-! The actual Laurent E-functions embed in the formal Laurent and ramified
germ fields. The construction uses the existing realization of entire
functions and localization at denominators nonvanishing on the punctured plane. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit LaurentPolynomial

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra k₀
local notation "M₀" => stage16_puncturedDenominators k₀
local notation "L₀" => Stage16EntireLocalization k₀ M₀

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

private def wideEntireRepresentative {f : ℂ → ℂ} (hf : IsWideEFunction f) : A₀ :=
  ⟨⟨f, hf.differentiable⟩, (mem_subfieldEntireFunctionAlgebra _ _).mpr fun n => by
    obtain ⟨a, hd, hs, _⟩ := hf
    exact hs.algebraic_coefficient hd n⟩

private def unitsToNonzero (z : ℂˣ) : Stage16PuncturedPlane := ⟨z, z.ne_zero⟩

private def pointwiseUnitsRestriction : (Stage16PuncturedPlane → ℂ) →ₐ[k₀] PuncturedFunction where
  toFun f z := f (unitsToNonzero z)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def arithmeticPuncturedEvaluation : L₀ →ₐ[k₀] PuncturedFunction :=
  pointwiseUnitsRestriction.comp (stage16_localizedPuncturedAlgHom k₀ M₀ le_rfl)

private theorem arithmeticPuncturedEvaluation_injective :
    Function.Injective arithmeticPuncturedEvaluation := by
  intro f g h
  apply stage16_localizedPuncturedAlgHom_injective k₀ M₀ le_rfl
  funext z
  exact congrFun h (Units.mk0 z.val z.property)

private theorem widePunctured_mem_arithmeticRange (u : WidePunctured) :
    u.val ∈ arithmeticPuncturedEvaluation.range := by
  obtain ⟨f, hf, n, hu⟩ := u.property
  let t : M₀ := ⟨subfieldEntireCoordinate k₀, stage16_coordinate_mem_denominators k₀⟩
  refine ⟨IsLocalization.mk' L₀ (wideEntireRepresentative hf) (t ^ n), ?_⟩
  funext z
  change stage16_localizedPuncturedAlgHom k₀ M₀ le_rfl
    (IsLocalization.mk' L₀ (wideEntireRepresentative hf) (t ^ n)) (unitsToNonzero z) = u.val z
  rw [stage16_localizedPunctured_mk', hu z]
  rfl

private def widePuncturedAsFraction : WidePunctured →ₐ[k₀] L₀ :=
  (AlgEquiv.ofInjective _ arithmeticPuncturedEvaluation_injective).symm.toAlgHom.comp
    (widePuncturedAlgebra.val.codRestrict _ widePunctured_mem_arithmeticRange)

private theorem arithmeticPuncturedEvaluation_widePuncturedAsFraction (u : WidePunctured) :
    arithmeticPuncturedEvaluation (widePuncturedAsFraction u) = u.val :=
  congrArg Subtype.val ((AlgEquiv.ofInjective _ arithmeticPuncturedEvaluation_injective).apply_symm_apply
    ⟨u.val, widePunctured_mem_arithmeticRange u⟩)

private theorem widePuncturedAsFraction_injective : Function.Injective widePuncturedAsFraction := by
  intro u v huv
  apply Subtype.ext
  simpa only [arithmeticPuncturedEvaluation_widePuncturedAsFraction] using
    congrArg arithmeticPuncturedEvaluation huv

private theorem widePuncturedAsFraction_restrictWide {f : ℂ → ℂ} (hf : IsWideEFunction f) :
    widePuncturedAsFraction (restrictWide hf) = algebraMap A₀ L₀ (wideEntireRepresentative hf) := by
  apply arithmeticPuncturedEvaluation_injective
  rw [arithmeticPuncturedEvaluation_widePuncturedAsFraction]
  funext z
  change f z = stage16_localizedPuncturedAlgHom k₀ M₀ le_rfl
    (algebraMap A₀ L₀ (wideEntireRepresentative hf)) (unitsToNonzero z)
  rw [stage16_localizedPunctured_algebraMap]
  rfl

/-- Embeds a Laurent E-function as its formal Laurent series at zero. -/
def wideLaurentTaylor : WidePunctured →ₐ[k₀] LaurentSeries k₀ :=
  (stage16_localizedLaurentAlgHom k₀ M₀ le_rfl).comp widePuncturedAsFraction

theorem wideLaurentTaylor_injective : Function.Injective wideLaurentTaylor :=
  (stage16_localizedLaurentAlgHom_injective k₀ M₀ le_rfl).comp widePuncturedAsFraction_injective

/-- The Laurent realization of an entire E-function is its literal factorial Taylor series. -/
theorem wideLaurentTaylor_restrictWide_factorial {f : ℂ → ℂ} (hf : IsWideEFunction f)
    {a : ℕ → WideE.AlgebraicComplex} (ha : HasFactorialExpansion f a) :
    wideLaurentTaylor (restrictWide hf) =
      HahnSeries.ofPowerSeries ℤ WideE.AlgebraicComplex
        (PowerSeries.mk fun n => a n / (n.factorial : WideE.AlgebraicComplex)) := by
  change stage16_localizedLaurentAlgHom k₀ M₀ le_rfl
    (widePuncturedAsFraction (restrictWide hf)) = _
  rw [widePuncturedAsFraction_restrictWide, stage16_localizedLaurent_algebraMap,
    stage14_subfieldEntireLaurentAlgHom_apply]
  have h : wideEntireRepresentative hf = taylorRealization f hf.differentiable ha :=
    Subtype.ext (Subtype.ext rfl)
  rw [h]
  congr 1
  ext n
  rw [PowerSeries.coeff_mk]
  exact congrArg ((↑) : WideE.AlgebraicComplex → ℂ) (taylorRealization_coeff hf.differentiable ha n)

@[simp] theorem wideLaurentTaylor_C (c : k₀) :
    wideLaurentTaylor (puncturedLaurentEmbedding (C c)) = HahnSeries.C c := by
  have h : puncturedLaurentEmbedding (C c) = algebraMap WideE.AlgebraicComplex WidePunctured c :=
    puncturedLaurentEmbedding.commutes c
  rw [h]
  exact (wideLaurentTaylor.commutes c).trans (LaurentSeries.algebraMap_apply k₀ c)

@[simp] theorem wideLaurentTaylor_coordinate :
    wideLaurentTaylor (puncturedLaurentEmbedding (T 1)) = HahnSeries.single (1 : ℤ) (1 : k₀) := by
  rw [puncturedLaurentEmbedding_coordinate]
  change stage16_localizedLaurentAlgHom k₀ M₀ le_rfl
    (widePuncturedAsFraction (restrictWide isWideEFunction_coordinate)) = _
  rw [widePuncturedAsFraction_restrictWide, stage16_localizedLaurent_algebraMap]
  exact stage17_entireLaurent_coordinate k₀

private def laurentConstantAlgHom : LaurentSeries k₀ →ₐ[k₀] RatFunc (LaurentSeries k₀) :=
  { RatFunc.C with
    commutes' := fun c => by
      rw [RatFunc.algebraMap_apply, map_one, div_one]
      rfl }

/-- Embeds the punctured function ring after the substitution z = u^q. -/
def wideRamifiedTaylor (q : ℕ) (hq : q ≠ 0) : WidePunctured →ₐ[k₀] RatFunc (LaurentSeries k₀) :=
  laurentConstantAlgHom.comp ((stage38_laurentRamification q hq).comp wideLaurentTaylor)

theorem wideRamifiedTaylor_injective (q : ℕ) (hq : q ≠ 0) :
    Function.Injective (wideRamifiedTaylor q hq) :=
  (RatFunc.C : LaurentSeries k₀ →+* RatFunc (LaurentSeries k₀)).injective.comp
    ((stage38_laurentRamification_injective q hq).comp wideLaurentTaylor_injective)

@[simp] theorem wideRamifiedTaylor_restrictWide (q : ℕ) (hq : q ≠ 0)
    {f : ℂ → ℂ} (hf : IsWideEFunction f) :
    wideRamifiedTaylor q hq (restrictWide hf) =
      stage17_ramifiedEntireFormalAlgHom k₀ q hq (wideEntireRepresentative hf) := by
  change RatFunc.C (stage38_laurentRamification q hq
    (stage16_localizedLaurentAlgHom k₀ M₀ le_rfl (widePuncturedAsFraction (restrictWide hf)))) = _
  rw [widePuncturedAsFraction_restrictWide, stage16_localizedLaurent_algebraMap,
    ← actual_entireLaurent_powerPullback]
  rfl

/-- The embedding on actual scalar Laurent polynomials uses the same ramified
coordinate as the formal relative Picard–Vessiot base. -/
theorem wideRamifiedTaylor_laurent (q : ℕ) (hq : q ≠ 0) (p : LaurentPolynomial k₀) :
    wideRamifiedTaylor q hq (puncturedLaurentEmbedding p) = stage17_laurentAmbientPullback k₀ q p := by
  let f : LaurentPolynomial k₀ →+* RatFunc (LaurentSeries k₀) :=
    (wideRamifiedTaylor q hq).toRingHom.comp puncturedLaurentEmbedding.toRingHom
  let g : LaurentPolynomial k₀ →+* RatFunc (LaurentSeries k₀) := stage17_laurentAmbientPullback k₀ q
  have hC (c : k₀) : f (C c) = g (C c) := by
    have hp : puncturedLaurentEmbedding (C c) = algebraMap WideE.AlgebraicComplex WidePunctured c :=
      puncturedLaurentEmbedding.commutes c
    change wideRamifiedTaylor q hq (puncturedLaurentEmbedding (C c)) =
      stage17_laurentAmbientPullback k₀ q (C c)
    rw [hp, stage17_laurentAmbientPullback_C]
    exact (wideRamifiedTaylor q hq).commutes c
  have h1 : f (T 1) = g (T 1) := by
    change wideRamifiedTaylor q hq (puncturedLaurentEmbedding (T 1)) =
      stage17_laurentAmbientPullback k₀ q (T 1)
    rw [puncturedLaurentEmbedding_coordinate, wideRamifiedTaylor_restrictWide,
      stage17_laurentAmbientPullback_coordinate k₀ q hq]
    rfl
  have hnat (n : ℕ) : f (T (n : ℤ)) = g (T (n : ℤ)) := by
    rw [← (show (T 1 : LaurentPolynomial k₀) ^ n = T (n : ℤ) by simp [T_pow]),
      map_pow, map_pow, h1]
  have hT (n : ℤ) : f (T n) = g (T n) := by
    match n with
    | .ofNat j => exact hnat j
    | .negSucc j =>
      have hneg : Int.negSucc j = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hneg]
      let m : ℤ := ((j + 1 : ℕ) : ℤ)
      have hm : f (T m) = g (T m) := hnat (j + 1)
      apply mul_right_cancel₀ ((isUnit_T (R := k₀) m).map f).ne_zero
      change f (T (-m)) * f (T m) = g (T (-m)) * f (T m)
      calc
        f (T (-m)) * f (T m) = 1 := by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
        _ = g (T (-m)) * f (T m) := by rw [hm, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  change f p = g p
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T n c =>
    exact (f.map_mul _ _).trans ((congrArg₂ (· * ·) (hC c) (hT n)).trans (g.map_mul _ _).symm)

end

end EValuesFactorization
