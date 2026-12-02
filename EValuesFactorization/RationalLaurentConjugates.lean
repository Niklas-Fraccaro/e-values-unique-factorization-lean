import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The intersection of conjugate Laurent subrings of a rational function field. -/

namespace EValuesFactorization

noncomputable section

open Function Polynomial
open scoped LaurentPolynomial

variable {H : Type*} [Field H]

local notation "L" => H[T;T⁻¹]
local notation "P" => H[X]
local notation "F" => RatFunc H
local notation "ι" => algebraMap P F

private def rationalCoordinateUnit : Fˣ :=
  Units.mk0 (ι (X : P)) (RatFunc.algebraMap_ne_zero X_ne_zero)

private def rationalLaurentEval : L →+* F :=
  LaurentPolynomial.eval₂ (algebraMap H F) rationalCoordinateUnit

local instance rationalLaurentAlgebra : Algebra L F := rationalLaurentEval.toAlgebra

private theorem rationalLaurentEval_toLaurent (p : P) :
    rationalLaurentEval (toLaurent p) = ι p := by
  have h : Polynomial.eval₂RingHom (algebraMap H F) (ι (X : P)) =
      (IsScalarTower.toAlgHom H P F).toRingHom :=
    congrArg AlgHom.toRingHom (show Polynomial.aeval (ι (X : P)) =
      IsScalarTower.toAlgHom H P F by ext; simp)
  rw [rationalLaurentEval, LaurentPolynomial.eval₂_toLaurent]
  exact DFunLike.congr_fun h p

local instance rationalPolynomialLaurentTower : IsScalarTower P L F :=
  IsScalarTower.of_algebraMap_eq fun p => (rationalLaurentEval_toLaurent p).symm

local instance rationalBaseLaurentTower : IsScalarTower H L F :=
  IsScalarTower.of_algebraMap_eq fun c => (LaurentPolynomial.eval₂_C
    (algebraMap H F) rationalCoordinateUnit c).symm

local instance rationalFractionOfLaurent : IsFractionRing L F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (X : P)) L F

/-- The Laurent polynomials inside the rational function field in one variable. -/
def rationalLaurentSubring (H : Type*) [Field H] : Subring (RatFunc H) :=
  (algebraMap (LaurentPolynomial H) (RatFunc H)).range

theorem algebraMap_mem_rationalLaurentSubring (a : H) :
    algebraMap H F a ∈ rationalLaurentSubring H :=
  ⟨LaurentPolynomial.C a, LaurentPolynomial.eval₂_C _ _ _⟩

theorem rationalCoordinate_mem_rationalLaurentSubring :
    ι (X : P) ∈ rationalLaurentSubring H := by
  refine ⟨LaurentPolynomial.T 1, ?_⟩
  change LaurentPolynomial.eval₂ (algebraMap H F) (rationalCoordinateUnit (H := H))
    (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one]
  rfl

theorem rationalCoordinate_inv_mem_rationalLaurentSubring :
    (ι (X : P))⁻¹ ∈ rationalLaurentSubring H := by
  refine ⟨LaurentPolynomial.T (-1), ?_⟩
  change LaurentPolynomial.eval₂ (algebraMap H F) (rationalCoordinateUnit (H := H))
    (LaurentPolynomial.T (-1)) = _
  simp [rationalCoordinateUnit]

/-- Inverting the rational coordinate preserves its Laurent subring. -/
def rationalCoordinateInversion : F ≃ₐ[H] F :=
  IsFractionRing.algEquivOfAlgEquiv (LaurentPolynomial.invert (R := H))

/-- Translation by one of the rational coordinate. -/
def rationalCoordinateTranslation : F ≃ₐ[H] F :=
  IsFractionRing.algEquivOfAlgEquiv (algEquivAevalXAddC (1 : H))

private theorem rationalCoordinateTranslation_symm_X :
    rationalCoordinateTranslation.symm (ι (X : P)) = ι (X - 1) := by
  rw [rationalCoordinateTranslation, IsFractionRing.algEquivOfAlgEquiv_symm,
    IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [algEquivAevalXAddC, sub_eq_add_neg]

private theorem rationalLaurentFraction {a : F} (ha : a ∈ Set.range (algebraMap L F)) :
    ∃ (n : ℕ) (p : P), a = ι p / ι ((X : P) ^ n) := by
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨n, p, (eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero))).mpr ?_⟩
  have hm := congrArg (rationalLaurentEval : L → F) hp
  rw [rationalLaurentEval_toLaurent, map_mul, rationalLaurentEval,
    LaurentPolynomial.eval₂_T_n] at hm
  rw [map_pow]
  exact hm.symm

private theorem rationalLaurent_and_translate_polynomial (a : F)
    (ha : a ∈ Set.range (algebraMap L F))
    (ht : rationalCoordinateTranslation a ∈ Set.range (algebraMap L F)) :
    ∃ p : P, ι p = a := by
  obtain ⟨n, p, hp⟩ := rationalLaurentFraction ha
  obtain ⟨m, q, hq⟩ := rationalLaurentFraction ht
  have hX : (X : P) - 1 ≠ 0 := by
    simpa using (X_sub_C_ne_zero (1 : H))
  have hqn : a = ι ((algEquivAevalXAddC (1 : H)).symm q) / ι ((X - 1 : P) ^ m) := by
    have h := congrArg (rationalCoordinateTranslation (H := H)).symm hq
    rw [AlgEquiv.symm_apply_apply, map_div₀, map_pow, map_pow,
      rationalCoordinateTranslation_symm_X, ← map_pow] at h
    rw [rationalCoordinateTranslation, IsFractionRing.algEquivOfAlgEquiv_symm,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap] at h
    exact h
  have hcop : IsCoprime (X : P) (X - 1) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub
      (a := (0 : H)) (b := 1) (by simp))
  have hd : IsUnit a.denom := (hcop.pow (m := n) (n := m)).isUnit_of_dvd'
    ((RatFunc.denom_dvd (pow_ne_zero n (X_ne_zero : (X : P) ≠ 0))).mpr ⟨p, hp⟩)
    ((RatFunc.denom_dvd (pow_ne_zero m hX)).mpr ⟨_, hqn⟩)
  obtain ⟨r, hr⟩ := (RatFunc.denom_dvd (q := (1 : P)) one_ne_zero).mp hd.dvd
  exact ⟨r, by simpa using hr.symm⟩

/-- A rational function belonging to every conjugate of the Laurent subring is constant.
Translation eliminates the negative powers and inversion eliminates the positive powers. -/
theorem rationalLaurent_conjugates_eq_constants (a : F)
    (ha : ∀ σ : F ≃ₐ[H] F, σ a ∈ rationalLaurentSubring H) :
    a ∈ Set.range (algebraMap H F) := by
  obtain ⟨p, hp⟩ := rationalLaurent_and_translate_polynomial a
    (ha (AlgEquiv.refl : F ≃ₐ[H] F)) (ha rationalCoordinateTranslation)
  obtain ⟨q, hq⟩ := rationalLaurent_and_translate_polynomial (rationalCoordinateInversion a)
    (ha rationalCoordinateInversion) (ha (rationalCoordinateInversion.trans rationalCoordinateTranslation))
  have hpoly : toLaurent q = LaurentPolynomial.invert (toLaurent p) := by
    apply (IsFractionRing.injective L F)
    change rationalLaurentEval (toLaurent q) = algebraMap L F (LaurentPolynomial.invert (toLaurent p))
    rw [rationalLaurentEval_toLaurent, hq, ← hp, ← rationalLaurentEval_toLaurent p]
    exact IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _
  have hp0 (n : ℕ) (hn : n ≠ 0) : p.coeff n = 0 := by
    have h := congrArg (fun u : L => u (- (n : ℤ))) hpoly
    change (toLaurent q : L) (- (n : ℤ)) = LaurentPolynomial.invert (toLaurent p) (- (n : ℤ)) at h
    rw [LaurentPolynomial.invert_apply, neg_neg] at h
    change (Finsupp.mapDomain Int.ofNat (Polynomial.toFinsuppIso H q)) (- (n : ℤ)) =
      (Finsupp.mapDomain Int.ofNat (Polynomial.toFinsuppIso H p)) (n : ℤ) at h
    rw [Finsupp.mapDomain_notin_range] at h
    · exact (Finsupp.mapDomain_apply Int.ofNat_injective (Polynomial.toFinsuppIso H p) n).symm.trans h.symm
    · rintro ⟨r, hr⟩
      change (r : ℤ) = - (n : ℤ) at hr
      omega
  refine ⟨p.coeff 0, ?_⟩
  have hC : C (p.coeff 0) = p := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp [coeff_C, hn, hp0 n hn]
  rw [IsScalarTower.algebraMap_apply H P F]
  change ι (C (p.coeff 0)) = a
  rw [hC, hp]

end

end EValuesFactorization
