import EValuesFactorization.AffineBigCellFactorial
import EValuesFactorization.BoundaryLocalEquations
import EValuesFactorization.OrbitCurveLocalRing

/-! Generic rank-one curves give prime equations for the codimension-one big-cell boundary. -/

namespace EValuesFactorization

noncomputable section

open Function IsLocalRing
open scoped Polynomial

variable {H D I : Type*} [CommRing H] [IsDomain H] [IsNoetherianRing H] [IsIntegrallyClosed H]
  [CommRing D] [IsDomain D] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2700000 in
/-- A set of generic boundary curves with the Kronecker order matrix gives
a prime global equation for every boundary prime with discrete valuation
local ring. The order test is made in the target local ring at the polynomial
parameter and descends through the injective local map. -/
theorem exists_prime_equation_of_boundaryCurves
    (P : I → Ideal H) (hPrime : ∀ i, (P i).IsPrime) (b : H) (hb : b ≠ 0)
    (hRad : (Ideal.span ({b} : Set H)).radical = ⨅ i, P i)
    (f : I → H →+* D[X]) (hf : ∀ i, Injective (f i))
    (hCenter : ∀ i x, x ∈ P i ↔ (f i x).coeff 0 = 0)
    (a : H) (m : ℕ) (hChartUnit : IsUnit (algebraMap H (Localization.Away b) a))
    (i : I) (c : I → Dˣ)
    (hOrder : ∀ j, f j a = Polynomial.C (c j : D) * Polynomial.X ^ (if i = j then 1 else 0) *
      f j b ^ m) :
    letI : (P i).IsPrime := hPrime i
    IsDiscreteValuationRing (Localization.AtPrime (P i)) →
    ∃ e : H, a = b ^ m * e ∧ Prime e ∧ Ideal.span ({e} : Set H) = P i := by
  letI : (P i).IsPrime := hPrime i
  change IsDiscreteValuationRing (Localization.AtPrime (P i)) →
    ∃ e : H, a = b ^ m * e ∧ Prime e ∧ Ideal.span ({e} : Set H) = P i
  intro hDVR
  letI := hDVR
  let J := Ideal.span ({Polynomial.X} : Set D[X])
  letI : J.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let T := Localization.AtPrime J
  let v := algebraMap D[X] T
  have hMax : Ideal.span ({v Polynomial.X} : Set T) = maximalIdeal T := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := J)]
    change _ = Ideal.map v (Ideal.span ({Polynomial.X} : Set D[X]))
    rw [Ideal.map_span, Set.image_singleton]
  have hA : a ≠ 0 := by
    letI : IsDomain (Localization.Away b) := away_isDomain hb
    intro ha
    rw [ha, map_zero] at hChartUnit
    exact not_isUnit_zero hChartUnit
  have hCurve (j : I) :
      letI : (P j).IsPrime := hPrime j
      IsDiscreteValuationRing (Localization.AtPrime (P j)) →
      ∃ (e : Localization.AtPrime (P j)),
        algebraMap H (Localization.AtPrime (P j)) a = algebraMap H (Localization.AtPrime (P j)) (b ^ m) * e ∧
        (i = j → Ideal.span ({e} : Set (Localization.AtPrime (P j))) = maximalIdeal (Localization.AtPrime (P j))) ∧
        (i ≠ j → IsUnit e) := by
    letI : (P j).IsPrime := hPrime j
    change IsDiscreteValuationRing (Localization.AtPrime (P j)) →
      ∃ e : Localization.AtPrime (P j),
        algebraMap H (Localization.AtPrime (P j)) a =
          algebraMap H (Localization.AtPrime (P j)) (b ^ m) * e ∧
        (i = j → Ideal.span ({e} : Set (Localization.AtPrime (P j))) = maximalIdeal (Localization.AtPrime (P j))) ∧
        (i ≠ j → IsUnit e)
    intro hDVRj
    letI := hDVRj
    let S := Localization.AtPrime (P j)
    let g := algebraMap H S
    obtain ⟨F, hF, hLocal, hMap⟩ := exists_injective_localRingHom_of_polynomialParametricPrime
      (P j) (f j) (hf j) (hCenter j)
    letI : IsLocalHom F := hLocal
    let u := v (Polynomial.C (c j : D))
    have hu : IsUnit u := ((c j).isUnit.map Polynomial.C).map v
    let t := u * v Polynomial.X ^ (if i = j then 1 else 0)
    have hEq : F (g a) = F (g (b ^ m)) * t := by
      have hFa : F (g a) = v (f j a) := hMap a
      have hFb : F (g (b ^ m)) = v (f j (b ^ m)) := hMap (b ^ m)
      rw [hFa, hFb, hOrder j]
      simp only [map_mul, map_pow]
      change u * v Polynomial.X ^ (if i = j then 1 else 0) * v (f j b) ^ m =
        v (f j b) ^ m * (u * v Polynomial.X ^ (if i = j then 1 else 0))
      ac_rfl
    have hb' : g (b ^ m) ≠ 0 := by
      exact fun he => (pow_ne_zero m hb)
        ((IsLocalization.injective S (P j).primeCompl_le_nonZeroDivisors) (he.trans (map_zero g).symm))
    obtain ⟨e, he, ht⟩ := exists_local_equation_of_curve F hF hb' hEq
    refine ⟨e, he, ?_, ?_⟩
    · intro hij
      apply span_singleton_eq_maximalIdeal_of_localRingHom F hF
      rw [ht, show t = u * v Polynomial.X by simp only [t, if_pos hij, pow_one],
        Ideal.span_singleton_mul_left_unit hu, hMax]
    · intro hij
      have hU : IsUnit (F e) := by
        rw [ht, show t = u by simp only [t, if_neg hij, pow_zero, mul_one]]
        exact hu
      exact IsLocalHom.map_nonunit (f := F) e hU
  have hBelow (Q : Ideal H) [Q.IsPrime] (hQ : IsDiscreteValuationRing (Localization.AtPrime Q))
      (hbQ : b ∈ Q) : ∃ j, P j = Q := by
    letI := hQ
    have hRadLe : (Ideal.span ({b} : Set H)).radical ≤ Q :=
      (‹Q.IsPrime›.radical_le_iff).mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbQ))
    have hInf : (Finset.univ : Finset I).inf P ≤ Q := by
      rwa [Finset.inf_univ_eq_iInf, ← hRad]
    obtain ⟨j, _, hj⟩ := ‹Q.IsPrime›.inf_le'.mp hInf
    have hbP : b ∈ P j := (iInf_le P j) (hRad ▸ Ideal.le_radical (Ideal.subset_span (by simp)))
    letI : (P j).IsPrime := hPrime j
    have hNonzero : P j ≠ ⊥ := fun h => hb (Ideal.mem_bot.mp (h ▸ hbP))
    exact ⟨j, eq_of_nonzero_prime_below_discreteValuationLocalization (P j) Q hNonzero hj⟩
  have hOutside (Q : Ideal H) [Q.IsPrime] (h : b ∉ Q) :
      IsUnit (algebraMap H (Localization.AtPrime Q) a) ∧ IsUnit (algebraMap H (Localization.AtPrime Q) (b ^ m)) := by
    let g := algebraMap H (Localization.AtPrime Q)
    have hbU : IsUnit (g b) := (IsLocalization.AtPrime.isUnit_to_map_iff _ Q b).mpr h
    let F : Localization.Away b →+* Localization.AtPrime Q := IsLocalization.Away.lift b hbU
    have haU := hChartUnit.map F
    rw [IsLocalization.Away.lift_eq] at haU
    exact ⟨haU, by rw [map_pow]; exact hbU.pow m⟩
  have hUnique (Q : Ideal H) [Q.IsPrime] (e e' : Localization.AtPrime Q)
      (he : algebraMap H (Localization.AtPrime Q) a = algebraMap H (Localization.AtPrime Q) (b ^ m) * e)
      (he' : algebraMap H (Localization.AtPrime Q) a = algebraMap H (Localization.AtPrime Q) (b ^ m) * e') :
      e = e' := by
    apply mul_left_cancel₀ _ (he.symm.trans he')
    exact fun h => (pow_ne_zero m hb)
      ((IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors) (h.trans (map_zero _).symm))
  apply exists_prime_equation_of_local_divisibility (P i) a (b ^ m) hA (pow_ne_zero _ hb)
  · intro Q hQ hQdvr
    by_cases h : b ∈ Q
    · obtain ⟨j, hj⟩ := hBelow Q hQdvr h
      subst Q
      obtain ⟨e, he, _, _⟩ := hCurve j hQdvr
      exact ⟨e, he⟩
    · exact (hOutside Q h).2.dvd
  · intro e he
    obtain ⟨e', he', h, _⟩ := hCurve i hDVR
    rw [hUnique (P i) e e' he he']
    exact h rfl
  · intro Q hQ hQdvr hn e he
    by_cases h : b ∈ Q
    · obtain ⟨j, hj⟩ := hBelow Q hQdvr h
      have hij : i ≠ j := by
        rintro rfl
        exact hn hj.symm
      subst Q
      obtain ⟨e', he', _, hu⟩ := hCurve j hQdvr
      rw [hUnique (P j) e e' he he']
      exact hu hij
    · have haU := (hOutside Q h).1
      rw [he] at haU
      exact isUnit_of_mul_isUnit_right haU

end

end EValuesFactorization
