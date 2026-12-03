import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Localization.Submodule

/-! In a normal noetherian domain, a boundary equation of order one along
a single prime divisor is a prime element. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

set_option maxHeartbeats 1000000 in
/-- Divisibility in a normal noetherian domain can be checked in its
prime localizations which are discrete valuation rings. -/
theorem dvd_of_dvd_in_discreteValuationLocalizations {b a : R} (hb : b ≠ 0)
    (hLocal : ∀ (P : Ideal R) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) →
        algebraMap R (Localization.AtPrime P) b ∣ algebraMap R (Localization.AtPrime P) a) :
    b ∣ a := by
  by_contra hn
  let B := Ideal.span ({b} : Set R)
  let colon (c : R) := B.colon (Ideal.span ({c} : Set R))
  have hColon {c r : R} : r ∈ colon c ↔ b ∣ r * c := by
    rw [show colon c = B.colon (Ideal.span ({c} : Set R)) from rfl, Ideal.mem_colon_singleton]
    exact Ideal.mem_span_singleton
  let W : Set (Ideal R) := { J | colon a ≤ J ∧ ∃ c, ¬ b ∣ c ∧ J = colon c }
  have hW : W.Nonempty := ⟨colon a, le_rfl, a, hn, rfl⟩
  obtain ⟨J, ⟨haJ, c, hc, hJ⟩, hMax⟩ := (inferInstance : WellFoundedGT (Ideal R)).wf.has_min W hW
  have hJ' {r : R} : r ∈ J ↔ b ∣ r * c := by rw [hJ, hColon]
  have hbJ : b ∈ J := hJ'.mpr ⟨c, rfl⟩
  have hProper : J ≠ ⊤ := by
    intro hTop
    have h := hJ'.mp ((Ideal.eq_top_iff_one J).mp hTop)
    exact hc (by simpa only [one_mul] using h)
  letI : J.IsPrime := ⟨hProper, by
    intro x y hxy
    by_cases hx : x ∈ J
    · exact Or.inl hx
    · right
      have hnc : ¬ b ∣ x * c := fun h => hx (hJ'.mpr h)
      have hLe : J ≤ colon (x * c) := by
        intro z hz
        rw [hColon, show z * (x * c) = (z * c) * x by ac_rfl]
        exact dvd_mul_of_dvd_left (hJ'.mp hz) x
      have hmem : colon (x * c) ∈ W := ⟨haJ.trans hLe, x * c, hnc, rfl⟩
      have hEq : J = colon (x * c) := eq_of_le_of_not_lt hLe (hMax _ hmem)
      rw [hEq, hColon, show y * (x * c) = (x * y) * c by ac_rfl]
      exact hJ'.mp hxy⟩
  obtain ⟨r, hr, z, hz, hzJ⟩ : ∃ r ∈ J, ∃ z, b * z = r * c ∧ z ∉ J := by
    by_contra h
    have hFixed {r z : R} (hr : r ∈ J) (hz : b * z = r * c) : z ∈ J := by
      by_contra hz'
      exact h ⟨r, hr, z, hz, hz'⟩
    let F := FractionRing R
    let v : F := algebraMap R F c / algebraMap R F b
    let M := Submodule.map (Algebra.linearMap R F) (J : Submodule R R)
    have hbF : algebraMap R F b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hb
    have hM : M ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨algebraMap R F b, ⟨b, hbJ, rfl⟩, hbF⟩
    have hFG : M.FG := (IsNoetherian.noetherian (J : Submodule R R)).map _
    have hStable : ∀ x ∈ M, v • x ∈ M := by
      rintro x ⟨r, hr, rfl⟩
      obtain ⟨z, hz⟩ := hJ'.mp hr
      refine ⟨z, hFixed hr hz.symm, ?_⟩
      change algebraMap R F z = (algebraMap R F c / algebraMap R F b) * algebraMap R F r
      symm
      rw [← mul_div_right_comm, ← map_mul, mul_comm c r, hz, map_mul,
        mul_comm (algebraMap R F b), mul_div_cancel_right₀ _ hbF]
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (isIntegral_of_smul_mem_submodule M hM hFG v hStable)
    apply hc
    refine ⟨x, IsFractionRing.injective R F ?_⟩
    rw [map_mul, mul_comm, hx]
    exact (div_mul_cancel₀ _ hbF).symm
  let S := Localization.AtPrime J
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing J.primeCompl S inferInstance
  let f := algebraMap R S
  have hInjective : Function.Injective f :=
    IsLocalization.injective S J.primeCompl_le_nonZeroDivisors
  have hzunit : IsUnit (f z) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S J z).mpr hzJ
  have hMaximal : maximalIdeal S = (Ideal.span ({f r} : Set S)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := J)]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
    · intro x hx
      rw [Ideal.mem_comap]
      change f x ∈ Ideal.span ({f r} : Set S)
      rw [Ideal.mem_span_singleton]
      obtain ⟨y, hy⟩ := hJ'.mp hx
      have hCross : z * x = r * y := mul_left_cancel₀ hb (by
        calc
          b * (z * x) = (b * z) * x := by rw [mul_assoc]
          _ = r * (x * c) := by rw [hz]; ac_rfl
          _ = b * (r * y) := by rw [hy]; ac_rfl)
      have hDiv : f r ∣ f z * f x := ⟨f y, by simpa only [map_mul] using congrArg f hCross⟩
      exact (hzunit.dvd_mul_left).mp hDiv
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem f hr))
  have hNonzero : maximalIdeal S ≠ ⊥ := by
    intro hzero
    have hx : f b ∈ maximalIdeal S := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := J)]
      exact Ideal.mem_map_of_mem f hbJ
    exact hb (hInjective ((Ideal.mem_bot.mp (hzero ▸ hx)).trans (map_zero f).symm))
  have hDVR : IsDiscreteValuationRing S := by
    have hField : ¬ IsField S := (IsLocalRing.isField_iff_maximalIdeal_eq.not).mpr hNonzero
    apply ((IsDiscreteValuationRing.TFAE S hField).out 4 0).mp
    rw [hMaximal]
    exact ⟨⟨f r, rfl⟩⟩
  have ha := hLocal J hDVR
  change f b ∣ f a at ha
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span] at ha
  obtain ⟨s, hs, hsa⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl (S := S) B a).mp ha
  exact hs (haJ (hColon.mpr (Ideal.mem_span_singleton.mp hsa)))

/-- In a normal noetherian coordinate ring, an equation whose only
codimension-one zero is a specified prime divisor, with order one there,
generates the divisor's prime ideal. -/
theorem prime_of_single_discreteValuationBoundary {b : R} (hb : b ≠ 0)
    (P : Ideal R) [P.IsPrime]
    (hOrderOne : Ideal.span ({algebraMap R (Localization.AtPrime P) b} :
      Set (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P))
    (hSupport : ∀ (Q : Ideal R) [Q.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime Q) → Q ≠ P → b ∉ Q) : Prime b := by
  have heq : Ideal.span ({b} : Set R) = P := by
    refine le_antisymm ?_ ?_
    · apply Ideal.span_le.mpr
      rw [Set.singleton_subset_iff, ← Localization.AtPrime.comap_maximalIdeal (I := P)]
      exact hOrderOne ▸ Ideal.subset_span (by simp)
    · intro x hx
      apply Ideal.mem_span_singleton.mpr (dvd_of_dvd_in_discreteValuationLocalizations hb ?_)
      intro Q hQ hDVR
      by_cases h : Q = P
      · subst Q
        rw [← Ideal.mem_span_singleton, hOrderOne,
          ← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
        exact Ideal.mem_map_of_mem _ hx
      · exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q b).mpr
          (hSupport Q hDVR h)).dvd
  exact (Ideal.span_singleton_prime hb).mp (heq.symm ▸ (inferInstance : P.IsPrime))

end

end EValuesFactorization
