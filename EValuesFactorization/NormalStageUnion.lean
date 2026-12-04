import EValuesFactorization.IntegralStageDescent
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Normality of increasing unions of normal domains. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

/-- In an increasing union of normal domains, a fraction and a monic
integral equation for it are defined in a common stage. Normality of that
stage implies normality of the union. -/
theorem isIntegrallyClosed_of_ascending_subrings {R : Type*} [CommRing R] [IsDomain R]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    [∀ i, IsIntegrallyClosed (A i)] : IsIntegrallyClosed R := by
  let K := FractionRing R
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  obtain ⟨i, hi⟩ := (isIntegral_iff_exists_subring_stage A hA cover x).mp hx
  obtain ⟨⟨a, b⟩, hFrac⟩ := IsLocalization.surj R⁰ x
  obtain ⟨ja, ha⟩ := cover a
  obtain ⟨jb, hb⟩ := cover (b : R)
  let k := max i (max ja jb)
  let a' : A k := ⟨a, hA ((le_max_left ja jb).trans (le_max_right _ _)) ha⟩
  let b' : A k := ⟨b, hA ((le_max_right ja jb).trans (le_max_right _ _)) hb⟩
  let J := FractionRing (A k)
  let e : J →ₐ[A k] K := IsFractionRing.liftAlgHom
    (g := Algebra.ofId (A k) K)
    ((IsFractionRing.injective R K).comp (show Function.Injective (A k).subtype from Subtype.val_injective))
  let y : J := algebraMap (A k) J a' / algebraMap (A k) J b'
  have hy : e y = x := by
    change e (algebraMap (A k) J a' / algebraMap (A k) J b') = x
    rw [map_div₀, e.commutes, e.commutes]
    change algebraMap R K a / algebraMap R K (b : R) = x
    have hb' : algebraMap R K (b : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    exact ((eq_div_iff hb').mpr hFrac).symm
  have hInt : IsIntegral (A k) x :=
    IsIntegral.map_of_comp_eq (Subring.inclusion (hA (le_max_left i (max ja jb))))
      (RingHom.id K) (RingHom.ext fun _ => rfl) hi
  have hY : IsIntegral (A k) y := (isIntegral_algHom_iff e e.injective).mp (hy.symm ▸ hInt)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hY
  refine ⟨(z : R), ?_⟩
  change algebraMap (A k) K z = x
  exact (e.commutes z).symm.trans ((congrArg e hz).trans hy)

end EValuesFactorization
