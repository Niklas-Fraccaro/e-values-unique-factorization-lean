import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.FractionRing

/-! A lift of a dominant affine map through an integral domain is dominant. -/

noncomputable section

namespace EValuesFactorization

/-- An integral lift from a domain is injective if it is injective on the
base. The kernel cannot properly contain zero while contracting to zero. -/
theorem ringHom_injective_of_integral_of_base_injective
    {A S L : Type*} [CommRing A] [CommRing S] [IsDomain S] [CommRing L]
    [Algebra A S] [Algebra.IsIntegral A S]
    (f : S →+* L) (hf : Function.Injective (f.comp (algebraMap A S))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra h
  let I : Ideal S := ⊥
  letI : I.IsPrime := Ideal.bot_prime
  let J := RingHom.ker f
  have hlt : I.comap (algebraMap A S) < J.comap (algebraMap A S) :=
    Ideal.comap_lt_comap_of_integral_mem_sdiff bot_le
      ⟨hx, fun hm => h (Ideal.mem_bot.mp hm)⟩ (Algebra.IsIntegral.isIntegral (R := A) x)
  have he : J.comap (algebraMap A S) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hf
  rw [he] at hlt
  exact not_lt_bot hlt

end EValuesFactorization
