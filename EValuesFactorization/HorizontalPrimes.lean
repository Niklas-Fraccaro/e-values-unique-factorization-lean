import EValuesFactorization.Localization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The height-one horizontal primes and their local rings in Theorem 12. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E]

/-- Disjointness from the nonzero scalar denominators is exactly trivial scalar contraction. -/
theorem disjoint_scalarDenominators_iff (f : B →+* E) (P : Ideal E) :
    Disjoint (scalarDenominators f : Set E) (P : Set E) ↔ P.comap f = ⊥ := by
  constructor
  · intro hd
    apply bot_unique
    intro a ha
    rw [Ideal.mem_bot]
    by_contra h
    exact Set.disjoint_left.mp hd
      (show f a ∈ scalarDenominators f from ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr h, rfl⟩) ha
  · intro h
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ haP
    have ha' : a ∈ P.comap f := haP
    rw [h, Ideal.mem_bot] at ha'
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) ha'

/-- Height-one primes of the scalar localization correspond, by contraction, to
height-one primes of the original ring with zero scalar contraction. -/
def horizontalHeightOnePrimeEquiv (f : B →+* E) :
    {P : Ideal (Localization (scalarDenominators f)) // P.IsPrime ∧ P.height = 1} ≃o
      {P : Ideal E // P.IsPrime ∧ P.height = 1 ∧ P.comap f = ⊥} := by
  let M := scalarDenominators f
  let L := Localization M
  let e := IsLocalization.orderIsoOfPrime M L
  let i : E →+* L := algebraMap E L
  have hp (P : {P : Ideal E // P.IsPrime ∧ P.height = 1 ∧ P.comap f = ⊥}) :
      Disjoint (M : Set E) (P.val : Set E) :=
    (disjoint_scalarDenominators_iff f P.val).mpr P.property.2.2
  let e' := fun P : {P : Ideal E // P.IsPrime ∧ P.height = 1 ∧ P.comap f = ⊥} =>
    e.symm ⟨P.val, P.property.1, hp P⟩
  refine
    { toFun := fun P => ⟨P.val.comap i, (e ⟨P.val, P.property.1⟩).property.1,
        (IsLocalization.height_comap M P.val).trans P.property.2,
        (disjoint_scalarDenominators_iff f _).mp (e ⟨P.val, P.property.1⟩).property.2⟩
      invFun := fun P => ⟨(e' P).val, (e' P).property, ?_⟩
      left_inv := by
        intro P
        apply Subtype.ext
        change (e.symm (e ⟨P.val, P.property.1⟩)).val = P.val
        exact congrArg Subtype.val (e.symm_apply_apply ⟨P.val, P.property.1⟩)
      right_inv := by
        intro P
        apply Subtype.ext
        change (e (e.symm ⟨P.val, P.property.1, hp P⟩)).val = P.val
        exact congrArg Subtype.val (e.apply_symm_apply ⟨P.val, P.property.1, hp P⟩)
      map_rel_iff' := fun {P Q} => @RelIso.map_rel_iff _ _ _ _ e
        ⟨P.val, P.property.1⟩ ⟨Q.val, Q.property.1⟩ }
  have hc := congrArg Subtype.val (e.right_inv ⟨P.val, P.property.1, hp P⟩)
  change ((e' P).val.comap i) = P.val at hc
  rw [← IsLocalization.height_comap M (e' P).val, hc]
  exact P.property.2.1

/-- Localizing at a prime of the scalar localization gives the same local ring
as localizing the original ring at its contraction. -/
def horizontalLocalRingEquiv (f : B →+* E)
    (P : Ideal (Localization (scalarDenominators f))) [P.IsPrime] :
    Localization.AtPrime (P.comap (algebraMap E (Localization (scalarDenominators f)))) ≃ₐ[E]
      Localization.AtPrime P :=
  IsLocalization.algEquiv (P.comap (algebraMap E (Localization (scalarDenominators f)))).primeCompl _ _

end

end EValuesFactorization
