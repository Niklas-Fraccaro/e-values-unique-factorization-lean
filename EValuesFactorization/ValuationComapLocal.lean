import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The inclusion associated with restriction of a valuation is local. -/

namespace EValuesFactorization

noncomputable section

/-- The field inclusion induces a homomorphism from the restricted valuation
ring into the given valuation ring. -/
def valuationComapHom {F L : Type*} [Field F] [Field L]
    (W : ValuationSubring L) (f : F →+* L) : W.comap f →+* W :=
  (f.comp (W.comap f).toSubring.subtype).codRestrict W.toSubring fun x => x.property

@[simp] theorem valuationComapHom_apply_coe {F L : Type*} [Field F] [Field L]
    (W : ValuationSubring L) (f : F →+* L) (x : W.comap f) :
    (valuationComapHom W f x : L) = f (x : F) := rfl

/-- An element of the restricted valuation ring is a unit whenever its
image in the original valuation ring is a unit. -/
theorem isLocalHom_valuationComapHom {F L : Type*} [Field F] [Field L]
    (W : ValuationSubring L) (f : F →+* L) : IsLocalHom (valuationComapHom W f) := by
  constructor
  intro a ha
  obtain ⟨u, hu⟩ := ha
  have hVal : (u : L) = f (a : F) := congrArg (fun x : W => (x : L)) hu
  let v := Units.map W.toSubring.subtype.toMonoidHom u
  have hInv : f ((a : F)⁻¹) ∈ W := by
    rw [map_inv₀, ← hVal]
    have hv : ((↑(u⁻¹) : W) : L) = (u : L)⁻¹ := by
      change (↑(v⁻¹) : L) = (↑v : L)⁻¹
      exact Units.val_inv_eq_inv_val v
    rw [← hv]
    exact (↑(u⁻¹) : W).property
  have ha₀ : (a : F) ≠ 0 := fun h =>
    v.ne_zero (by change (u : L) = 0; rw [hVal, h, map_zero])
  let b : W.comap f := ⟨(a : F)⁻¹, hInv⟩
  exact isUnit_of_mul_eq_one a b (Subtype.ext (mul_inv_cancel₀ ha₀))

/-- The centers of compatible valuation embeddings lie over one another
when the lower valuation is the restriction of the upper one. -/
theorem valuationCenter_liesOver_of_comap
    {D C F L : Type*} [CommRing D] [CommRing C] [Field F] [Field L]
    (W : ValuationSubring L) (g : F →+* L)
    (f : D →+* C) (iD : D →+* W.comap g) (iC : C →+* W)
    (h : iC.comp f = (valuationComapHom W g).comp iD) :
    letI : Algebra D C := f.toAlgebra
    ((IsLocalRing.maximalIdeal W).comap iC).LiesOver
      ((IsLocalRing.maximalIdeal (W.comap g)).comap iD) := by
  letI : Algebra D C := f.toAlgebra
  refine ⟨?_⟩
  change (IsLocalRing.maximalIdeal (W.comap g)).comap iD =
    ((IsLocalRing.maximalIdeal W).comap iC).comap f
  rw [Ideal.comap_comap, h, ← Ideal.comap_comap]
  have hl := isLocalHom_valuationComapHom W g
  have hMax : (IsLocalRing.maximalIdeal W).comap (valuationComapHom W g) =
      IsLocalRing.maximalIdeal (W.comap g) :=
    ((IsLocalRing.local_hom_TFAE (valuationComapHom W g)).out 0 4).mp hl
  rw [hMax]

end

end EValuesFactorization
