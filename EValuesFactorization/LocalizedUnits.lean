import EValuesFactorization.Units

/-! Scalar localization has no new units outside the scalar fraction field once
multiplicative content is available. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

section Content

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
  {f : B →+* E}

private theorem Content.left_scalar_of_mul_scalar (c : Content f) (hf : Function.Injective f)
    (hr : ∀ a b : B, f a ∣ f b → a ∣ b)
    (hunit : ∀ p : E, IsUnit p → ∃ a : B, f a = p)
    {x y : E} {b : B} (hb : b ≠ 0) (hxy : x * y = f b) : ∃ a : B, f a = x := by
  obtain ⟨p, hp⟩ := c.dvd x
  obtain ⟨q, hq⟩ := c.dvd y
  have hcontent : Associated (c.value x * c.value y) b := by
    refine (c.mul_associated x y).symm.trans ?_
    rw [hxy]
    exact c.scalar hr b
  obtain ⟨u, hu⟩ := hcontent
  have hn : c.value x * c.value y ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hu
    exact hb hu.symm
  have hfn : f (c.value x * c.value y) ≠ 0 := fun h =>
    hn (hf (h.trans (map_zero f).symm))
  have hpq : p * q = f (u : B) := by
    apply mul_left_cancel₀ hfn
    calc
      f (c.value x * c.value y) * (p * q) = x * y := by
        rw [map_mul, mul_mul_mul_comm, ← hp, ← hq]
      _ = f b := hxy
      _ = f (c.value x * c.value y) * f (u : B) := by rw [← map_mul, hu]
  have hpunit : IsUnit p :=
    isUnit_of_mul_isUnit_left (hpq.symm ▸ u.isUnit.map f)
  obtain ⟨a, ha⟩ := hunit p hpunit
  exact ⟨c.value x * a, by rw [map_mul, ha, ← hp]⟩

/-- If scalar divisibility is reflected and ordinary units are scalars, multiplicative
content implies that every unit of the scalar localization comes from the scalar field. -/
theorem localizedScalarUnits_of_content (c : Content f) (hf : Function.Injective f)
    (hr : ∀ a b : B, f a ∣ f b → a ∣ b)
    (hunit : ∀ p : E, IsUnit p → ∃ a : B, f a = p)
    (z : Localization (scalarDenominators f)) (hz : IsUnit z) :
    ∃ a : FractionRing B, scalarFieldMap f a = z := by
  let L := Localization (scalarDenominators f)
  let j : E →+* L := algebraMap E L
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (scalarDenominators f) (u : L)
  obtain ⟨⟨y, t⟩, hy⟩ := IsLocalization.surj (scalarDenominators f) (↑(u⁻¹) : L)
  obtain ⟨b, hb, hbs⟩ := s.property
  obtain ⟨d, hd, hdt⟩ := t.property
  have hx' : (u : L) * j (f b) = j x := hbs.symm ▸ hx
  have hy' : (↑(u⁻¹) : L) * j (f d) = j y := hdt.symm ▸ hy
  have hxy : x * y = f (b * d) := by
    apply IsLocalization.injective L (scalarDenominators_le_nonZeroDivisors hf)
    change j (x * y) = j (f (b * d))
    calc
      j (x * y) = ((u : L) * j (f b)) * ((↑(u⁻¹) : L) * j (f d)) := by
        rw [hx', hy', map_mul]
      _ = j (f (b * d)) := by
        rw [mul_mul_mul_comm, Units.mul_inv, one_mul, map_mul f, map_mul j]
  have hb0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  obtain ⟨a, ha⟩ := c.left_scalar_of_mul_scalar hf hr hunit (mul_ne_zero hb0 hd0) hxy
  let aFrac := IsLocalization.mk' (FractionRing B) a (⟨b, hb⟩ : B⁰)
  refine ⟨aFrac, ?_⟩
  have hdenom : IsUnit (j (f b)) := hbs.symm ▸
    IsLocalization.map_units (M := scalarDenominators f) L s
  apply hdenom.mul_left_inj.mp
  have haFrac : aFrac * algebraMap B (FractionRing B) b = algebraMap B (FractionRing B) a :=
    IsLocalization.mk'_spec (FractionRing B) a (⟨b, hb⟩ : B⁰)
  have hsc : scalarFieldMap f aFrac * j (f b) = j (f a) := by
    simpa only [map_mul, scalarFieldMap_algebraMap] using congrArg (scalarFieldMap f) haFrac
  rw [ha] at hsc
  exact hsc.trans hx'.symm

end Content

/-- Every unit of the strict value ring lies in the exponential coefficient ring. -/
theorem strict_unit_mem_scalarImage (x : StrictEUnit.strictEValueSubring) (hx : IsUnit x) :
    ∃ a : exponentialAlgebra, exponentialToStrict a = x :=
  ⟨⟨(x : ℂ), scalarExp_mem_exponentialAlgebra
    ((WideE.isUnit_strictEValueSubring_iff_algebraicScalarExp x).mp hx)⟩, Subtype.ext rfl⟩

/-- Every unit of the wide value ring lies in the exponential coefficient ring. -/
theorem wide_unit_mem_scalarImage (x : WideE.valueSubring) (hx : IsUnit x) :
    ∃ a : exponentialAlgebra, exponentialToWide a = x :=
  ⟨⟨(x : ℂ), scalarExp_mem_exponentialAlgebra
    ((WideE.isUnit_valueSubring_iff_algebraicScalarExp x).mp hx)⟩, Subtype.ext rfl⟩

/-- Multiplicative content and reflection of scalar divisibility suffice for the
localized-unit hypothesis on the strict value ring. -/
theorem strictLocalizedScalarUnits_of_content (c : Content exponentialToStrict)
    (hr : ∀ a b : exponentialAlgebra, exponentialToStrict a ∣ exponentialToStrict b → a ∣ b)
    (z : StrictLocalizedValues) (hz : IsUnit z) :
    ∃ a : FractionRing exponentialAlgebra, scalarFieldMap exponentialToStrict a = z :=
  localizedScalarUnits_of_content c exponentialToStrict_injective hr strict_unit_mem_scalarImage z hz

/-- Multiplicative content and reflection of scalar divisibility suffice for the
localized-unit hypothesis on the wide value ring. -/
theorem wideLocalizedScalarUnits_of_content (c : Content exponentialToWide)
    (hr : ∀ a b : exponentialAlgebra, exponentialToWide a ∣ exponentialToWide b → a ∣ b)
    (z : WideLocalizedValues) (hz : IsUnit z) :
    ∃ a : FractionRing exponentialAlgebra, scalarFieldMap exponentialToWide a = z :=
  localizedScalarUnits_of_content c exponentialToWide_injective hr wide_unit_mem_scalarImage z hz

end EValuesFactorization
