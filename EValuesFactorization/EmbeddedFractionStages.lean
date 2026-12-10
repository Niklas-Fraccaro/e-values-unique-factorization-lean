import EValuesFactorization.RamificationPolynomialModel

/-! Fraction fields of embedded subrings, with the original coefficient maps. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

private def fractionStageMap (A : Subring R) : FractionRing A →+* F :=
  IsFractionRing.lift (g := (algebraMap R F).comp A.subtype)
    ((IsFractionRing.injective R F).comp Subtype.val_injective)

private theorem fractionStageMap_algebraMap (A : Subring R) (a : A) :
    fractionStageMap F A (algebraMap A (FractionRing A) a) = algebraMap R F a :=
  IsFractionRing.lift_algebraMap _ a

/-- The fraction field of a subring, embedded in the ambient fraction field. -/
def embeddedFractionStage (A : Subring R) : Subfield F := (fractionStageMap F A).fieldRange

instance embeddedFractionStageAlgebra (A : Subring R) : Algebra A (embeddedFractionStage F A) :=
  ((fractionStageMap F A).rangeRestrictField.comp (algebraMap A (FractionRing A))).toAlgebra

@[simp] theorem embeddedFractionStage_algebraMap (A : Subring R) (a : A) :
    (algebraMap A (embeddedFractionStage F A) a : F) = algebraMap R F a :=
  fractionStageMap_algebraMap F A a

/-- The embedded subfield has the fraction field structure of the original subring. -/
instance embeddedFractionStageIsFractionRing (A : Subring R) : IsFractionRing A (embeddedFractionStage F A) := by
  let f := fractionStageMap F A
  let e : FractionRing A ≃+* embeddedFractionStage F A :=
    RingEquiv.ofBijective f.rangeRestrictField f.rangeRestrictField_bijective
  let e' : FractionRing A ≃ₐ[A] embeddedFractionStage F A := { e with commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv A⁰ e'

theorem embeddedFractionStage_eq_closure (A : Subring R) :
    embeddedFractionStage F A = Subfield.closure (algebraMap R F '' (A : Set R)) := by
  have hr : (((algebraMap R F).comp A.subtype).range : Set F) =
      Set.range ((algebraMap R F).comp A.subtype) := rfl
  have h : (fractionStageMap F A).comp (algebraMap A (FractionRing A)) = (algebraMap R F).comp A.subtype :=
    RingHom.ext (fractionStageMap_algebraMap F A)
  rw [embeddedFractionStage, IsFractionRing.ringHom_fieldRange_eq_of_comp_eq h, hr]
  congr 1
  ext x
  exact ⟨fun ⟨a, ha⟩ => ⟨a, a.property, ha⟩, fun ⟨a, ha, hax⟩ => ⟨⟨a, ha⟩, hax⟩⟩

theorem embeddedFractionStage_mono : Monotone (embeddedFractionStage (R := R) F) := by
  intro A B h
  rw [embeddedFractionStage_eq_closure, embeddedFractionStage_eq_closure]
  exact Subfield.closure_mono (Set.image_mono h)

/-- The fraction fields of an ascending exhaustive family of subrings exhaust the ambient fraction field. -/
theorem embeddedFractionStage_cover (A : ℕ → Subring R) (hA : Monotone A)
    (hcover : ∀ a : R, ∃ i, a ∈ A i) (x : F) : ∃ i, x ∈ embeddedFractionStage F (A i) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨i, hi⟩ := hcover a
  obtain ⟨j, hj⟩ := hcover b
  let n := max i j
  refine ⟨n, ?_⟩
  rw [embeddedFractionStage_eq_closure]
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, hA (le_max_left i j) hi, rfl⟩)
    (Subfield.subset_closure ⟨b, hA (le_max_right i j) hj, rfl⟩)

/-- A finite separable extension has a monogenic field model on a finite subring stage,
and the model retains irreducibility over the fraction fields of all later stages. -/
theorem exists_stage_for_finite_field_extension {L : Type*} [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (A : ℕ → Subring R) (hA : Monotone A) (hcover : ∀ a : R, ∃ i, a ∈ A i) :
    let K := fun i => embeddedFractionStage F (A i)
    ∃ (x : L) (i : ℕ) (f : Polynomial (K i)) (e : F ⊗[K i] AdjoinRoot f ≃ₐ[F] L),
      f.Monic ∧ Irreducible f ∧ f.map (K i).subtype = minpoly F x ∧
        e (1 ⊗ₜ[K i] AdjoinRoot.root f) = x ∧
        ∀ j (hij : i ≤ j), Irreducible (f.map (Subfield.inclusion (embeddedFractionStage_mono F (hA hij)))) :=
  exists_stage_for_primitive_field_model _ ((embeddedFractionStage_mono F).comp hA)
    (embeddedFractionStage_cover F A hA hcover)

end

end EValuesFactorization
