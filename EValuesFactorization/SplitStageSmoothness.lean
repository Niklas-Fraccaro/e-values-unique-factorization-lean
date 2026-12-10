import EValuesFactorization.SplitStageAbelianGalois

/-! Relative smoothness of inclusions represented by split coordinate charts. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

private theorem smooth_of_ringModels
    {X Y L U : Type} [CommRing X] [CommRing Y] [CommRing L] [CommRing U]
    (eL : X ≃+* L) (eU : Y ≃+* U) (f : X →+* Y) (g : L →+* U)
    (hcompat : ∀ x, eU (f x) = g (eL x))
    (h : letI : Algebra L U := g.toAlgebra; Algebra.Smooth L U) :
    letI : Algebra X Y := f.toAlgebra
    Algebra.Smooth X Y := by
  letI : Algebra X Y := f.toAlgebra
  letI : Algebra X L := eL.toRingHom.toAlgebra
  letI : Algebra L U := g.toAlgebra
  letI : Algebra X U := (g.comp eL.toRingHom).toAlgebra
  letI : IsScalarTower X L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : X ≃ₐ[X] L := { eL with commutes' := fun _ => rfl }
  letI : Algebra.FormallySmooth X X := ⟨fun _ _ _ _ _ _ => ⟨Algebra.ofId _ _, Subsingleton.elim _ _⟩⟩
  letI : Algebra.Smooth X X := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth X L := Algebra.Smooth.of_equiv e
  letI : Algebra.Smooth L U := h
  letI : Algebra.Smooth X U := Algebra.Smooth.comp X L U
  let e' : Y ≃ₐ[X] U := { eU with commutes' := hcompat }
  exact Algebra.Smooth.of_equiv e'.symm

local notation "k₀" => WideE.AlgebraicComplex

local instance smoothStageLatticeAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra
local instance smoothStageLatticeModule (H : AddSubgroup k₀) :
    Module k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra.toModule

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
/-- A split chart with a finitely generated lower lattice and smooth added coordinates
makes the actual inclusion smooth. -/
theorem SplitValueStageChart.smooth {R : Type} [CommRing R] {X Y : Subring R} {h : X ≤ Y}
    (c : SplitValueStageChart X Y h) (hH : c.H.FG) [Algebra.Smooth k₀ c.D] :
    letI : Algebra X Y := (Subring.inclusion h).toAlgebra
    Algebra.Smooth X Y := by
  let L : Type := exponentialSubgroupAlgebra c.H ⊗[k₀] c.C
  let U : Type := exponentialSubgroupAlgebra c.J ⊗[k₀] (c.C ⊗[k₀] c.D)
  exact smooth_of_ringModels (L := L) (U := U) c.lower c.upper (Subring.inclusion h)
    (splitValueStageTransition c.lattice_le c.C c.D).toRingHom c.compatible
    (splitValueStageTransition_smooth c.lattice_le c.C c.D hH c.upper_fg)

/-- Compositions of smooth adjacent inclusions are smooth for their literal subring maps. -/
theorem smooth_subringInclusion_of_adjacent {R : Type} [CommRing R]
    (A : ℕ → Subring R) (hA : Monotone A)
    (adjacent : ∀ i, letI : Algebra (A i) (A (i + 1)) := (Subring.inclusion (hA i.le_succ)).toAlgebra
      Algebra.Smooth (A i) (A (i + 1))) {i j : ℕ} (hij : i ≤ j) :
    letI : Algebra (A i) (A j) := (Subring.inclusion (hA hij)).toAlgebra
    Algebra.Smooth (A i) (A j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hid : Subring.inclusion (hA (le_refl i)) = RingHom.id (A i) := RingHom.ext fun _ => Subtype.ext rfl
    rw [hid]
    letI : Algebra.FormallySmooth (A i) (A i) :=
      ⟨fun _ _ _ _ _ _ => ⟨Algebra.ofId _ _, Subsingleton.elim _ _⟩⟩
    exact ⟨inferInstance, inferInstance⟩
  | succ j hij ih =>
    letI : Algebra (A i) (A j) := (Subring.inclusion (hA hij)).toAlgebra
    letI : Algebra (A j) (A (j + 1)) := (Subring.inclusion (hA j.le_succ)).toAlgebra
    letI : Algebra (A i) (A (j + 1)) := (Subring.inclusion (hA (Nat.le_succ_of_le hij))).toAlgebra
    letI : IsScalarTower (A i) (A j) (A (j + 1)) := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
    letI : Algebra.Smooth (A i) (A j) := ih
    letI : Algebra.Smooth (A j) (A (j + 1)) := adjacent j
    exact Algebra.Smooth.comp (A i) (A j) (A (j + 1))

/-- Formal smoothness persists over a localization of the base that already maps into the target. -/
theorem formallySmooth_of_localizedBase {R L U : Type} [CommRing R] [CommRing L] [CommRing U]
    [Algebra R L] [Algebra R U] [Algebra L U] [IsScalarTower R L U]
    (M : Submonoid R) [IsLocalization M L] [Algebra.FormallySmooth R U] : Algebra.FormallySmooth L U := by
  constructor
  intro Q _ _ I hI f
  letI : Algebra R Q := ((algebraMap L Q).comp (algebraMap R L)).toAlgebra
  letI : IsScalarTower R L Q := IsScalarTower.of_algebraMap_eq' rfl
  let lift := Algebra.FormallySmooth.lift I ⟨2, hI⟩ (f.restrictScalars R)
  have hCommutes : lift.toRingHom.comp (algebraMap L U) = algebraMap L Q := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro r
    change lift (algebraMap L U (algebraMap R L r)) = algebraMap L Q (algebraMap R L r)
    rw [← IsScalarTower.algebraMap_apply R L U, lift.commutes, IsScalarTower.algebraMap_apply R L Q]
  let g : U →ₐ[L] Q := { lift.toRingHom with commutes' := RingHom.congr_fun hCommutes }
  exact ⟨g, AlgHom.ext fun x => AlgHom.congr_fun
    (Algebra.FormallySmooth.comp_lift I ⟨2, hI⟩ (f.restrictScalars R)) x⟩

/-- Smoothness is preserved by principal localizations of both rings, provided the
localized base maps to the localized target compatibly with the original map. -/
theorem smooth_of_away_localizations {R B L U : Type} [CommRing R] [CommRing B] [CommRing L] [CommRing U]
    [Algebra R B] [Algebra B U] [Algebra R L] [Algebra R U] [Algebra L U]
    [IsScalarTower R B U] [IsScalarTower R L U] [Algebra.Smooth R B]
    (r : R) (b : B) [IsLocalization.Away r L] [IsLocalization.Away b U] : Algebra.Smooth L U := by
  letI : Algebra.Smooth B U := Algebra.Smooth.of_isLocalization_Away b
  letI : Algebra.Smooth R U := Algebra.Smooth.comp R B U
  letI : Algebra.Smooth R L := Algebra.Smooth.of_isLocalization_Away r
  exact ⟨formallySmooth_of_localizedBase (Submonoid.powers r),
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R L U⟩

end

end EValuesFactorization
