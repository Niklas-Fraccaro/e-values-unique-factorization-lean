import EValuesFactorization.SemisimpleLieFactorMaps

/-! Simple Lie factors pull back contravariantly along surjective maps. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra

variable {k L S T : Type*} [CommRing k] [LieRing L] [LieRing S] [LieRing T]
  [LieAlgebra k L] [LieAlgebra k S] [LieAlgebra k T]
  [IsSemisimple k L] [IsSemisimple k S] [IsSemisimple k T]

local notation "Atom[" U "]" => {I : LieIdeal k U // IsAtom I}

/-- Select the source simple ideal mapping onto a given target simple ideal. -/
def semisimpleLieFactorPullback (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (J : Atom[S]) : Atom[L] :=
  let e := (existsUnique_atomLieIdeal_map_eq f hf J.val J.property).exists
  ⟨e.choose, e.choose_spec.1⟩

@[simp] theorem semisimpleLieFactorPullback_map (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (J : Atom[S]) :
    (semisimpleLieFactorPullback f hf J).val.map f = J.val :=
  (existsUnique_atomLieIdeal_map_eq f hf J.val J.property).exists.choose_spec.2

theorem semisimpleLieFactorPullback_injective (f : L →ₗ⁅k⁆ S) (hf : Surjective f) :
    Injective (semisimpleLieFactorPullback f hf) := by
  intro I J h
  apply Subtype.ext
  simpa only [semisimpleLieFactorPullback_map] using
    congrArg (fun U : Atom[L] => U.val.map f) h

private theorem lieIdeal_map_map_of_surjective
    (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (g : S →ₗ⁅k⁆ T) (hg : Surjective g)
    (I : LieIdeal k L) :
    (I.map f).map g = I.map (g.comp f) := by
  apply (LieSubmodule.toSubmodule_inj _ _).mp
  rw [LieIdeal.coe_map_of_surjective hg, LieIdeal.coe_map_of_surjective hf,
    LieIdeal.coe_map_of_surjective (hg.comp hf), Submodule.map_map]

/-- Pulling back a simple factor through two successive quotients gives the
same ideal as pulling back through their composition. -/
theorem semisimpleLieFactorPullback_comp
    (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (g : S →ₗ⁅k⁆ T) (hg : Surjective g)
    (J : Atom[T]) :
    semisimpleLieFactorPullback (g.comp f) (hg.comp hf) J =
      semisimpleLieFactorPullback f hf (semisimpleLieFactorPullback g hg J) := by
  apply Subtype.ext
  let I := semisimpleLieFactorPullback (g.comp f) (hg.comp hf) J
  let I' := semisimpleLieFactorPullback f hf (semisimpleLieFactorPullback g hg J)
  have hI : I.val.map (g.comp f) = J.val := semisimpleLieFactorPullback_map _ _ _
  have hI' : I'.val.map (g.comp f) = J.val := by
    rw [← lieIdeal_map_map_of_surjective f hf g hg]
    exact congrArg (fun U : LieIdeal k S => U.map g)
      (semisimpleLieFactorPullback_map f hf (semisimpleLieFactorPullback g hg J)) |>.trans
      (semisimpleLieFactorPullback_map g hg J)
  exact (existsUnique_atomLieIdeal_map_eq (g.comp f) (hg.comp hf) J.val J.property).unique
    ⟨I.property, hI⟩ ⟨I'.property, hI'⟩

end

end EValuesFactorization
