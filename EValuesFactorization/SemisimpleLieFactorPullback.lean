import EValuesFactorization.SemisimpleLieFactorMaps
import Mathlib.LinearAlgebra.Dimension.Finite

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

omit [IsSemisimple k L] [IsSemisimple k S] [IsSemisimple k T] in
private theorem lieIdeal_map_map_of_surjective
    (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (g : S →ₗ⁅k⁆ T) (hg : Surjective g)
    (I : LieIdeal k L) :
    (I.map f).map g = I.map (g.comp f) := by
  apply (LieSubmodule.toSubmodule_inj _ _).mp
  rw [LieIdeal.coe_map_of_surjective hg, LieIdeal.coe_map_of_surjective hf,
    LieIdeal.coe_map_of_surjective (show Surjective (g.comp f) from hg.comp hf)]
  exact (Submodule.map_comp f.toLinearMap g.toLinearMap I.toSubmodule).symm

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

/-- The surviving source ideal maps isomorphically to the given target
ideal, by restriction of the original surjection. -/
def semisimpleLieFactorEquiv (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (J : Atom[S]) :
    (semisimpleLieFactorPullback f hf J).val ≃ₗ⁅k⁆ J.val := by
  let I := semisimpleLieFactorPullback f hf J
  have hMap : I.val.map f = J.val := semisimpleLieFactorPullback_map f hf J
  let g : I.val →ₗ⁅k⁆ J.val :=
    { toLinearMap := (f.toLinearMap.comp I.val.toSubmodule.subtype).codRestrict
        J.val.toSubmodule (fun x => by
          change f (x : L) ∈ J.val
          rw [← hMap]
          exact LieIdeal.mem_map x.property)
      map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
  have hg : Surjective g := by
    intro x
    have hx : (x : S) ∈ I.val.map f := hMap.symm ▸ x.property
    obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective hf hx
    exact ⟨y, Subtype.ext hy⟩
  letI : IsSimple k I.val := IsSemisimple.isSimple_of_isAtom I.val I.property
  letI : IsSimple k J.val := IsSemisimple.isSimple_of_isAtom J.val J.property
  have hker : g.ker = ⊥ := by
    rcases IsSimple.eq_bot_or_eq_top g.ker with hBot | hTop
    · exact hBot
    · exfalso
      apply IsSimple.non_abelian k (L := J.val)
      refine ⟨fun x y => ?_⟩
      obtain ⟨u, rfl⟩ := hg x
      have hu : u ∈ g.ker := hTop ▸ (show u ∈ (⊤ : LieIdeal k I.val) from trivial)
      rw [LieHom.mem_ker.mp hu, zero_lie]
  exact LieEquiv.ofBijective g ⟨g.ker_eq_bot.mp hker, hg⟩

@[simp]
theorem semisimpleLieFactorEquiv_apply (f : L →ₗ⁅k⁆ S) (hf : Surjective f) (J : Atom[S])
    (x : (semisimpleLieFactorPullback f hf J).val) :
    (semisimpleLieFactorEquiv f hf J x : S) = f x := rfl

/-- In finite dimension the simple factors of a semisimple Lie algebra
constitute a finite index set. -/
theorem finite_semisimpleLieFactors {F : Type*} [Field F] {𝔤 : Type*} [LieRing 𝔤]
    [LieAlgebra F 𝔤] [IsSemisimple F 𝔤] [Module.Finite F 𝔤] :
    Finite {I : LieIdeal F 𝔤 // IsAtom I} := by
  let A := {I : LieIdeal F 𝔤 // IsAtom I}
  have h : iSupIndep (fun I : A => (I.val : Submodule F 𝔤)) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      ((sSupIndep_iff _).mp IsSemisimple.sSupIndep_isAtom)
  letI := h.fintypeNeBotOfFiniteDimensional
  let j (I : A) : {I : A // (I.val : Submodule F 𝔤) ≠ ⊥} :=
    ⟨I, fun hBot => I.property.1 ((LieSubmodule.toSubmodule_inj _ _).mp (by simpa using hBot))⟩
  exact Finite.of_injective j (fun _ _ hEq => congrArg Subtype.val hEq)

end

end EValuesFactorization
