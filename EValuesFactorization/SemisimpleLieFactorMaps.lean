import Mathlib.Algebra.Lie.Semisimple.Basic

/-! A simple quotient of a semisimple Lie algebra comes from one simple ideal. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra

variable {k L S : Type*} [CommRing k] [LieRing L] [LieRing S]
  [LieAlgebra k L] [LieAlgebra k S]
  (f : L →ₗ⁅k⁆ S) (hf : Surjective f)

include hf in
/-- Under a surjective Lie morphism, a simple ideal has simple image whenever
the image is nonzero. -/
theorem atomLieIdeal_map_isAtom (I : LieIdeal k L) (hI : IsAtom I) (hn : I.map f ≠ ⊥) :
    IsAtom (I.map f) := by
  refine ⟨hn, ?_⟩
  intro J hJ
  let D := I ⊓ LieIdeal.comap f J
  have hDle : D ≤ I := inf_le_left
  have hD : D = ⊥ := by
    rcases hDle.eq_or_lt with he | hlt
    · have hDle' : D ≤ LieIdeal.comap f J := inf_le_right
      have hIJ : I ≤ LieIdeal.comap f J := he ▸ hDle'
      exact False.elim (not_le_of_gt hJ (LieIdeal.map_le_iff_le_comap.mpr hIJ))
    · exact hI.2 D hlt
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x, hxy⟩ := LieIdeal.mem_map_of_surjective hf (hJ.le hy)
  have hxD : (x : L) ∈ D := ⟨x.property, LieIdeal.mem_comap.mpr (hxy.symm ▸ hy)⟩
  rw [hD, LieSubmodule.mem_bot] at hxD
  rw [← hxy, hxD, f.map_zero]
  exact LieSubmodule.zero_mem _

variable [IsSemisimple k L]

include hf in
/-- Every target simple factor of a surjective semisimple Lie morphism has
exactly one source simple factor mapping onto it. -/
theorem existsUnique_atomLieIdeal_map_eq [IsSemisimple k S]
    (J : LieIdeal k S) (hJ : IsAtom J) :
    ∃! I : LieIdeal k L, IsAtom I ∧ I.map f = J := by
  have hex : ∃ I : LieIdeal k L, IsAtom I ∧ I.map f = J := by
    by_contra! h
    have hpre : (⊤ : LieIdeal k L) ≤ LieIdeal.comap f Jᶜ := by
      rw [← IsSemisimple.sSup_atoms_eq_top (R := k) (L := L)]
      apply sSup_le
      intro I hI
      apply LieIdeal.map_le_iff_le_comap.mp
      by_cases hI0 : I.map f = ⊥
      · rw [hI0]
        exact bot_le
      · exact (atomLieIdeal_map_isAtom f hf I hI hI0).disjoint_of_ne hJ (h I hI) |>.le_compl_right
    have htop : (⊤ : LieIdeal k S) ≤ Jᶜ := by
      intro y _
      obtain ⟨x, rfl⟩ := hf y
      exact LieIdeal.mem_comap.mp (hpre (by trivial))
    have hJJ : J ≤ Jᶜ := le_top.trans htop
    exact hJ.1 (eq_bot_iff.mpr ((le_inf le_rfl hJJ).trans inf_compl_eq_bot.le))
  obtain ⟨I, hI, hmapI⟩ := hex
  refine ⟨I, ⟨hI, hmapI⟩, ?_⟩
  rintro I' ⟨hI', hmapI'⟩
  by_contra hne
  have hdis : (I ⊓ I' : LieIdeal k L) = ⊥ :=
    disjoint_iff.mp (hI.disjoint_of_ne hI' (fun h => hne h.symm))
  apply IsSemisimple.non_abelian_of_isAtom J hJ
  constructor
  intro x y
  have hx : (x : S) ∈ I.map f := hmapI.symm ▸ x.property
  have hy : (y : S) ∈ I'.map f := hmapI'.symm ▸ y.property
  obtain ⟨u, hu⟩ := LieIdeal.mem_map_of_surjective hf hx
  obtain ⟨v, hv⟩ := LieIdeal.mem_map_of_surjective hf hy
  have hmem : ⁅(u : L), (v : L)⁆ ∈ I ⊓ I' :=
    ⟨lie_mem_left k L I u v u.property, lie_mem_right k L I' u v v.property⟩
  rw [hdis] at hmem
  have hb : ⁅(u : L), (v : L)⁆ = 0 := (LieSubmodule.mem_bot _).mp hmem
  apply Subtype.ext
  change ⁅(x : S), (y : S)⁆ = 0
  rw [← hu, ← hv, ← f.map_lie, hb, f.map_zero]

variable [IsSimple k S]

include hf in
/-- Exactly one simple summand of the source maps onto the simple target. -/
theorem existsUnique_atomLieIdeal_map_top :
    ∃! I : LieIdeal k L, IsAtom I ∧ I.map f = ⊤ :=
  existsUnique_atomLieIdeal_map_eq f hf ⊤ ((IsSimple.isAtom_iff_eq_top (⊤ : LieIdeal k S)).mpr rfl)

include hf in
/-- The selected simple ideal is mapped isomorphically to the target. -/
def lieEquivOf_atomLieIdeal_map_top (I : LieIdeal k L) (hI : IsAtom I) (hMap : I.map f = ⊤) :
    I ≃ₗ⁅k⁆ S := by
  let g : I →ₗ⁅k⁆ S := f.comp I.incl
  have hg : Surjective g := by
    intro x
    have hx : x ∈ I.map f := hMap.symm ▸ (show x ∈ (⊤ : LieIdeal k S) from trivial)
    exact LieIdeal.mem_map_of_surjective hf hx
  letI : IsSimple k I := IsSemisimple.isSimple_of_isAtom I hI
  have hker : g.ker = ⊥ := by
    rcases IsSimple.eq_bot_or_eq_top g.ker with hBot | hTop
    · exact hBot
    · exfalso
      apply IsSimple.non_abelian k (L := S)
      refine ⟨fun x y => ?_⟩
      obtain ⟨u, rfl⟩ := hg x
      have hu : u ∈ g.ker := hTop.symm ▸ (show u ∈ (⊤ : LieIdeal k I) from trivial)
      rw [LieHom.mem_ker.mp hu, zero_lie]
  exact LieEquiv.ofBijective g ⟨g.ker_eq_bot.mp hker, hg⟩

end

end EValuesFactorization
