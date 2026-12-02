import WideE.ReductiveLieAlgebra

/-! A Lie algebra with dominant projections to two reductive factors
is reductive when those projections jointly distinguish its elements. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieModule WideE

section Radical

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing M] [LieAlgebra k M] [FiniteDimensional k M]

private theorem radical_mem_map_of_surjective (f : L →ₗ⁅k⁆ M) (hf : Surjective f)
    {x : L} (hx : x ∈ radical k L) : f x ∈ radical k M := by
  let R := radical k L
  let T := R.map f
  let ψ : R →ₗ⁅k⁆ T :=
    { toLinearMap := (f.toLinearMap.comp R.toSubmodule.subtype).codRestrict T.toSubmodule
        (fun z => LieIdeal.mem_map z.property)
      map_lie' := fun {z w} => Subtype.ext (f.map_lie z.val w.val) }
  have hψ : Surjective ψ := by
    intro y
    obtain ⟨z, hz⟩ := LieIdeal.mem_map_of_surjective hf y.property
    exact ⟨z, Subtype.ext hz⟩
  have hT : T ≤ radical k M :=
    (LieIdeal.solvable_iff_le_radical k M T).mp hψ.lieAlgebra_isSolvable
  exact hT (LieIdeal.mem_map hx)

omit [FiniteDimensional k L] [FiniteDimensional k M] in
private theorem center_mem_map_of_surjective (f : L →ₗ⁅k⁆ M) (hf : Surjective f)
    {x : L} (hx : x ∈ center k L) : f x ∈ center k M := by
  apply (mem_maxTrivSubmodule k M M _).mpr
  intro y
  obtain ⟨z, rfl⟩ := hf y
  rw [← LieHom.map_lie, (mem_maxTrivSubmodule k L L x).mp hx z, LieHom.map_zero]

omit [FiniteDimensional k L] in
private theorem lie_mem_ideal_of_center_complement (S : LieIdeal k L)
    (hS : IsCompl S (center k L)) (x y : L) : ⁅x, y⁆ ∈ S := by
  have hy : y ∈ S ⊔ center k L := hS.sup_eq_top ▸ LieSubmodule.mem_top y
  obtain ⟨s, hs, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ y).mp hy
  rw [lie_add, (mem_maxTrivSubmodule k L L z).mp hz x, add_zero]
  exact S.lie_mem hs

private theorem radical_eq_center_of_killing_complement (S : LieIdeal k L)
    [IsKilling k S] (hS : IsCompl S (center k L)) : radical k L = center k L := by
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  let R := radical k L
  let I := R.comap S.incl
  let f : I →ₗ⁅k⁆ R :=
    { toLinearMap := (S.toSubmodule.subtype.comp I.toSubmodule.subtype).codRestrict R.toSubmodule
        (fun x => x.property)
      map_lie' := fun {_ _} => rfl }
  have hf : Injective f := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R => (z : L)) he))
  have hI : I = ⊥ := by
    have h := (LieIdeal.solvable_iff_le_radical k S I).mp hf.lieAlgebra_isSolvable
    rwa [radical_eq_bot, le_bot_iff] at h
  refine le_antisymm ?_ (center_le_radical k L)
  intro x hx
  apply (mem_maxTrivSubmodule k L L x).mpr
  intro y
  let z : S := ⟨⁅y, x⁆, lie_mem_ideal_of_center_complement S hS y x⟩
  have hz : z ∈ I := R.lie_mem hx
  rw [hI] at hz
  exact congrArg (fun w : S => (w : L)) hz

private theorem hasTrivialRadical_of_complement_center (S : LieIdeal k L)
    (hRad : radical k L = center k L) (hComp : IsCompl S (center k L)) : HasTrivialRadical k S := by
  apply hasTrivialRadical_of_no_solvable_ideals
  intro X hX
  let Y : LieIdeal k L :=
    { toSubmodule := X.toSubmodule.map S.toSubmodule.subtype
      lie_mem := by
        rintro a _ ⟨x, hx, rfl⟩
        have ha : a ∈ S ⊔ center k L := hComp.sup_eq_top ▸ LieSubmodule.mem_top a
        obtain ⟨s, hs, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ a).mp ha
        have hz' : ⁅z, (x : L)⁆ = 0 := by
          rw [← lie_skew, (mem_maxTrivSubmodule k L L z).mp hz (x : L), neg_zero]
        refine ⟨⁅(⟨s, hs⟩ : S), x⁆, X.lie_mem hx, ?_⟩
        change ⁅s, (x : L)⁆ = ⁅s + z, (x : L)⁆
        rw [add_lie, hz', add_zero] }
  let f : X →ₗ⁅k⁆ Y :=
    { toLinearMap := (S.toSubmodule.subtype.comp X.toSubmodule.subtype).codRestrict Y.toSubmodule
        (fun x => ⟨x.val, x.property, rfl⟩)
      map_lie' := fun {_ _} => rfl }
  have hf : Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : IsSolvable X := hX
  have hY : Y ≤ center k L := hRad ▸
    (LieIdeal.solvable_iff_le_radical k L Y).mp hf.lieAlgebra_isSolvable
  apply (LieSubmodule.eq_bot_iff X).mpr
  intro x hx
  have hxY : (x : L) ∈ Y := ⟨x, hx, rfl⟩
  have hx' : (x : L) ∈ S ⊓ center k L := ⟨x.property, hY hxY⟩
  rw [hComp.inf_eq_bot] at hx'
  exact Subtype.ext hx'

end Radical

section Subdirect

variable {k L M N : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [LieRing M] [LieAlgebra k M] [FiniteDimensional k M]
  [LieRing N] [LieAlgebra k N] [FiniteDimensional k N]

set_option maxHeartbeats 850000 in
/-- Two surjective, jointly injective maps to reductive Lie algebras give
a reductive Lie decomposition of the source. -/
theorem exists_killingComplement_of_subdirect
    (f : L →ₗ⁅k⁆ M) (g : L →ₗ⁅k⁆ N) (hf : Surjective f) (hg : Surjective g)
    (hJoint : Injective fun x : L => (f x, g x))
    (S : LieIdeal k M) (T : LieIdeal k N) [IsKilling k S] [IsKilling k T]
    (hS : IsCompl S (center k M)) (hT : IsCompl T (center k N)) :
    ∃ B : LieIdeal k L, IsCompl B (center k L) ∧ IsKilling k B := by
  have hZero (x : L) (hF : f x = 0) (hG : g x = 0) : x = 0 :=
    hJoint (Prod.ext (hF.trans f.map_zero.symm) (hG.trans g.map_zero.symm))
  have hRadM := radical_eq_center_of_killing_complement S hS
  have hRadN := radical_eq_center_of_killing_complement T hT
  have hRad : radical k L = center k L := by
    refine le_antisymm ?_ (center_le_radical k L)
    intro x hx
    apply (mem_maxTrivSubmodule k L L x).mpr
    intro y
    apply hZero
    · have hC : f x ∈ center k M := hRadM ▸ radical_mem_map_of_surjective f hf hx
      rw [LieHom.map_lie]
      exact (mem_maxTrivSubmodule k M M _).mp hC (f y)
    · have hC : g x ∈ center k N := hRadN ▸ radical_mem_map_of_surjective g hg hx
      rw [LieHom.map_lie]
      exact (mem_maxTrivSubmodule k N N _).mp hC (g y)
  let D := (S.toSubmodule.mkQ.comp f.toLinearMap).prod (T.toSubmodule.mkQ.comp g.toLinearMap)
  have hBracket (x y : L) : D ⁅x, y⁆ = 0 := by
    apply Prod.ext
    · change S.toSubmodule.mkQ (f ⁅x, y⁆) = 0
      rw [LieHom.map_lie]
      exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr
        (lie_mem_ideal_of_center_complement S hS (f x) (f y))
    · change T.toSubmodule.mkQ (g ⁅x, y⁆) = 0
      rw [LieHom.map_lie]
      exact (Submodule.Quotient.mk_eq_zero T.toSubmodule).mpr
        (lie_mem_ideal_of_center_complement T hT (g x) (g y))
  let Z := center k L
  let θ := D.comp Z.toSubmodule.subtype
  have hθ : LinearMap.ker θ = ⊥ := by
    apply LinearMap.ker_eq_bot_of_injective
    apply (injective_iff_map_eq_zero θ).mpr
    intro x hx
    apply Subtype.ext
    apply hZero
    · have hC := center_mem_map_of_surjective f hf x.property
      have hA := (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp (congrArg Prod.fst hx)
      have hZ : f (x : L) ∈ S ⊓ center k M := ⟨hA, hC⟩
      rwa [hS.inf_eq_bot] at hZ
    · have hC := center_mem_map_of_surjective g hg x.property
      have hA := (Submodule.Quotient.mk_eq_zero T.toSubmodule).mp (congrArg Prod.snd hx)
      have hZ : g (x : L) ∈ T ⊓ center k N := ⟨hA, hC⟩
      rwa [hT.inf_eq_bot] at hZ
  obtain ⟨u, hu⟩ := θ.exists_leftInverse_of_injective hθ
  let π := u.comp D
  have hπ (z : Z) : π z.val = z := LinearMap.congr_fun hu z
  let B : LieIdeal k L :=
    { toSubmodule := LinearMap.ker π
      lie_mem := fun {x y} _ => by
        change u (D ⁅x, y⁆) = 0
        rw [hBracket, map_zero] }
  have hComp : IsCompl B Z := by
    constructor
    · rw [disjoint_iff]
      apply (LieSubmodule.eq_bot_iff (B ⊓ Z)).mpr
      rintro x ⟨hxB, hxZ⟩
      have h := hπ ⟨x, hxZ⟩
      change π x = 0 at hxB
      rw [hxB] at h
      exact congrArg Subtype.val h.symm
    · rw [codisjoint_iff]
      apply top_unique
      intro x _
      refine (LieSubmodule.mem_sup B Z x).mpr
        ⟨x - (π x : L), ?_, π x, (π x).property, sub_add_cancel _ _⟩
      change π (x - (π x : L)) = 0
      rw [map_sub, hπ, sub_self]
  letI := hasTrivialRadical_of_complement_center B hRad hComp
  exact ⟨B, hComp, isKilling_of_hasTrivialRadical⟩

end Subdirect

end

end EValuesFactorization
