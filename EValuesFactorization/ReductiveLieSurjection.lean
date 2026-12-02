import WideE.ReductiveLieAlgebra

/-! In a quotient of a reductive Lie algebra, radical elements lift from its center. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieModule

universe u

variable {k L M : Type u} [Field k]
  [LieRing L] [LieAlgebra k L] [LieRing M] [LieAlgebra k M]

private theorem hasTrivialRadical_of_complement [FiniteDimensional k L] [HasTrivialRadical k L]
    (A B : LieIdeal k L) (hAB : IsCompl A B) : HasTrivialRadical k A := by
  apply hasTrivialRadical_of_no_solvable_ideals
  intro X hX
  let Y : LieIdeal k L :=
    { toSubmodule := X.toSubmodule.map A.toSubmodule.subtype
      lie_mem := by
        rintro a _ ⟨x, hx, rfl⟩
        have ha : a ∈ A ⊔ B := hAB.sup_eq_top ▸ LieSubmodule.mem_top a
        obtain ⟨s, hs, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ a).mp ha
        have hLie : ⁅b, (x : L)⁆ ∈ A ⊓ B := ⟨A.lie_mem x.property, by
          rw [← lie_skew]
          exact B.neg_mem (B.lie_mem hb)⟩
        rw [hAB.inf_eq_bot] at hLie
        have hb0 : ⁅b, (x : L)⁆ = 0 := hLie
        refine ⟨⁅(⟨s, hs⟩ : A), x⁆, X.lie_mem hx, ?_⟩
        change ⁅s, (x : L)⁆ = ⁅s + b, (x : L)⁆
        rw [add_lie, hb0, add_zero] }
  let F : X →ₗ⁅k⁆ Y :=
    { toLinearMap := (A.toSubmodule.subtype.comp X.toSubmodule.subtype).codRestrict Y.toSubmodule
        (fun x => ⟨x.val, x.property, rfl⟩)
      map_lie' := fun {_ _} => rfl }
  have hF : Surjective F := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : IsSolvable X := hX
  have hY := (LieIdeal.solvable_iff_le_radical k L Y).mp hF.lieAlgebra_isSolvable
  rw [radical_eq_bot, le_bot_iff] at hY
  apply (LieSubmodule.eq_bot_iff X).mpr
  intro x hx
  have hmem : (x : L) ∈ Y := ⟨x, hx, rfl⟩
  rw [hY] at hmem
  exact Subtype.ext hmem

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [FiniteDimensional k M]

set_option maxHeartbeats 850000 in
/-- Every solvable radical element of a quotient of a reductive Lie algebra
can be lifted to a central element of the original Lie algebra. -/
theorem reductiveLieSurjection_radical_lifts_center
    (f : L →ₗ⁅k⁆ M) (hf : Surjective f) (S : LieIdeal k L) [IsKilling k S]
    (hS : IsCompl S (center k L)) (y : M) (hy : y ∈ radical k M) :
    ∃ z ∈ center k L, f z = y := by
  letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  let T := S.map f
  let ρ := f.comp S.incl
  let W : LieIdeal k S := ρ.kerᶜ
  have hW : IsCompl W ρ.ker := isCompl_compl.symm
  letI : HasTrivialRadical k W := hasTrivialRadical_of_complement W ρ.ker hW
  let ψ : W →ₗ⁅k⁆ T :=
    { toLinearMap := (ρ.toLinearMap.comp W.toSubmodule.subtype).codRestrict T.toSubmodule
        (fun x => LieIdeal.mem_map x.val.property)
      map_lie' := fun {_ _} => Subtype.ext (ρ.map_lie _ _) }
  have hψi : Injective ψ := by
    change Injective ψ.toLinearMap
    apply (injective_iff_map_eq_zero ψ.toLinearMap).mpr
    intro x hx
    have hK : (x : S) ∈ ρ.ker := congrArg Subtype.val hx
    have hMem : (x : S) ∈ W ⊓ ρ.ker := ⟨x.property, hK⟩
    rw [hW.inf_eq_bot] at hMem
    exact Subtype.ext hMem
  have hψs : Surjective ψ := by
    intro x
    obtain ⟨s, hs⟩ := LieIdeal.mem_map_of_surjective hf x.property
    have hMem : s ∈ W ⊔ ρ.ker := hW.sup_eq_top ▸ LieSubmodule.mem_top s
    obtain ⟨w, hw, z, hz, he⟩ := (LieSubmodule.mem_sup _ _ s).mp hMem
    have hEq := congrArg ρ he
    have hz0 : ρ z = 0 := hz
    rw [LieHom.map_add, hz0, add_zero] at hEq
    exact ⟨⟨w, hw⟩, Subtype.ext (hEq.trans hs)⟩
  let e := LieEquiv.ofBijective ψ ⟨hψi, hψs⟩
  letI : FiniteDimensional k W := FiniteDimensional.of_injective W.toSubmodule.subtype Subtype.val_injective
  letI : FiniteDimensional k T := FiniteDimensional.of_injective T.toSubmodule.subtype Subtype.val_injective
  letI : IsKilling k W := WideE.isKilling_of_hasTrivialRadical
  letI : IsKilling k T := e.isKilling
  let I := (radical k M).comap T.incl
  let γ : I →ₗ⁅k⁆ radical k M :=
    { toLinearMap := (T.toSubmodule.subtype.comp I.toSubmodule.subtype).codRestrict
        (radical k M).toSubmodule (fun x => x.property)
      map_lie' := fun {_ _} => rfl }
  have hγ : Injective γ := by
    intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : radical k M => (z : M)) he))
  have hI : I = ⊥ := by
    have h := (LieIdeal.solvable_iff_le_radical k T I).mp hγ.lieAlgebra_isSolvable
    rwa [radical_eq_bot, le_bot_iff] at h
  have hCenter (z : L) (hz : z ∈ center k L) : f z ∈ center k M := by
    apply (mem_maxTrivSubmodule k M M _).mpr
    intro x
    obtain ⟨w, rfl⟩ := hf x
    rw [← f.map_lie, (mem_maxTrivSubmodule k L L z).mp hz w, LieHom.map_zero]
  obtain ⟨x, hx⟩ := hf y
  have hxMem : x ∈ S ⊔ center k L := hS.sup_eq_top ▸ LieSubmodule.mem_top x
  obtain ⟨s, hs, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ x).mp hxMem
  have hsR : f s ∈ radical k M := by
    have h := (eq_sub_iff_add_eq).mpr ((f.map_add s z).symm.trans hx)
    rw [h]
    exact (radical k M).sub_mem hy (center_le_radical k M (hCenter z hz))
  have hfs : f s ∈ T := LieIdeal.mem_map hs
  have h0 : (⟨f s, hfs⟩ : T) ∈ I := hsR
  rw [hI] at h0
  have hfs0 : f s = 0 := congrArg (fun t : T => (t : M)) h0
  rw [LieHom.map_add, hfs0, zero_add] at hx
  exact ⟨z, hz, hx⟩

end

end EValuesFactorization
