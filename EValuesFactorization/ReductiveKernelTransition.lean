import EValuesFactorization.ReductiveLieSurjection
import Mathlib.Algebra.Lie.Quotient

/-! Dominance on the kernels reduces to central semisimple lifting. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra

universe u

section Quotient

variable {k L M R : Type u} [Field k]
  [LieRing L] [LieAlgebra k L] [LieRing M] [LieAlgebra k M] [LieRing R] [LieAlgebra k R]

private def lieQuotientMap (I : LieIdeal k L) : L →ₗ⁅k⁆ L ⧸ I :=
  { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }

/-- A Lie map factors through a surjective Lie map if it vanishes on the kernel. -/
theorem exists_lieHom_factor_of_surjective (q : L →ₗ⁅k⁆ R) (hq : Surjective q)
    (f : L →ₗ⁅k⁆ M) (h : q.ker ≤ f.ker) :
    ∃ r : R →ₗ⁅k⁆ M, r.comp q = f := by
  let e := q.toLinearMap.quotKerEquivOfSurjective hq
  let t := q.ker.toSubmodule.liftQ f.toLinearMap h
  let g := t.comp e.symm.toLinearMap
  have hg (x : L) : g (q x) = f x := by
    change t (e.symm (e (Submodule.Quotient.mk x))) = f x
    rw [e.symm_apply_apply]
    rfl
  let r : R →ₗ⁅k⁆ M :=
    { toLinearMap := g
      map_lie' := fun {x y} => by
        obtain ⟨a, rfl⟩ := hq x
        obtain ⟨b, rfl⟩ := hq y
        change g ⁅q a, q b⁆ = ⁅g (q a), g (q b)⁆
        rw [← q.map_lie, hg, hg, hg, f.map_lie] }
  exact ⟨r, LieHom.ext hg⟩

end Quotient

section Kernel

variable {k L M R S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [LieRing M] [LieAlgebra k M] [FiniteDimensional k M]
  [LieRing R] [LieAlgebra k R] [FiniteDimensional k R] [LieRing S] [LieAlgebra k S]

set_option maxHeartbeats 850000 in
/-- The kernel transition is surjective if the smaller kernel is solvable,
the larger quotient is reductive, and central classes lift to tangents whose
image cannot be a nonzero element of the smaller kernel. -/
theorem exists_lieKernel_lift_of_reductive_quotient
    (f : L →ₗ⁅k⁆ M) (q : L →ₗ⁅k⁆ R) (r : M →ₗ⁅k⁆ S)
    (hf : Surjective f) (hq : Surjective q) (hKer : q.ker.map f ≤ r.ker)
    [IsSolvable r.ker]
    (I : LieIdeal k R) [IsKilling k I] (hI : IsCompl I (center k R))
    (hLift : ∀ z ∈ center k R, ∃ d : L, q d = z ∧ (f d ∈ r.ker → f d = 0))
    (x : M) (hx : x ∈ r.ker) :
    ∃ y ∈ q.ker, f y = x := by
  let J := q.ker.map f
  let π := lieQuotientMap J
  have hπ : Surjective π := Submodule.mkQ_surjective J.toSubmodule
  have hπ0 (y : M) : π y = 0 ↔ y ∈ J := Submodule.Quotient.mk_eq_zero J.toSubmodule
  let g := π.comp f
  have hg : q.ker ≤ g.ker := fun y hy => LieHom.mem_ker.mpr ((hπ0 (f y)).mpr (LieIdeal.mem_map hy))
  obtain ⟨t, ht⟩ := exists_lieHom_factor_of_surjective q hq g hg
  have ht' (y : L) : t (q y) = π (f y) := DFunLike.congr_fun ht y
  have hts : Surjective t := by
    intro a
    obtain ⟨b, rfl⟩ := hπ a
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨q c, ht' c⟩
  let D := r.ker.map π
  let φ : r.ker →ₗ⁅k⁆ D :=
    { toLinearMap := (π.toLinearMap.comp r.ker.toSubmodule.subtype).codRestrict D.toSubmodule
        (fun y => LieIdeal.mem_map y.property)
      map_lie' := fun {_ _} => Subtype.ext (π.map_lie _ _) }
  have hφ : Surjective φ := by
    intro a
    obtain ⟨b, hb⟩ := LieIdeal.mem_map_of_surjective hπ a.property
    exact ⟨b, Subtype.ext hb⟩
  have hD : D ≤ radical k (M ⧸ J) :=
    (LieIdeal.solvable_iff_le_radical k (M ⧸ J) D).mp hφ.lieAlgebra_isSolvable
  obtain ⟨z, hz, hz_eq⟩ := reductiveLieSurjection_radical_lifts_center t hts I hI (π x)
    (hD (LieIdeal.mem_map hx))
  obtain ⟨d, hd, hd0⟩ := hLift z hz
  have he : π (f d) = π x := (ht' d).symm.trans (by rw [hd, hz_eq])
  have hDiff : f d - x ∈ J := (hπ0 _).mp (by rw [LieHom.map_sub, he, sub_self])
  have hfd : f d ∈ r.ker := by
    have hMem := r.ker.add_mem (hKer hDiff) hx
    rwa [sub_add_cancel] at hMem
  have hX : x ∈ J := (hπ0 x).mp (he.symm.trans (by rw [hd0 hfd, LieHom.map_zero]))
  obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective hf hX
  exact ⟨y, y.property, hy⟩

end Kernel

end

end EValuesFactorization
