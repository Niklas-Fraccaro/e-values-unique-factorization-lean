import EValuesFactorization.AnalyticKummerTorsor
import EValuesFactorization.FiniteCoverKernelCentral
import WideE.AffineGroupQuotient
import WideE.HopfKernelTorsor

/-! A connected finite cover of a factorial affine group has a nonconstant unit unless it is trivial. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k Q H N : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [IsDomain Q] [UniqueFactorizationMonoid Q]
  [CommRing H] [IsDomain H] [CommRing N] [HopfAlgebra k N]

set_option maxHeartbeats 850000 in
/-- A nontrivial grouplike character of a torsor over a factorial domain
forces the total coordinate algebra to have a nonconstant unit. -/
theorem grouplike_eq_one_of_torsor_constantUnits [Algebra k Q] [Algebra k H] [Algebra Q H]
    [IsScalarTower k Q H] (T : AffineHopfTorsor k Q H N)
    (hUnits : ∀ u : Hˣ, ∃ c : k, algebraMap k H c = (u : H))
    (χ : Nˣ) (hχ : Coalgebra.comul (R := k) (χ : N) = (χ : N) ⊗ₜ[k] (χ : N)) :
    (χ : N) = 1 := by
  obtain ⟨u, hWeight⟩ := affineTorsor_exists_grouplike_unit_ufd T χ hχ
  obtain ⟨c, hc⟩ := hUnits u
  have hFixed : T.coaction (u : H) = (u : H) ⊗ₜ[k] (1 : N) := by
    have h := (T.coaction.restrictScalars k).commutes c
    change T.coaction (algebraMap k H c) = (algebraMap k H c) ⊗ₜ[k] (1 : N) at h
    exact hc ▸ h
  have hEq := congrArg (fun z : H ⊗[k] N => ((↑u⁻¹ : H) ⊗ₜ[k] (1 : N)) * z)
    (hWeight.symm.trans hFixed)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul] at hEq
  exact Algebra.TensorProduct.includeRight_injective (algebraMap k H).injective hEq

variable [HopfAlgebra k Q] [HopfAlgebra k H]
  [Algebra.FiniteType k Q] [Algebra.FiniteType k H]

set_option maxHeartbeats 1750000 in
/-- A finite cover of a factorial affine group with only constant units
upstairs has a one-dimensional identity fiber. -/
theorem finrank_coverKernel_eq_one_of_constantUnits
    (j : Q →ₐc[k] H) (hj : Injective j) (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite)
    (hUnits : ∀ u : Hˣ, ∃ c : k, algebraMap k H c = (u : H)) :
    Module.finrank k (H ⧸ hopfKernelIdeal j) = 1 := by
  let V := H ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (j : Q →ₐ[k] H)
  let T := regularKernelTorsor j (affineGroupQuotient_faithfullyFlat j hj)
  obtain ⟨ι, _, n, hn, _, ⟨e⟩⟩ := exists_muProductCoordinateAlgebra_equiv_of_finiteCover j hFinite
  letI (i : ι) : NeZero (n i) := ⟨Nat.ne_of_gt ((Nat.zero_lt_succ 0).trans (hn i))⟩
  let G := ∀ i, Multiplicative (ZMod (n i))
  let E := e.symm.toBialgHom
  let m := MonoidAlgebra.of k G
  have hOne (g : G) : E (m g) = 1 := by
    let mUnit : (MuProductCoordinateAlgebra k n)ˣ :=
      ⟨m g, m g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
    let χ := Units.map E.toMonoidHom mUnit
    have hΔ : Coalgebra.comul (R := k) (χ : V) = (χ : V) ⊗ₜ[k] (χ : V) := by
      change Coalgebra.comul (R := k) (E (m g)) = E (m g) ⊗ₜ[k] E (m g)
      rw [← CoalgHomClass.map_comp_comul_apply (R := k) E]
      have hμ : Coalgebra.comul (R := k) (m g) = m g ⊗ₜ[k] m g := by
        change Coalgebra.comul (R := k) (MonoidAlgebra.single g (1 : k)) = _
        rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.map_tmul]
        rfl
      rw [hμ]
      rfl
    exact grouplike_eq_one_of_torsor_constantUnits T hUnits χ hΔ
  letI : Subsingleton G := ⟨fun g h => (MonoidAlgebra.of_injective (k := k) (G := G))
    (e.symm.toAlgEquiv.injective ((hOne g).trans (hOne h).symm))⟩
  letI : Unique G := { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
  have hRank : Module.finrank k (MuProductCoordinateAlgebra k n) = Fintype.card G :=
    Module.finrank_finsupp_self k
  exact e.toAlgEquiv.toLinearEquiv.finrank_eq.trans (hRank.trans Fintype.card_unique)

set_option maxHeartbeats 1100000 in
/-- A finite dominant map onto a factorial affine group is an isomorphism
on coordinates if the covering group has only constant units. -/
theorem surjective_finiteHopfCover_of_constantUnits
    (j : Q →ₐc[k] H) (hj : Injective j) (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite)
    (hUnits : ∀ u : Hˣ, ∃ c : k, algebraMap k H c = (u : H)) :
    Surjective j := by
  let V := H ⧸ hopfKernelIdeal j
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (j : Q →ₐ[k] H)
  let T := regularKernelTorsor j (affineGroupQuotient_faithfullyFlat j hj)
  have hRank : Module.finrank k V = 1 := finrank_coverKernel_eq_one_of_constantUnits j hj hFinite hUnits
  have hOne : (1 : V) ≠ 0 := by
    intro h
    have hε := congrArg (Bialgebra.counitAlgHom k V) h
    rw [map_one, map_zero] at hε
    exact one_ne_zero hε
  have hDecomp (z : H ⊗[k] V) : z = coactionCounit z ⊗ₜ[k] (1 : V) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.zero_tmul]
    | add z w hz hw => rw [map_add, TensorProduct.add_tmul, ← hz, ← hw]
    | tmul x y =>
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : V) hOne).mp hRank y
      change x ⊗ₜ[k] (c • (1 : V)) =
        (x * algebraMap k H (Bialgebra.counitAlgHom k V (c • 1))) ⊗ₜ[k] (1 : V)
      have hε : Bialgebra.counitAlgHom k V (c • 1) = c := by
        rw [map_smul, map_one, smul_eq_mul, mul_one]
      rw [hε, mul_comm x, show algebraMap k H c * x = c • x from (Algebra.smul_def c x).symm]
      exact (TensorProduct.smul_tmul (R := k) c x (1 : V)).symm
  intro x
  have h := hDecomp (T.coaction x)
  rw [T.counital] at h
  exact T.exists_baseScalar_of_invariant x h

end

end EValuesFactorization
