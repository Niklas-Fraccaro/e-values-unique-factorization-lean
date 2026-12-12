import EValuesFactorization.EtaleScalarMorphisms
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.AdjoinRoot

/-! A finite étale algebra over an infinite field has a separable primitive element. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped TensorProduct

set_option maxHeartbeats 1300000 in
/-- A finite étale algebra over an infinite field is the root algebra of
a separable monic polynomial. A single element separates all geometric points. -/
theorem finiteEtale_exists_separable_adjoinRoot
    {k D : Type} [Field k] [Infinite k] [CommRing D] [Algebra k D]
    [Module.Finite k D] [Algebra.Etale k D] :
    ∃ P : k[X], P.Monic ∧ P.Separable ∧ Nonempty (AdjoinRoot P ≃ₐ[k] D) := by
  classical
  let Ω := AlgebraicClosure k
  obtain ⟨n, ⟨e⟩⟩ := finiteEtale_split_of_isAlgClosed (k := Ω) (C := Ω ⊗[k] D)
  let incl : D →ₐ[k] Ω ⊗[k] D := Algebra.TensorProduct.includeRight
  let point (i : Fin n) : D →ₐ[k] Ω :=
    (Pi.evalAlgHom k (fun _ : Fin n => Ω) i).comp ((e.toAlgHom.restrictScalars k).comp incl)
  have hTensor (i : Fin n) (a : Ω) (b : D) : e (a ⊗ₜ[k] b) i = a * point i b := by
    have h : a ⊗ₜ[k] b = a • ((1 : Ω) ⊗ₜ[k] b) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    change (e.toLinearEquiv (a • ((1 : Ω) ⊗ₜ[k] b))) i = _
    rw [map_smul]
    rfl
  have hPoint : Function.Injective point := by
    intro i j hij
    by_cases hne : i = j
    · exact hne
    exfalso
    have hEqual (z : Ω ⊗[k] D) : e z i = e z j := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
      | tmul a b => rw [hTensor, hTensor, hij]
    have h := hEqual (e.symm (Pi.single i (1 : Ω)))
    simp [Pi.single_apply, hne, Ne.symm hne] at h
  let Pairs := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let W (ij : Pairs) : Subspace k D := LinearMap.ker ((point ij.val.1).toLinearMap - (point ij.val.2).toLinearMap)
  have hW (ij : Pairs) : W ij ≠ ⊤ := by
    intro h
    apply ij.property
    apply hPoint
    ext b
    have hb : b ∈ W ij := h.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hb)
  have hCover : (⋃ ij, (W ij : Set D)) ≠ Set.univ := by
    intro h
    obtain ⟨ij, hij⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hW ij hij
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hCover
  have hV : Function.Injective (fun i => point i v) := by
    intro i j hij
    by_cases hne : i = j
    · exact hne
    exfalso
    apply hv
    apply Set.mem_iUnion_of_mem (⟨(i, j), hne⟩ : Pairs)
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr hij
  let P := minpoly k v
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := k) v)
  have hRoot (i : Fin n) : point i v ∈ P.rootSet Ω := by
    apply (Polynomial.mem_rootSet_of_ne hP.ne_zero).mpr
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hCard : n ≤ Fintype.card (P.rootSet Ω) := by
    let f : Fin n → P.rootSet Ω := fun i => ⟨point i v, hRoot i⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f (fun _ _ h => hV (congrArg Subtype.val h))
  have hSplit : P.Splits (algebraMap k Ω) := IsAlgClosed.splits_codomain P
  have hDeg : Fintype.card (P.rootSet Ω) ≤ P.natDegree := by
    simp only [Polynomial.rootSet_def, Finset.coe_sort_coe, Fintype.card_coe, Polynomial.natDegree_eq_card_roots hSplit]
    exact Multiset.toFinset_card_le _
  let lift : AdjoinRoot P →ₐ[k] D := AdjoinRoot.liftHom P v (minpoly.aeval k v)
  have hInj : Function.Injective lift := by
    apply (RingHom.injective_iff_ker_eq_bot lift.toRingHom).mpr
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := P) z
    change (AdjoinRoot.liftHom P v (minpoly.aeval k v)) (AdjoinRoot.mk P q) = 0 at hz
    rw [AdjoinRoot.liftHom_mk] at hz
    exact Ideal.mem_bot.mpr (AdjoinRoot.mk_eq_zero.mpr (minpoly.dvd k v hz))
  let pb := AdjoinRoot.powerBasis hP.ne_zero
  letI : Module.Finite k (AdjoinRoot P) := pb.finite
  have hRankP : Module.finrank k (AdjoinRoot P) = P.natDegree := pb.finrank
  have hRankD : Module.finrank k D = n := by
    rw [← Module.finrank_baseChange (R := Ω), e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  have hDegLe : P.natDegree ≤ n := by
    rw [← hRankP, ← hRankD]
    exact LinearMap.finrank_le_finrank_of_injective (f := lift.toLinearMap) hInj
  have hEq : P.natDegree = n := le_antisymm hDegLe (hCard.trans hDeg)
  have hSep : P.Separable := (Polynomial.card_rootSet_eq_natDegree_iff_of_splits hP.ne_zero hSplit).mp
    (le_antisymm hDeg (hEq.symm ▸ hCard))
  have hSurj : Function.Surjective lift :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := lift.toLinearMap)
      (hRankP.trans (hEq.trans hRankD.symm))).mp hInj
  exact ⟨P, hP, hSep, ⟨AlgEquiv.ofBijective lift ⟨hInj, hSurj⟩⟩⟩

end

end EValuesFactorization
