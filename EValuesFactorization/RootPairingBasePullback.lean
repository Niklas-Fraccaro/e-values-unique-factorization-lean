import Mathlib.LinearAlgebra.RootSystem.Base

/-! Compatible equivalences on roots and coroots pull back a chosen base. -/

namespace EValuesFactorization

noncomputable section

open Function

variable {k ι ι' M M' N N' : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']

private theorem linearIndependent_preimage_of_linearEquiv
    (e : ι ≃ ι') (f : M ≃ₗ[k] M') (S : Set ι') (a : ι → M) (b : ι' → M')
    (h : ∀ i, f (a i) = b (e i))
    (hb : LinearIndependent k (fun j : S => b j.val)) :
    LinearIndependent k (fun i : e ⁻¹' S => a i.val) := by
  let j : (e ⁻¹' S : Set ι) → S := fun i => ⟨e i.val, i.prop⟩
  have hj : Injective j := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  apply LinearIndependent.of_comp f.toLinearMap
  have heq : f.toLinearMap ∘ (fun i : e ⁻¹' S => a i.val) =
      (fun j : S => b j.val) ∘ j := funext fun i => h i.val
  rw [heq]
  exact hb.comp j hj

private theorem rootCone_mem_of_linearEquiv
    (e : ι ≃ ι') (f : M ≃ₗ[k] M') (S : Set ι') (a : ι → M) (b : ι' → M')
    (h : ∀ i, f (a i) = b (e i)) {x : M'}
    (hx : x ∈ AddSubmonoid.closure (b '' S)) :
    f.symm x ∈ AddSubmonoid.closure (a '' (e ⁻¹' S)) := by
  have hLe : AddSubmonoid.closure (b '' S) ≤
      (AddSubmonoid.closure (a '' (e ⁻¹' S))).comap f.symm.toLinearMap.toAddMonoidHom := by
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change f.symm (b j) ∈ AddSubmonoid.closure (a '' (e ⁻¹' S))
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [← h, f.symm_apply_apply]
    exact AddSubmonoid.subset_closure ⟨i, hj, rfl⟩
  exact hLe hx

/-- Pull back a specified base under compatible equivalences of root indices
and of their root and coroot vectors. -/
def pullbackRootPairingBase {P : RootPairing ι k M N} {Q : RootPairing ι' k M' N'}
    (e : ι ≃ ι') (f : M ≃ₗ[k] M') (g : N ≃ₗ[k] N')
    (hf : ∀ i, f (P.root i) = Q.root (e i))
    (hg : ∀ i, g (P.coroot i) = Q.coroot (e i)) (b : Q.Base) : P.Base where
  support := e ⁻¹' b.support
  linInd_root := linearIndependent_preimage_of_linearEquiv e f b.support P.root Q.root hf b.linInd_root
  linInd_coroot := linearIndependent_preimage_of_linearEquiv e g b.support P.coroot Q.coroot hg b.linInd_coroot
  root_mem_or_neg_mem i := by
    rcases b.root_mem_or_neg_mem (e i) with h | h
    · left
      have h' := rootCone_mem_of_linearEquiv e f b.support P.root Q.root hf h
      rwa [← hf i, f.symm_apply_apply] at h'
    · right
      have h' := rootCone_mem_of_linearEquiv e f b.support P.root Q.root hf h
      have hNeg : f.symm (-Q.root (e i)) = -P.root i := by
        calc
          _ = -f.symm (Q.root (e i)) := map_neg f.symm _
          _ = _ := by rw [← hf i, f.symm_apply_apply]
      rwa [hNeg] at h'
  coroot_mem_or_neg_mem i := by
    rcases b.coroot_mem_or_neg_mem (e i) with h | h
    · left
      have h' := rootCone_mem_of_linearEquiv e g b.support P.coroot Q.coroot hg h
      rwa [← hg i, g.symm_apply_apply] at h'
    · right
      have h' := rootCone_mem_of_linearEquiv e g b.support P.coroot Q.coroot hg h
      have hNeg : g.symm (-Q.coroot (e i)) = -P.coroot i := by
        calc
          _ = -g.symm (Q.coroot (e i)) := map_neg g.symm _
          _ = _ := by rw [← hg i, g.symm_apply_apply]
      rwa [hNeg] at h'

/-- The simple roots of a pulled-back base have the original indices. -/
def pullbackRootPairingBaseSupportEquiv {P : RootPairing ι k M N} {Q : RootPairing ι' k M' N'}
    (e : ι ≃ ι') (f : M ≃ₗ[k] M') (g : N ≃ₗ[k] N')
    (hf : ∀ i, f (P.root i) = Q.root (e i))
    (hg : ∀ i, g (P.coroot i) = Q.coroot (e i)) (b : Q.Base) :
    (pullbackRootPairingBase e f g hf hg b).support ≃ b.support where
  toFun i := ⟨e i.val, i.prop⟩
  invFun j := ⟨e.symm j.val, by
    change e (e.symm j.val) ∈ b.support
    rw [e.apply_symm_apply]
    exact j.prop⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv j := Subtype.ext (e.apply_symm_apply j.val)

end

end EValuesFactorization
