import EValuesFactorization.FiniteTensorBaseChange
import EValuesFactorization.HopfTensorProductLift
import EValuesFactorization.FiniteKernelLiftUniqueness
import Mathlib.Data.List.Nodup

/-! Multiplication of finite cover factors from compatible maps in both directions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k D : Type} {I : Type*} [Field k] [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i, CommRing (A i)] [∀ i, HopfAlgebra k (A i)]
  [CommRing D] [HopfAlgebra k D]

private theorem ext_of_finiteTensorLift_surjective {S : Type} [CommRing S] [Algebra k S]
    (u : ∀ i, A i →ₐc[k] D)
    (hu : Surjective (finiteTensorLift (fun i => (u i : A i →ₐ[k] D))))
    {f g : D →ₐ[k] S}
    (h : ∀ i, f.comp (u i : A i →ₐ[k] D) = g.comp (u i : A i →ₐ[k] D)) : f = g := by
  let m := finiteTensorLift (fun i => (u i : A i →ₐ[k] D))
  have hm : f.comp m = g.comp m := by
    apply PiTensorProduct.algHom_ext
    intro i
    ext x
    change f (m (PiTensorProduct.singleAlgHom i x)) = g (m (PiTensorProduct.singleAlgHom i x))
    rw [finiteTensorLift_single]
    exact AlgHom.congr_fun (h i) x
  ext y
  obtain ⟨x, rfl⟩ := hu y
  exact AlgHom.congr_fun hm x

/-- The projections of a product are Hopf maps. On every other factor
they are the scalar map composed with the counit. -/
theorem exists_finiteHopfProductProjections
    (u : ∀ i, A i →ₐc[k] D)
    (hu : Bijective (finiteTensorLift (fun i => (u i : A i →ₐ[k] D)))) :
    ∃ π : ∀ i, D →ₐc[k] A i,
      (∀ i, (π i).comp (u i) = BialgHom.id k (A i)) ∧
      ∀ i j, i ≠ j → (π i).comp (u j) =
        (scalarHopfMap (k := k) (A i)).comp (Bialgebra.counitBialgHom k (A j)) := by
  let e : (⨂[k] i, A i) ≃ₐ[k] D := AlgEquiv.ofBijective _ hu
  have hOne (i : I) : ∃ p : D →ₐc[k] A i,
      p.comp (u i) = BialgHom.id k (A i) ∧
      ∀ j, i ≠ j → p.comp (u j) =
        (scalarHopfMap (k := k) (A i)).comp (Bialgebra.counitBialgHom k (A j)) := by
    let g (j : I) : A j →ₐc[k] A i :=
      if h : j = i then h ▸ BialgHom.id k (A j)
      else (scalarHopfMap (k := k) (A i)).comp (Bialgebra.counitBialgHom k (A j))
    let p := (finiteTensorLift (fun j => (g j : A j →ₐ[k] A i))).comp e.symm.toAlgHom
    have hp (j : I) : p.comp (u j : A j →ₐ[k] D) = (g j : A j →ₐ[k] A i) := by
      ext x
      have h : e (PiTensorProduct.singleAlgHom j x) = u j x := finiteTensorLift_single _ j x
      change finiteTensorLift (fun j => (g j : A j →ₐ[k] A i)) (e.symm (u j x)) = g j x
      rw [← h, e.symm_apply_apply]
      exact finiteTensorLift_single (fun j => (g j : A j →ₐ[k] A i)) j x
    have hε : (Bialgebra.counitAlgHom k (A i)).comp p = Bialgebra.counitAlgHom k D := by
      apply ext_of_finiteTensorLift_surjective u hu.2
      intro j
      rw [AlgHom.comp_assoc, hp, BialgHomClass.counitAlgHom_comp, BialgHomClass.counitAlgHom_comp]
    have hΔ : (Algebra.TensorProduct.map p p).comp (Bialgebra.comulAlgHom k D) =
        (Bialgebra.comulAlgHom k (A i)).comp p := by
      apply ext_of_finiteTensorLift_surjective u hu.2
      intro j
      rw [AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom (u j),
        ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hp,
        BialgHomClass.map_comp_comulAlgHom (g j), AlgHom.comp_assoc, hp]
    let p' := BialgHom.ofAlgHom p (congrArg AlgHom.toLinearMap hε) (congrArg AlgHom.toLinearMap hΔ)
    have hp' (j : I) : p'.comp (u j) = g j := BialgHom.coe_algHom_injective (hp j)
    exact ⟨p', by simpa only [g, dif_pos rfl] using hp' i, fun j hij => by
      simpa only [g, dif_neg hij.symm] using hp' j⟩
  choose π hπ hπ' using hOne
  exact ⟨π, hπ, hπ'⟩

variable {P : Type} {U : I → Type} [IsAlgClosed k]
  [∀ i, CommRing (U i)] [∀ i, HopfAlgebra k (U i)] [∀ i, IsDomain (U i)]
  [CommRing P] [HopfAlgebra k P] [IsDomain P]

set_option maxHeartbeats 2200000 in
/-- Compatible lifts of the inclusions and projections of a finite Hopf
product give inverse tensor coordinates for a finite-kernel cover. -/
theorem finiteTensorLift_bijective_of_coverLifts
    (u : ∀ i, A i →ₐc[k] D)
    (hu : Surjective (finiteTensorLift (fun i => (u i : A i →ₐ[k] D))))
    (π : ∀ i, D →ₐc[k] A i)
    (hπ : ∀ i, (π i).comp (u i) = BialgHom.id k (A i))
    (hπ' : ∀ i j, i ≠ j → (π i).comp (u j) =
      (scalarHopfMap (k := k) (A i)).comp (Bialgebra.counitBialgHom k (A j)))
    (j : ∀ i, A i →ₐc[k] U i) [∀ i, Module.Finite k (U i ⧸ hopfKernelIdeal (j i))]
    (q : D →ₐc[k] P) [Module.Finite k (P ⧸ hopfKernelIdeal q)]
    (g : ∀ i, U i →ₐc[k] P) (r : ∀ i, P →ₐc[k] U i)
    (hg : ∀ i, (g i).comp (j i) = q.comp (u i))
    (hr : ∀ i, (r i).comp q = (j i).comp (π i)) :
    Bijective (finiteTensorLift (fun i => (g i : U i →ₐ[k] P))) := by
  have hComp (i l : I) : ((r i).comp (g l)).comp (j l) =
      (j i).comp ((π i).comp (u l)) := by
    rw [BialgHom.comp_assoc, hg, ← BialgHom.comp_assoc, hr, BialgHom.comp_assoc]
  have hSame (i : I) : (r i).comp (g i) = BialgHom.id k (U i) := by
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel (j i)
    rw [hComp, hπ, BialgHom.comp_id, BialgHom.id_comp]
  have hOther (i l : I) (hil : i ≠ l) : (r i).comp (g l) =
      (scalarHopfMap (k := k) (U i)).comp (Bialgebra.counitBialgHom k (U l)) := by
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel (j l)
    rw [hComp, hπ' i l hil]
    ext x
    change (j i : A i →ₐ[k] U i) (algebraMap k (A i) (Bialgebra.counitAlgHom k (A l) x)) =
      algebraMap k (U i) (Bialgebra.counitAlgHom k (U l) (j l x))
    rw [(j i : A i →ₐ[k] U i).commutes]
    exact congrArg _ (AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp (j l)) x).symm
  let T := ⨂[k] i, U i
  let inc (i : I) : U i →ₐ[k] T := PiTensorProduct.singleAlgHom (R := k) (A := U) i
  let F : T →ₐ[k] P := finiteTensorLift (R := k) (A := U) (fun i => (g i : U i →ₐ[k] P))
  have hF (i : I) (x : U i) : F (inc i x) = g i x :=
    finiteTensorLift_single (R := k) (A := U) (fun l => (g l : U l →ₐ[k] P)) i x
  letI : Group (P →ₐ[k] T) := hopfPointGroup
  letI (i : I) : Group (U i →ₐ[k] T) := hopfPointGroup
  let w (i : I) : P →ₐ[k] T := (inc i).comp (r i : P →ₐ[k] U i)
  let L : List I := (Finset.univ : Finset I).toList
  let s : P →ₐ[k] T := (L.map w).prod
  have hs (i : I) : s.comp (g i : U i →ₐ[k] P) = inc i := by
    let pre := hopfPointPrecompose (A := T) (g i)
    have hdiag : pre (w i) = inc i := by
      ext x
      change inc i ((r i) (g i x)) = inc i x
      exact congrArg (inc i) (DFunLike.congr_fun (hSame i) x)
    have hoff (l : I) (hli : l ≠ i) : pre (w l) = 1 := by
      ext x
      change inc l ((r l) (g i x)) = algebraMap k T (Bialgebra.counitAlgHom k (U i) x)
      rw [show (r l) (g i x) = algebraMap k (U l) (Bialgebra.counitAlgHom k (U i) x)
        from DFunLike.congr_fun (hOther l i hli) x]
      exact (inc l).commutes _
    have hL : L.count i = 1 := List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [L])
    change pre ((L.map w).prod) = inc i
    rw [map_list_prod, List.map_map, List.prod_map_eq_pow_single i (pre ∘ w)
      (fun l hl _ => hoff l hl), hL, pow_one]
    exact hdiag
  have hLeft : s.comp F = AlgHom.id k T := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change s (F (inc i x)) = inc i x
    rw [hF]
    exact AlgHom.congr_fun (hs i) x
  let ε := Bialgebra.counitAlgHom k P
  have hε (i : I) : (ε.comp F).comp (w i) = ε := by
    have hFi : F.comp (inc i) = (g i : U i →ₐ[k] P) := AlgHom.ext (hF i)
    rw [show w i = (inc i).comp (r i : P →ₐ[k] U i) from rfl, ← AlgHom.comp_assoc,
      AlgHom.comp_assoc ε F (inc i), hFi, BialgHomClass.counitAlgHom_comp,
      BialgHomClass.counitAlgHom_comp]
  have hPoint (l : List I) : (ε.comp F).comp (l.map w).prod = ε := by
    induction l with
    | nil => exact AlgHom.ext fun x => (ε.comp F).commutes (Bialgebra.counitAlgHom k P x)
    | cons i l ih =>
      change (ε.comp F).comp (hopfPointMul (w i) (l.map w).prod) = ε
      rw [hopfPointMul_postcompose, hε, ih]
      exact hopfPointMul_one_left (hopfPointOne : P →ₐ[k] k)
  have hBase : (F.comp s).comp (q : D →ₐ[k] P) = (AlgHom.id k P).comp (q : D →ₐ[k] P) := by
    apply ext_of_finiteTensorLift_surjective u hu
    intro i
    ext x
    change F (s (q (u i x))) = q (u i x)
    have h : g i (j i x) = q (u i x) := DFunLike.congr_fun (hg i) x
    rw [← h, show s (g i (j i x)) = inc i (j i x) from AlgHom.congr_fun (hs i) _, hF]
  have hRight : F.comp s = AlgHom.id k P :=
    pointed_maps_eq_of_agree_mod_finiteHopfKernel q ε (F.comp s) (AlgHom.id k P)
      (by simpa only [s, AlgHom.comp_assoc, AlgHom.comp_id] using hPoint L) hBase
  exact (AlgEquiv.ofAlgHom F s hRight hLeft).bijective

end

end EValuesFactorization
