import EValuesFactorization.DerivedAdjointFactorTensorStep
import EValuesFactorization.DerivedAdjointFactorGeneration
import EValuesFactorization.FiniteTensorFactorRange
import EValuesFactorization.FiniteTensorFactorSplit
import EValuesFactorization.HopfSubalgebraSup
import EValuesFactorization.HopfMapRangeDescent

/-! The finite product of distinct simple adjoint factors has the
literal coordinate inclusion into the ambient Hopf algebra. -/
namespace EValuesFactorization.DerivedAdjointMatrixImage

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

universe u w

variable {k H : Type u} {ι : Type} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H]
  [Fintype ι] [DecidableEq ι]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1
local notation "Atoms" => {I : LieIdeal k 𝔰 // IsAtom I}

omit [CharZero k] [Algebra.FiniteType k H] [IsAlgClosed k] [IsDomain H] in
private theorem simpleFactorBase_fg (M : DerivedAdjointMatrixImage k H ι)
    (I : Atoms) {d : ℕ} (b : Basis (Fin d) k I.val) :
    (M.simpleFactorBase I.val b).FG :=
  Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩

set_option maxHeartbeats 1500000 in
private theorem simpleFactorTensorLift_induction_step
    (M : DerivedAdjointMatrixImage k H ι) (hSplit : IsCompl 𝔰 (center k 𝔤))
    {J : Type w} [Fintype J] [DecidableEq J] (p : J → Atoms) (hp : Injective p)
    (d : J → ℕ) (b : ∀ j, Basis (Fin (d j)) k (p j).val) (j : J)
    (hRest : Injective (finiteTensorLift fun i : {i : J // i ≠ j} =>
      (M.simpleFactorBase (p i.val).val (b i.val)).val)) :
    Injective (finiteTensorLift fun i : J => (M.simpleFactorBase (p i).val (b i)).val) := by
  let F (i : J) : Subalgebra k H := M.simpleFactorBase (p i).val (b i)
  let B := {i : J // i ≠ j}
  let D : Subalgebra k H := ⨆ i : B, F i.val
  let hD : IsHopfSubalgebra D := isHopfSubalgebra_iSup _
    fun i : B => M.simpleFactorBase_isHopf (p i.val).val (p i.val).property (b i.val)
  let hF := M.simpleFactorBase_isHopf (p j).val (p j).property (b j)
  letI := hD.hopfAlgebra
  letI := hF.hopfAlgebra
  letI : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp
    (subalgebra_fg_iSup _ fun i : B => M.simpleFactorBase_fg (p i.val) (b i.val))
  have hDist (i : B) : (p i.val).val ≠ (p j).val := by
    intro h
    exact i.property (hp (Subtype.ext h))
  have hProd : Injective (Algebra.TensorProduct.productMap (F j).val D.val) :=
    M.simpleFactorTensorLift_injective hSplit (p j).val (p j).property (b j)
      (fun i : B => p i.val) hDist (fun i => d i.val) (fun i => b i.val) D hD rfl
  let r : (⨂[k] i : B, F i.val) →ₐ[k] H := finiteTensorLift fun i : B => (F i.val).val
  have hr : r.range = D := by
    rw [finiteTensorLift_range]
    exact iSup_congr fun i => (F i.val).range_val
  let s := r.codRestrict D fun x => hr ▸ (show r x ∈ r.range from ⟨x, rfl⟩)
  have hs : Injective s := fun x y h => hRest (congrArg (fun z : D => (z : H)) h)
  let f := Algebra.TensorProduct.map (AlgHom.id k (F j)) s
  have hf : Injective f := tensorAlgHom_injective _ _ injective_id hs
  have hComp : (Algebra.TensorProduct.productMap (F j).val D.val).comp f =
      Algebra.TensorProduct.productMap (F j).val r := by
    apply Algebra.TensorProduct.ext'
    intro a c
    change (Algebra.TensorProduct.productMap (F j).val D.val)
      (Algebra.TensorProduct.map (AlgHom.id k (F j)) s (a ⊗ₜ[k] c)) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hLift : Injective (Algebra.TensorProduct.productMap (F j).val r) := by
    rw [← hComp]
    exact hProd.comp hf
  have hSplit' := finiteTensorLift_factorSplit (fun i : J => (F i).val) j
  rw [← hSplit']
  exact hLift.comp (finiteTensorFactorSplit (A := fun i : J => F i) j).injective

set_option maxHeartbeats 1000000 in
/-- The finite tensor product of distinct simple adjoint factor
coordinates embeds in the original Hopf algebra by multiplication. -/
theorem simpleFactorFiniteTensorLift_injective
    (M : DerivedAdjointMatrixImage k H ι) (hSplit : IsCompl 𝔰 (center k 𝔤))
    {J : Type w} [Fintype J] [DecidableEq J] (p : J → Atoms) (hp : Injective p)
    (d : J → ℕ) (b : ∀ j, Basis (Fin (d j)) k (p j).val) :
    Injective (finiteTensorLift fun i : J => (M.simpleFactorBase (p i).val (b i)).val) := by
  suffices hh : ∀ n (J : Type w) [Fintype J] [DecidableEq J], Fintype.card J = n →
      ∀ (p : J → Atoms), Injective p → ∀ (d : J → ℕ)
      (b : ∀ j, Basis (Fin (d j)) k (p j).val),
      Injective (finiteTensorLift fun i : J => (M.simpleFactorBase (p i).val (b i)).val) by
    exact hh (Fintype.card J) J rfl p hp d b
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ _ hJ p hp d b
    rcases isEmpty_or_nonempty J with hEmpty | hNonempty
    · letI := hEmpty
      exact finiteTensorLift_injective_of_isEmpty _
    · let j : J := Classical.choice hNonempty
      let B := {i : J // i ≠ j}
      have hB : Fintype.card B < n :=
        hJ ▸ Fintype.card_subtype_lt (x := j) (not_not_intro rfl)
      have hRest := ih (Fintype.card B) hB B rfl (fun i : B => p i.val)
        (hp.comp Subtype.val_injective) (fun i => d i.val) (fun i => b i.val)
      exact M.simpleFactorTensorLift_induction_step hSplit p hp d b j hRest

/-- All the simple coordinate factors multiply onto the prescribed literal
adjoint algebra, with the original inclusion on every factor. -/
theorem exists_literalAdjointFactorCharts {D : Type u} [CommRing D] [HopfAlgebra k D]
    [Fintype Atoms] [DecidableEq Atoms]
    (M : DerivedAdjointMatrixImage k H ι) (hSplit : IsCompl 𝔰 (center k 𝔤))
    (i : D →ₐc[k] H) (hi : Injective i) (hRange : (i : D →ₐ[k] H).range = M.base)
    (d : Atoms → ℕ) (b : ∀ a, Basis (Fin (d a)) k a.val) :
    let L (a : Atoms) := M.simpleFactorBase a.val (b a)
    letI (a : Atoms) : HopfAlgebra k (L a) := (M.simpleFactorBase_isHopf a.val a.property (b a)).hopfAlgebra
    ∃ u : ∀ a, L a →ₐc[k] D,
      (∀ a, i.comp (u a) = (M.simpleFactorBase_isHopf a.val a.property (b a)).bialgHom) ∧
      (∀ a, Injective (u a)) ∧
      Bijective (finiteTensorLift (fun a => (u a : L a →ₐ[k] D))) := by
  let L (a : Atoms) := M.simpleFactorBase a.val (b a)
  let hL (a : Atoms) : IsHopfSubalgebra (L a) := M.simpleFactorBase_isHopf a.val a.property (b a)
  letI (a : Atoms) : HopfAlgebra k (L a) := (hL a).hopfAlgebra
  have hFactor (a : Atoms) : ∃ u : L a →ₐc[k] D,
      i.comp u = (hL a).bialgHom ∧ Injective u := by
    have hLe : ((hL a).bialgHom : L a →ₐ[k] H).range ≤ (i : D →ₐ[k] H).range := by
      rw [hRange]
      rintro _ ⟨x, rfl⟩
      exact M.simpleFactorBase_le a.val (b a) x.property
    obtain ⟨u, hEq, hInj, _⟩ := exists_hopfFactor_of_range_le (hL a).bialgHom i hi hLe
    exact ⟨u, hEq, hInj Subtype.val_injective⟩
  choose u hu huInj using hFactor
  let m : (⨂[k] a, L a) →ₐ[k] D := finiteTensorLift (fun a => (u a : L a →ₐ[k] D))
  let t : (⨂[k] a, L a) →ₐ[k] H := finiteTensorLift (fun a => (L a).val)
  have hComp : (i : D →ₐ[k] H).comp m = t := by
    apply PiTensorProduct.algHom_ext
    intro a
    apply AlgHom.ext
    intro x
    change i (m (PiTensorProduct.singleAlgHom a x)) = t (PiTensorProduct.singleAlgHom a x)
    have hm := finiteTensorLift_single (R := k) (A := fun a => ↥(L a))
      (fun j => (u j : L j →ₐ[k] D)) a x
    have ht := finiteTensorLift_single (R := k) (A := fun a => ↥(L a)) (fun j => (L j).val) a x
    exact (congrArg i hm).trans ((DFunLike.congr_fun (hu a) x).trans ht.symm)
  have hRangeT : t.range = (i : D →ₐ[k] H).range := by
    rw [finiteTensorLift_range, hRange, ← M.simpleFactorBase_iSup d b]
    exact iSup_congr fun a => (L a).range_val
  have hInjT : Injective t :=
    M.simpleFactorFiniteTensorLift_injective hSplit id injective_id d b
  refine ⟨u, hu, huInj, ?_, ?_⟩
  · intro x y hxy
    apply hInjT
    rw [← hComp]
    exact congrArg i hxy
  · intro x
    have hx : i x ∈ t.range := hRangeT.symm ▸ (show i x ∈ (i : D →ₐ[k] H).range from ⟨x, rfl⟩)
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, hi ((AlgHom.congr_fun hComp z).trans hz)⟩

end
end EValuesFactorization.DerivedAdjointMatrixImage
