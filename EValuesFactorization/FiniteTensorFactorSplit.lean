import EValuesFactorization.FiniteTensorBaseChange

/-! Splitting off one designated factor of a finite tensor product
commutes with the literal maps from all factors. -/

namespace EValuesFactorization

noncomputable section

open Function PiTensorProduct
open scoped TensorProduct

variable {k ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]

local notation "Rest[" j "]" => {i : ι // i ≠ j}
local notation "T" => (⨂[k] i, A i)

private abbrev remainingTensor (j : ι) := ⨂[k] i : Rest[j], A i.val

local notation "T'[" j "]" => remainingTensor (k := k) (A := A) j

private def splitFactor (j i : ι) : A i →ₐ[k] A j ⊗[k] T'[j] :=
  if h : i = j then by
    subst i
    exact Algebra.TensorProduct.includeLeft
  else
    Algebra.TensorProduct.includeRight.comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun r : Rest[j] => A r.val) ⟨i, h⟩)

omit [Fintype ι] in
private theorem splitFactor_same (j : ι) :
    splitFactor (k := k) (A := A) j j = Algebra.TensorProduct.includeLeft := by
  simp [splitFactor]

omit [Fintype ι] in
private theorem splitFactor_other (j : ι) (i : Rest[j]) :
    splitFactor (k := k) (A := A) j i.val =
      Algebra.TensorProduct.includeRight.comp
        (PiTensorProduct.singleAlgHom (R := k) (A := fun r : Rest[j] => A r.val) i) := by
  rcases i with ⟨i, hi⟩
  simp [splitFactor, hi]

set_option maxHeartbeats 2800000 in
/-- The finite tensor product splits into the chosen factor and the
tensor product of the remaining factors. -/
def finiteTensorFactorSplit (j : ι) : T ≃ₐ[k] A j ⊗[k] T'[j] := by
  let l := PiTensorProduct.singleAlgHom (R := k) (A := A) j
  let rightFactor (i : Rest[j]) : A i.val →ₐ[k] T :=
    PiTensorProduct.singleAlgHom (R := k) (A := A) i.val
  let r : T'[j] →ₐ[k] T := finiteTensorLift rightFactor
  have hr (i : Rest[j]) (a : A i.val) :
      r (PiTensorProduct.singleAlgHom (R := k) (A := fun z : Rest[j] => A z.val) i a) = rightFactor i a :=
    finiteTensorLift_single rightFactor i a
  let f : T →ₐ[k] A j ⊗[k] T'[j] := finiteTensorLift (splitFactor j)
  let g : A j ⊗[k] T'[j] →ₐ[k] T := Algebra.TensorProduct.productMap l r
  let L : A j →ₐ[k] A j ⊗[k] T'[j] := Algebra.TensorProduct.includeLeft
  let R : T'[j] →ₐ[k] A j ⊗[k] T'[j] := Algebra.TensorProduct.includeRight
  have hgL : g.comp L = l := by
    apply AlgHom.ext
    intro a
    change l a * r 1 = l a
    rw [map_one, mul_one]
  have hgR : g.comp R = r := by
    apply AlgHom.ext
    intro b
    change l 1 * r b = r b
    rw [map_one, one_mul]
  have hfL : f.comp l = L := by
    apply AlgHom.ext
    intro a
    change finiteTensorLift (splitFactor j) (PiTensorProduct.singleAlgHom j a) = L a
    rw [finiteTensorLift_single, splitFactor_same]
  have hfR : f.comp r = R := by
    apply PiTensorProduct.algHom_ext
    intro j'
    apply AlgHom.ext
    intro a
    change f (r (PiTensorProduct.singleAlgHom j' a)) = R (PiTensorProduct.singleAlgHom j' a)
    rw [hr]
    change finiteTensorLift (splitFactor (k := k) (A := A) j)
      (PiTensorProduct.singleAlgHom (R := k) (A := A) j'.val a) = _
    exact (finiteTensorLift_single (splitFactor (k := k) (A := A) j) j'.val a).trans
      (AlgHom.congr_fun (splitFactor_other (k := k) (A := A) j j') a)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Algebra.TensorProduct.ext
    · change (f.comp g).comp L = (AlgHom.id _ _).comp L
      rw [AlgHom.comp_assoc, hgL, hfL, AlgHom.id_comp]
    · change (f.comp g).comp R = (AlgHom.id _ _).comp R
      rw [AlgHom.comp_assoc, hgR, hfR, AlgHom.id_comp]
  · apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro a
    change g (finiteTensorLift (splitFactor j) (PiTensorProduct.singleAlgHom i a)) =
      PiTensorProduct.singleAlgHom i a
    rw [finiteTensorLift_single]
    by_cases h : i = j
    · subst i
      rw [splitFactor_same]
      exact AlgHom.congr_fun hgL a
    · let j' : Rest[j] := ⟨i, h⟩
      have he := AlgHom.congr_fun (splitFactor_other (k := k) (A := A) j j') a
      change splitFactor (k := k) (A := A) j i a =
        R (PiTensorProduct.singleAlgHom (R := k) (A := fun z : Rest[j] => A z.val) j' a) at he
      rw [he]
      exact (AlgHom.congr_fun hgR
        (PiTensorProduct.singleAlgHom (R := k) (A := fun i : Rest[j] => A i.val) j' a)).trans (hr j' a)

set_option maxHeartbeats 650000 in
@[simp]
theorem finiteTensorFactorSplit_same (j : ι) (a : A j) :
    finiteTensorFactorSplit (k := k) (A := A) j (PiTensorProduct.singleAlgHom (R := k) (A := A) j a) =
      (Algebra.TensorProduct.includeLeft : A j →ₐ[k] A j ⊗[k] T'[j]) a := by
  change finiteTensorLift (splitFactor (k := k) (A := A) j)
    (PiTensorProduct.singleAlgHom (R := k) (A := A) j a) = _
  rw [finiteTensorLift_single, splitFactor_same (k := k) (A := A)]

set_option maxHeartbeats 650000 in
@[simp]
theorem finiteTensorFactorSplit_other (j : ι) (i : Rest[j]) (a : A i.val) :
    finiteTensorFactorSplit (k := k) (A := A) j (PiTensorProduct.singleAlgHom (R := k) (A := A) i.val a) =
      (Algebra.TensorProduct.includeRight : T'[j] →ₐ[k] A j ⊗[k] T'[j])
        (PiTensorProduct.singleAlgHom (R := k) (A := fun z : Rest[j] => A z.val) i a) := by
  change finiteTensorLift (splitFactor (k := k) (A := A) j)
    (PiTensorProduct.singleAlgHom (R := k) (A := A) i.val a) = _
  rw [finiteTensorLift_single, splitFactor_other (k := k) (A := A) j i]
  rfl

/-- Splitting off a factor commutes with the algebra map determined by
the original family of factor maps. -/
theorem finiteTensorLift_factorSplit {D : Type*} [CommRing D] [Algebra k D]
    (f : ∀ i, A i →ₐ[k] D) (j : ι) :
    (Algebra.TensorProduct.productMap (f j) (finiteTensorLift fun i : Rest[j] => f i.val)).comp
        (finiteTensorFactorSplit (k := k) (A := A) j).toAlgHom = finiteTensorLift f := by
  apply PiTensorProduct.algHom_ext
  intro i
  apply AlgHom.ext
  intro a
  change (Algebra.TensorProduct.productMap (f j) (finiteTensorLift fun i : Rest[j] => f i.val))
      (finiteTensorFactorSplit (k := k) (A := A) j (PiTensorProduct.singleAlgHom (R := k) (A := A) i a)) =
    finiteTensorLift f (PiTensorProduct.singleAlgHom (R := k) (A := A) i a)
  classical
  rw [finiteTensorLift_single]
  by_cases h : i = j
  · subst i
    rw [finiteTensorFactorSplit_same]
    change f j a * (finiteTensorLift fun i : Rest[j] => f i.val) 1 = f j a
    rw [map_one, mul_one]
  · let i' : Rest[j] := ⟨i, h⟩
    have he := finiteTensorFactorSplit_other (k := k) (A := A) j i' a
    change finiteTensorFactorSplit (k := k) (A := A) j (PiTensorProduct.singleAlgHom (R := k) (A := A) i a) =
      (Algebra.TensorProduct.includeRight : T'[j] →ₐ[k] A j ⊗[k] T'[j])
        (PiTensorProduct.singleAlgHom (R := k) (A := fun z : Rest[j] => A z.val) i' a) at he
    rw [he]
    change f j 1 * (finiteTensorLift fun i : Rest[j] => f i.val)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun z : Rest[j] => A z.val) i' a) = f i a
    rw [map_one, one_mul, finiteTensorLift_single]

end
end EValuesFactorization
