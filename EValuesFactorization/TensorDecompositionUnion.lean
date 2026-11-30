import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.RingTheory.TensorProduct.Basic

/-! Compatible tensor coordinates on a directed union give tensor coordinates on the whole
algebra, as used in Proposition 5. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

variable {k B C : Type*} [CommSemiring k] [CommSemiring B] [CommSemiring C]
  [Algebra k B] [Algebra k C]

/-- The map on tensor coordinates induced by inclusion of two right stages. -/
def tensorRightStageInclusion (B : Type*) [CommSemiring B] [Algebra k B]
    {S T : Subalgebra k C} (h : S ≤ T) : B ⊗[k] S →ₐ[B] B ⊗[k] T :=
  Algebra.TensorProduct.map (AlgHom.id B B) (Subalgebra.inclusion h)

/-- The map from the tensor coordinates of a right stage to the full tensor product. -/
def tensorRightStageMap (B : Type*) [CommSemiring B] [Algebra k B]
    (S : Subalgebra k C) : B ⊗[k] S →ₐ[B] B ⊗[k] C :=
  Algebra.TensorProduct.map (AlgHom.id B B) S.val

@[simp]
theorem tensorRightStageMap_comp {S T : Subalgebra k C} (h : S ≤ T) :
    (tensorRightStageMap B T).comp (tensorRightStageInclusion B h) = tensorRightStageMap B S :=
  Algebra.TensorProduct.ext' fun _ _ => rfl

/-- Every tensor lies in the image of a right stage of an exhaustive directed family. -/
theorem tensorRightStageMap_cover {I : Type*} (D : I → Subalgebra k C)
    (hdir : Directed (· ≤ ·) D) (hcover : ∀ c : C, ∃ i, c ∈ D i) (x : B ⊗[k] C) :
    ∃ (i : I) (y : B ⊗[k] D i), tensorRightStageMap B (D i) y = x := by
  induction x using TensorProduct.induction_on with
  | zero =>
    obtain ⟨i, _⟩ := hcover 0
    exact ⟨i, 0, (tensorRightStageMap B (D i)).map_zero'⟩
  | tmul b c =>
    obtain ⟨i, hc⟩ := hcover c
    exact ⟨i, b ⊗ₜ[k] ⟨c, hc⟩, rfl⟩
  | add x y hx hy =>
    obtain ⟨i, a, ha⟩ := hx
    obtain ⟨j, b, hb⟩ := hy
    obtain ⟨l, hil, hjl⟩ := hdir i j
    let p := tensorRightStageInclusion B hil a
    let q := tensorRightStageInclusion B hjl b
    have hp : tensorRightStageMap B (D l) p = x :=
      (DFunLike.congr_fun (tensorRightStageMap_comp (B := B) hil) a).trans ha
    have hq : tensorRightStageMap B (D l) q = y :=
      (DFunLike.congr_fun (tensorRightStageMap_comp (B := B) hjl) b).trans hb
    exact ⟨l, p + q, ((tensorRightStageMap B (D l)).map_add' p q).trans
      (congrArg₂ (· + ·) hp hq)⟩

variable {E I : Type*} [CommSemiring E] [Algebra B E]
  (D : I → Subalgebra k C) (hdir : Directed (· ≤ ·) D) (hcover : ∀ c : C, ∃ i, c ∈ D i)
  (realize : ∀ i, (B ⊗[k] D i) →ₐ[B] E)
  (compat : ∀ (i j) (h : D i ≤ D j),
    (realize j).comp (tensorRightStageInclusion B h) = realize i)

/-- The compatible algebra maps on right tensor stages extend to the full tensor product. -/
def tensorMapOfDirectedUnion :
    {f : (B ⊗[k] C) →ₐ[B] E //
      ∀ i, f.comp (tensorRightStageMap B (D i)) = realize i} := by
  letI : Algebra k E := ((algebraMap B E).comp (algebraMap k B)).toAlgebra
  letI : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq' rfl
  letI : Nonempty I := ⟨(hcover 0).choose⟩
  have htop : (⊤ : Subalgebra k C) = ⨆ i, D i := by
    apply le_antisymm ?_ le_top
    intro x _
    obtain ⟨j, hj⟩ := hcover x
    exact le_iSup D j hj
  let stage (j : I) : D j →ₐ[k] E :=
    ((realize j).restrictScalars k).comp Algebra.TensorProduct.includeRight
  have stageCompat (j l : I) (h : D j ≤ D l) :
      stage j = (stage l).comp (Subalgebra.inclusion h) := by
    apply AlgHom.ext
    intro x
    exact (DFunLike.congr_fun (compat j l h) ((1 : B) ⊗ₜ[k] x)).symm
  let topMap := Subalgebra.iSupLift D hdir stage stageCompat ⊤ htop
  let g : C →ₐ[k] E := topMap.comp (Subalgebra.topEquiv : (⊤ : Subalgebra k C) ≃ₐ[k] C).symm
  let f : (B ⊗[k] C) →ₐ[B] E := Algebra.TensorProduct.lift
    (Algebra.ofId B E) g (fun b e => Algebra.commutes b (g e))
  refine ⟨f, fun j => Algebra.TensorProduct.ext' fun b x => ?_⟩
  have hg : g (x : C) = realize j ((1 : B) ⊗ₜ[k] x) := by
    change topMap (Subalgebra.inclusion (le_top : D j ≤ ⊤) x) = stage j x
    exact Subalgebra.iSupLift_inclusion D x le_top
  have hb : realize j (b ⊗ₜ[k] (1 : D j)) = algebraMap B E b := (realize j).commutes b
  have ht : (b ⊗ₜ[k] (1 : D j)) * ((1 : B) ⊗ₜ[k] x) = b ⊗ₜ[k] x := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change f (b ⊗ₜ[k] (x : C)) = realize j (b ⊗ₜ[k] x)
  calc
    f (b ⊗ₜ[k] (x : C)) = algebraMap B E b * g (x : C) := rfl
    _ = realize j (b ⊗ₜ[k] 1) * realize j ((1 : B) ⊗ₜ[k] x) := by rw [hb, hg]
    _ = realize j (b ⊗ₜ[k] x) :=
      ((realize j).map_mul' _ _).symm.trans (congrArg (realize j) ht)

/-- Compatible injective tensor charts for an exhaustive family assemble to a global
isomorphism of algebras over the left factor. -/
def tensorDecompositionOfDirectedUnion
    (inj : ∀ i, Function.Injective (realize i))
    (exhaustive : ∀ z : E, ∃ (i : I) (x : B ⊗[k] D i), realize i x = z) :
    (B ⊗[k] C) ≃ₐ[B] E := by
  let glued := tensorMapOfDirectedUnion D hdir hcover realize compat
  have stageEq (i : I) (a : B ⊗[k] D i) :
      glued.1 (tensorRightStageMap B (D i) a) = realize i a :=
    DFunLike.congr_fun (glued.2 i) a
  refine AlgEquiv.ofBijective glued.1 ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, a, ha⟩ := tensorRightStageMap_cover D hdir hcover x
    obtain ⟨j, b, hb⟩ := tensorRightStageMap_cover D hdir hcover y
    obtain ⟨l, hil, hjl⟩ := hdir i j
    let p := tensorRightStageInclusion B hil a
    let q := tensorRightStageInclusion B hjl b
    have hp : tensorRightStageMap B (D l) p = x :=
      (DFunLike.congr_fun (tensorRightStageMap_comp (B := B) hil) a).trans ha
    have hq : tensorRightStageMap B (D l) q = y :=
      (DFunLike.congr_fun (tensorRightStageMap_comp (B := B) hjl) b).trans hb
    have hl : realize l p = realize l q := by rw [← stageEq, ← stageEq, hp, hq, hxy]
    exact hp.symm.trans ((congrArg (tensorRightStageMap B (D l)) (inj l hl)).trans hq)
  · intro z
    obtain ⟨i, a, rfl⟩ := exhaustive z
    exact ⟨tensorRightStageMap B (D i) a, stageEq i a⟩

@[simp]
theorem tensorDecompositionOfDirectedUnion_apply_stage
    (inj : ∀ i, Function.Injective (realize i))
    (exhaustive : ∀ z : E, ∃ (i : I) (x : B ⊗[k] D i), realize i x = z)
    (i : I) (x : B ⊗[k] D i) :
    tensorDecompositionOfDirectedUnion D hdir hcover realize compat inj exhaustive
      (tensorRightStageMap B (D i) x) = realize i x :=
  DFunLike.congr_fun ((tensorMapOfDirectedUnion D hdir hcover realize compat).2 i) x

end

end EValuesFactorization
