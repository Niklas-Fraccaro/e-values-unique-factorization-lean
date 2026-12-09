import EValuesFactorization.EmbeddedTensorFactorStages
import EValuesFactorization.FiniteTensorFactorRange
import EValuesFactorization.StageEmbeddingLimit

/-! Finite tensor coordinates in an exhaustive family of embedded products. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

variable {k C : Type} [Field k] [CommRing C] [Algebra k C]

section FactorInclusions

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : I → Type*} {D : J → Type*} [∀ i, CommRing (A i)] [∀ j, CommRing (D j)]
  [∀ i, Algebra k (A i)] [∀ j, Algebra k (D j)]

/-- The tensor map induced by placing factors at distinct indices is
injective when the unused factors have augmentations. -/
theorem finiteTensorLift_injective_of_factorEmbedding
    (f : I ↪ J) (e : ∀ i, A i ≃ₐ[k] D (f i)) (ε : ∀ j, D j →ₐ[k] k) :
    Injective (finiteTensorLift (fun i => (PiTensorProduct.singleAlgHom (f i)).comp (e i).toAlgHom)) := by
  classical
  let T := ⨂[k] i, A i
  let inverseAt (i : I) (j : J) (h : f i = j) : D j →ₐ[k] A i :=
    h ▸ (e i).symm.toAlgHom
  let g (j : J) : D j →ₐ[k] T :=
    if h : ∃ i, f i = j then
      (PiTensorProduct.singleAlgHom h.choose).comp
        (inverseAt h.choose j h.choose_spec)
    else (Algebra.ofId k T).comp (ε j)
  have hg (i : I) (x : A i) : g (f i) (e i x) = PiTensorProduct.singleAlgHom i x := by
    let h : ∃ j, f j = f i := ⟨i, rfl⟩
    dsimp only [g]
    rw [dif_pos h]
    have he (i' : I) (hi' : f i' = f i) :
        PiTensorProduct.singleAlgHom (R := k) (A := A) i' (inverseAt i' (f i) hi' (e i x)) =
          PiTensorProduct.singleAlgHom (R := k) (A := A) i x := by
      have hi : i' = i := f.injective hi'
      subst i'
      change PiTensorProduct.singleAlgHom i ((e i).symm (e i x)) = _
      rw [AlgEquiv.symm_apply_apply]
    exact he h.choose h.choose_spec
  let u := finiteTensorLift (fun i => (PiTensorProduct.singleAlgHom (f i)).comp (e i).toAlgHom)
  let v := finiteTensorLift g
  have hv : v.comp u = AlgHom.id k T := by
    apply PiTensorProduct.algHom_ext
    intro i
    ext x
    change v (u (PiTensorProduct.singleAlgHom i x)) = PiTensorProduct.singleAlgHom i x
    rw [finiteTensorLift_single]
    exact (finiteTensorLift_single g (f i) (e i x)).trans (hg i x)
  exact (show LeftInverse v u from AlgHom.congr_fun hv).injective

end FactorInclusions

section StageCharts

variable {P : Type} [CommRing P] [Algebra k P] {I : Type} [Fintype I] [DecidableEq I]
  {U : I → Type} [∀ i, CommRing (U i)] [∀ i, Algebra k (U i)]

/-- The product chart retains its multiplication map when each factor
is identified with its embedded coordinate subalgebra. -/
theorem finiteTensorChart_of_factorEquivs (v : P →ₐ[k] C) (l : ∀ i, U i →ₐ[k] P)
    (hb : Bijective (finiteTensorLift (R := k) (A := U) l))
    (S : I → Subalgebra k C) (m : ∀ i, U i ≃ₐ[k] S i)
    (hm : ∀ i x, (m i x : C) = v (l i x)) :
    ∃ K : (⨂[k] i, S i) ≃ₐ[k] P,
      v.comp K.toAlgHom = finiteTensorLift (R := k) (A := fun i => ↥(S i)) (fun i => (S i).val) := by
  let E : (⨂[k] i, U i) ≃ₐ[k] P := AlgEquiv.ofBijective _ hb
  let M : (⨂[k] i, S i) ≃ₐ[k] (⨂[k] i, U i) := finiteTensorCongr (fun i => (m i).symm)
  refine ⟨M.trans E, ?_⟩
  apply PiTensorProduct.algHom_ext
  intro i
  apply AlgHom.ext
  intro x
  let y := (m i).symm x
  change v (E (M (PiTensorProduct.singleAlgHom i x))) =
    finiteTensorLift (fun j => (S j).val) (PiTensorProduct.singleAlgHom i x)
  have hM : M (PiTensorProduct.singleAlgHom i x) = PiTensorProduct.singleAlgHom i y :=
    finiteTensorCongr_single (fun j => (m j).symm) i x
  have hE : E (PiTensorProduct.singleAlgHom i y) = l i y := finiteTensorLift_single l i y
  rw [hM, hE, finiteTensorLift_single, ← hm]
  exact congrArg Subtype.val ((m i).apply_symm_apply x)

end StageCharts

/-- The canonical multiplication of a finite subfamily of embedded
coordinate factors into their common ring. -/
def finiteSupportMultiplication {I : Type} (F : I → Subalgebra k C) (s : Finset I) :
    (⨂[k] i : s, F i.val) →ₐ[k] C := by
  classical
  exact finiteTensorLift fun i : s => (F i.val).val

open Classical in
private theorem finiteSupportMultiplication_single {I : Type} (F : I → Subalgebra k C)
    (s : Finset I) (i : s) (x : F i.val) :
    finiteSupportMultiplication F s
      (PiTensorProduct.singleAlgHom (R := k) (A := fun i : s => F i.val) i x) = (x : C) := by
  classical
  exact finiteTensorLift_single (fun i : s => (F i.val).val) i x

variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]

set_option maxHeartbeats 500000 in
/-- A finite family of embedded factors fits in a single stage.
Its canonical tensor multiplication is consequently injective. -/
theorem EmbeddedFactor.finiteTensorLift_injective
    (S : ∀ n, J n → Subalgebra k C)
    (hStep : ∀ n i, ∃ j, S (n + 1) j = S n i)
    (ε : ∀ n i, S n i →ₐ[k] k)
    (hTensor : ∀ n, Injective (finiteTensorLift (R := k) (A := fun i => ↥(S n i))
      (fun i => (S n i).val)))
    (s : Finset (EmbeddedFactor S)) :
    Injective (finiteSupportMultiplication (k := k) (fun i : EmbeddedFactor S => i.val) s) := by
  classical
  obtain ⟨n, hn⟩ := EmbeddedFactor.exists_stage_for_finset S hStep s
  choose f hf using fun i : s => hn i.val i.property
  have hInj : Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← hf a, ← hf b, h]
  let F : s ↪ J n := ⟨f, hInj⟩
  let e (i : s) : i.val.val ≃ₐ[k] S n (F i) :=
    Subalgebra.equivOfEq _ _ (congrArg Subtype.val (hf i)).symm
  let mFactors (i : s) : i.val.val →ₐ[k] (⨂[k] i, S n i) :=
    (PiTensorProduct.singleAlgHom (R := k) (A := fun j => ↥(S n j)) (F i)).comp (e i).toAlgHom
  let m : (⨂[k] i : s, i.val.val) →ₐ[k] (⨂[k] i, S n i) :=
    finiteTensorLift (R := k) (A := fun i : s => ↥(i.val.val)) mFactors
  let μ : (⨂[k] i : s, i.val.val) →ₐ[k] C :=
    finiteSupportMultiplication (k := k) (fun i : EmbeddedFactor S => i.val) s
  let a : (⨂[k] i, S n i) →ₐ[k] C :=
    finiteTensorLift (R := k) (A := fun i => ↥(S n i)) (fun i => (S n i).val)
  have hm : a.comp m = μ := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change a (m (PiTensorProduct.singleAlgHom i x)) =
      μ (PiTensorProduct.singleAlgHom i x)
    have h₁ : m (PiTensorProduct.singleAlgHom i x) =
        PiTensorProduct.singleAlgHom (F i) (e i x) :=
      finiteTensorLift_single (R := k) (A := fun i : s => ↥(i.val.val)) mFactors i x
    have h₂ : a (PiTensorProduct.singleAlgHom (F i) (e i x)) = (x : C) :=
      finiteTensorLift_single (R := k) (A := fun i => ↥(S n i)) (fun j => (S n j).val) (F i) (e i x)
    exact (congrArg a h₁).trans (h₂.trans (finiteSupportMultiplication_single _ _ i x).symm)
  have hmInj : Injective m :=
    finiteTensorLift_injective_of_factorEmbedding (k := k) (A := fun i : s => ↥(i.val.val))
      (D := fun i => ↥(S n i)) F e (ε n)
  have haInj : Injective a := hTensor n
  exact (congrArg (fun g : _ →ₐ[k] C => Injective g) hm).mp (haInj.comp hmInj)

/-- A ring realizes the tensor product with finite support when the
canonical finite multiplications are injective and exhaust it. -/
structure IsFiniteSupportTensor {I : Type} (F : I → Subalgebra k C) : Prop where
  injective : ∀ s, Injective (finiteSupportMultiplication F s)
  exhaustive : ∀ x : C, ∃ s y, finiteSupportMultiplication F s y = x

/-- Identify a finite-stage product tower with the finite-support tensor
of the actual coordinate subalgebras that occur in it. -/
theorem EmbeddedFactor.isFiniteSupportTensor
    (S : ∀ n, J n → Subalgebra k C)
    (hStep : ∀ n i, ∃ j, S (n + 1) j = S n i)
    (ε : ∀ n i, S n i →ₐ[k] k)
    (hTensor : ∀ n, Injective (finiteTensorLift (fun i => (S n i).val)))
    (hCover : ∀ x : C, ∃ n y, finiteTensorLift (fun i => (S n i).val) y = x) :
    IsFiniteSupportTensor (fun i : EmbeddedFactor S => i.val) := by
  classical
  refine ⟨fun s => EmbeddedFactor.finiteTensorLift_injective S hStep ε hTensor s, ?_⟩
  intro x
  obtain ⟨n, y, rfl⟩ := hCover x
  let s : Finset (EmbeddedFactor S) := Finset.univ.image (EmbeddedFactor.ofStage S n)
  let F (i : EmbeddedFactor S) := i.val
  have hMem (i : J n) : EmbeddedFactor.ofStage S n i ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let T := ⨂[k] i : s, F i.val
  let j (i : J n) : S n i →ₐ[k] T :=
    PiTensorProduct.singleAlgHom (R := k) (A := fun i : s => F i.val)
      (⟨EmbeddedFactor.ofStage S n i, hMem i⟩ : s)
  let z := finiteTensorLift j y
  refine ⟨s, z, ?_⟩
  have hComp : (finiteSupportMultiplication F s).comp (finiteTensorLift j) =
      finiteTensorLift (fun i => (S n i).val) := by
    apply PiTensorProduct.algHom_ext
    intro i
    ext a
    change finiteSupportMultiplication F s (finiteTensorLift j (PiTensorProduct.singleAlgHom i a)) =
      finiteTensorLift (fun i => (S n i).val) (PiTensorProduct.singleAlgHom i a)
    rw [finiteTensorLift_single, finiteTensorLift_single]
    change finiteTensorLift (fun i : s => (F i.val).val)
      (PiTensorProduct.singleAlgHom (⟨EmbeddedFactor.ofStage S n i, hMem i⟩ : s) a) = (a : C)
    exact finiteTensorLift_single _ _ _
  exact AlgHom.congr_fun hComp y

/-- Enlarging the support adds only unit coordinates in the new factors. -/
def finiteSupportInclusion {I : Type} (F : I → Subalgebra k C) {s t : Finset I} (h : s ⊆ t) :
    (⨂[k] i : s, F i.val) →ₐ[k] (⨂[k] i : t, F i.val) := by
  classical
  exact finiteTensorLift fun i : s =>
    PiTensorProduct.singleAlgHom (R := k) (A := fun i : t => F i.val) (⟨i.val, h i.property⟩ : t)

theorem finiteSupportMultiplication_comp_inclusion {I : Type} (F : I → Subalgebra k C)
    {s t : Finset I} (h : s ⊆ t) :
    (finiteSupportMultiplication F t).comp (finiteSupportInclusion F h) =
      finiteSupportMultiplication F s := by
  classical
  apply PiTensorProduct.algHom_ext
  intro i
  ext a
  change finiteSupportMultiplication F t (finiteTensorLift
    (fun j : s => PiTensorProduct.singleAlgHom (R := k) (A := fun i : t => F i.val) (⟨j.val, h j.property⟩ : t))
    (PiTensorProduct.singleAlgHom i a)) = finiteSupportMultiplication F s (PiTensorProduct.singleAlgHom i a)
  rw [finiteTensorLift_single]
  exact (finiteTensorLift_single (fun j : t => (F j.val).val) (⟨i.val, h i.property⟩ : t) a).trans
    (finiteTensorLift_single (fun j : s => (F j.val).val) i a).symm

/-- The canonical tensor description with finite support has the coproduct
universal property in commutative algebras. -/
theorem IsFiniteSupportTensor.existsUnique_lift {I S : Type} [CommRing S] [Algebra k S]
    {F : I → Subalgebra k C} (h : IsFiniteSupportTensor F) (f : ∀ i, F i →ₐ[k] S) :
    ∃! g : C →ₐ[k] S, ∀ i, g.comp (F i).val = f i := by
  classical
  let D (s : Finset I) := (finiteSupportMultiplication F s).range
  let E (s : Finset I) : (⨂[k] i : s, F i.val) ≃ₐ[k] D s :=
    AlgEquiv.ofInjective _ (h.injective s)
  let u (s : Finset I) : (⨂[k] i : s, F i.val) →ₐ[k] S := finiteTensorLift fun i : s => f i.val
  let φ (s : Finset I) : D s →ₐ[k] S := (u s).comp (E s).symm.toAlgHom
  have hMono : Monotone D := by
    intro s t hst x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨finiteSupportInclusion F hst y, ?_⟩
    exact AlgHom.congr_fun (finiteSupportMultiplication_comp_inclusion F hst) y
  have hComm {s t : Finset I} (hst : s ⊆ t) :
      (u t).comp (finiteSupportInclusion F hst) = u s := by
    apply PiTensorProduct.algHom_ext
    intro i
    ext x
    change u t (finiteSupportInclusion F hst (PiTensorProduct.singleAlgHom i x)) = _
    change u t (finiteTensorLift (fun j : s =>
      PiTensorProduct.singleAlgHom (R := k) (A := fun j : t => F j.val) (⟨j.val, hst j.property⟩ : t))
        (PiTensorProduct.singleAlgHom i x)) = u s (PiTensorProduct.singleAlgHom i x)
    rw [finiteTensorLift_single]
    exact (finiteTensorLift_single (fun j : t => f j.val) (⟨i.val, hst i.property⟩ : t) x).trans
      (finiteTensorLift_single (fun j : s => f j.val) i x).symm
  have hCompatible (s t : Finset I) (hst : D s ≤ D t) : φ s = (φ t).comp (Subalgebra.inclusion hst) := by
    ext x
    let a := (E s).symm x
    let b := (E t).symm (Subalgebra.inclusion hst x)
    let w := s ∪ t
    have hs : s ⊆ w := Finset.subset_union_left
    have ht : t ⊆ w := Finset.subset_union_right
    have ha : finiteSupportMultiplication F s a = (x : C) :=
      congrArg Subtype.val ((E s).apply_symm_apply x)
    have hb : finiteSupportMultiplication F t b = (x : C) :=
      congrArg Subtype.val ((E t).apply_symm_apply (Subalgebra.inclusion hst x))
    have hab : finiteSupportInclusion F hs a = finiteSupportInclusion F ht b :=
      h.injective w ((AlgHom.congr_fun (finiteSupportMultiplication_comp_inclusion F hs) a).trans
        (ha.trans (hb.symm.trans (AlgHom.congr_fun (finiteSupportMultiplication_comp_inclusion F ht) b).symm)))
    change u s a = u t b
    exact (AlgHom.congr_fun (hComm hs) a).symm.trans
      ((congrArg (u w) hab).trans (AlgHom.congr_fun (hComm ht) b))
  have hTop : (⊤ : Subalgebra k C) = ⨆ s, D s := by
    apply le_antisymm _ le_top
    intro x _
    obtain ⟨s, y, hy⟩ := h.exhaustive x
    exact le_iSup D s ⟨y, hy⟩
  let lift := Subalgebra.iSupLift D hMono.directed_le φ hCompatible ⊤ hTop
  let g := lift.comp (Subalgebra.topEquiv : (⊤ : Subalgebra k C) ≃ₐ[k] C).symm.toAlgHom
  have hg (s : Finset I) : g.comp (finiteSupportMultiplication F s) = u s := by
    apply AlgHom.ext
    intro x
    change lift (Subalgebra.inclusion (le_top : D s ≤ ⊤) (E s x)) = u s x
    rw [Subalgebra.iSupLift_inclusion D]
    change u s ((E s).symm (E s x)) = u s x
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨g, ?_, ?_⟩
  · intro i
    let s : Finset I := {i}
    let a : s := ⟨i, by simp [s]⟩
    ext x
    have hx : finiteSupportMultiplication F s (PiTensorProduct.singleAlgHom a x) = (x : C) :=
      finiteTensorLift_single (fun j : s => (F j.val).val) a x
    change g (x : C) = f i x
    rw [← hx]
    exact (AlgHom.congr_fun (hg s) (PiTensorProduct.singleAlgHom a x)).trans
      (finiteTensorLift_single (fun j : s => f j.val) a x)
  · intro g' hg'
    ext x
    obtain ⟨s, y, rfl⟩ := h.exhaustive x
    have he : g'.comp (finiteSupportMultiplication F s) = u s := by
      apply PiTensorProduct.algHom_ext
      intro i
      ext a
      change g' (finiteSupportMultiplication F s (PiTensorProduct.singleAlgHom i a)) =
        u s (PiTensorProduct.singleAlgHom i a)
      change g' (finiteTensorLift (fun j : s => (F j.val).val) (PiTensorProduct.singleAlgHom i a)) =
        finiteTensorLift (fun j : s => f j.val) (PiTensorProduct.singleAlgHom i a)
      rw [finiteTensorLift_single, finiteTensorLift_single]
      exact AlgHom.congr_fun (hg' i.val) a
    exact (AlgHom.congr_fun he y).trans (AlgHom.congr_fun (hg s) y).symm

end

end EValuesFactorization
