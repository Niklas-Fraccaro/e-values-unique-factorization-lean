import EValuesFactorization.EtaleStageMorphisms
import EValuesFactorization.NormalLocalizedBaseChange

/-! Literal subrings of a tensor model obtained by restricting its left factor. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {R C D : Type} [CommRing R] [CommRing C] [CommRing D]
  {A : Subring R} [Algebra A C] [Algebra R D] (e : R ⊗[A] C ≃ₐ[R] D)

/-- The map from the tensor algebra at a stage to the chosen tensor model of the union. -/
def embeddedTensorStageMap (B : Subring R) (hAB : A ≤ B) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    B ⊗[A] C →+* D :=
  e.toRingEquiv.toRingHom.comp (subringTensorInclusion B hAB).toRingHom

theorem embeddedTensorStageMap_tmul (B : Subring R) (hAB : A ≤ B) (b : B) (c : C) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    embeddedTensorStageMap e B hAB (b ⊗ₜ[A] c) = e ((b : R) ⊗ₜ[A] c) := rfl

/-- The stage realized as a subring of the fixed tensor model. -/
def embeddedTensorStage (B : Subring R) (hAB : A ≤ B) : Subring D :=
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  (embeddedTensorStageMap e B hAB).range

/-- The original lower-stage scalars act through the canonical tensor inclusion. -/
instance embeddedTensorStageAlgebra (B : Subring R) (hAB : A ≤ B) :
    Algebra B (embeddedTensorStage e B hAB) :=
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  ((embeddedTensorStageMap e B hAB).rangeRestrict.comp
    (algebraMap B (B ⊗[A] C))).toAlgebra

theorem embeddedTensorStage_algebraMap_coe (B : Subring R) (hAB : A ≤ B) (b : B) :
    (algebraMap B (embeddedTensorStage e B hAB) b : D) = algebraMap R D (b : R) :=
  e.commutes (b : R)

theorem embeddedTensorStage_mono {B₁ B₂ : Subring R} {h₁ : A ≤ B₁} {h₂ : A ≤ B₂} (h : B₁ ≤ B₂) :
    embeddedTensorStage e B₁ h₁ ≤ embeddedTensorStage e B₂ h₂ := by
  letI : Algebra A B₁ := (Subring.inclusion h₁).toAlgebra
  letI : Algebra A B₂ := (Subring.inclusion h₂).toAlgebra
  let f : B₁ →ₐ[A] B₂ := { Subring.inclusion h with commutes' := fun _ => rfl }
  let g : (B₁ ⊗[A] C) →ₐ[A] (B₂ ⊗[A] C) := Algebra.TensorProduct.map f (AlgHom.id A C)
  have hg : (subringTensorInclusion B₂ h₂).comp g = subringTensorInclusion B₁ h₁ :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, congrArg e (AlgHom.congr_fun hg x)⟩

/-- The embedded tensor stages exhaust the given model. -/
theorem embeddedTensorStage_cover
    (B : ℕ → Subring R) (hA : ∀ i, A ≤ B i) (hB : Monotone B)
    (cover : ∀ r : R, ∃ i, r ∈ B i) (x : D) : ∃ i, x ∈ embeddedTensorStage e (B i) (hA i) := by
  obtain ⟨y, rfl⟩ := e.surjective x
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simpa only [map_zero] using (embeddedTensorStage e (B 0) (hA 0)).zero_mem⟩
  | tmul r c =>
    obtain ⟨i, hi⟩ := cover r
    letI : Algebra A (B i) := (Subring.inclusion (hA i)).toAlgebra
    exact ⟨i, ⟨(⟨r, hi⟩ : B i) ⊗ₜ[A] c, embeddedTensorStageMap_tmul e (B i) (hA i) _ _⟩⟩
  | add y z hy hz =>
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := hz
    refine ⟨max i j, ?_⟩
    rw [map_add]
    exact (embeddedTensorStage e (B (max i j)) (hA (max i j))).add_mem
      (embeddedTensorStage_mono e (hB (le_max_left i j)) hi)
      (embeddedTensorStage_mono e (hB (le_max_right i j)) hj)

/-- A flat lower stage embeds its tensor model even when the fixed right factor
is only a domain with an injective scalar map. -/
theorem embeddedTensorStageMap_injective [IsDomain R] [IsDomain C]
    (hC : Function.Injective (algebraMap A C)) (B : Subring R) (hAB : A ≤ B) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    ∀ [Module.Flat A B], Function.Injective (embeddedTensorStageMap e B hAB) := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  change ∀ [Module.Flat A B], Function.Injective (embeddedTensorStageMap e B hAB)
  intro _
  let f : B →ₐ[A] R := { toRingHom := B.subtype, commutes' := fun _ => rfl }
  let g := Algebra.TensorProduct.map (AlgHom.id A C) f
  have hg : Function.Injective g := tensor_map_right_injective_of_flat hC f Subtype.val_injective
  let swapB := Algebra.TensorProduct.comm A B C
  let swapR := Algebra.TensorProduct.comm A C R
  have hcomm : swapR.toAlgHom.comp (g.comp swapB.toAlgHom) = subringTensorInclusion B hAB :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  change Function.Injective (e.toRingEquiv.toRingHom.comp (subringTensorInclusion B hAB).toRingHom)
  rw [← hcomm]
  exact e.injective.comp (swapR.injective.comp (hg.comp swapB.injective))

/-- A stage tensor algebra identifies with its literal image by the original map. -/
def embeddedTensorStageEquiv (B : Subring R) (hAB : A ≤ B) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    Function.Injective (embeddedTensorStageMap e B hAB) →
      B ⊗[A] C ≃ₐ[B] embeddedTensorStage e B hAB := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  intro hf
  let f := embeddedTensorStageMap e B hAB
  exact AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩) (fun _ => rfl)

theorem embeddedTensorStageEquiv_coe (B : Subring R) (hAB : A ≤ B) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    ∀ (hf : Function.Injective (embeddedTensorStageMap e B hAB)) (x : B ⊗[A] C),
      (embeddedTensorStageEquiv e B hAB hf x : D) = embeddedTensorStageMap e B hAB x :=
  fun _ _ => rfl

section Transitions

variable (B : Subring R) (hAB : A ≤ B)
  (hf : Function.Injective (embeddedTensorStageMap e B hAB))

private def embeddedTensorStageExtend {T : Type} [CommRing T] [Algebra A T] [Algebra B T] :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    ∀ [IsScalarTower A B T], T ⊗[B] embeddedTensorStage e B hAB ≃ₐ[T] T ⊗[A] C := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  intro _
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T)
    (embeddedTensorStageEquiv e B hAB hf).symm).trans
    (Algebra.TensorProduct.cancelBaseChange A B T T C)

private theorem embeddedTensorStageExtend_tmul {T : Type} [CommRing T] [Algebra A T] [Algebra B T] :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    ∀ [IsScalarTower A B T] (t : T) (b : B) (c : C), embeddedTensorStageExtend e B hAB hf
        (t ⊗ₜ[B] embeddedTensorStageEquiv e B hAB hf (b ⊗ₜ[A] c)) =
      (algebraMap B T b * t) ⊗ₜ[A] c := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  intro _ t b c
  let u := embeddedTensorStageEquiv e B hAB hf
  change Algebra.TensorProduct.cancelBaseChange A B T T C
    (Algebra.TensorProduct.map (AlgHom.id T T) u.symm.toAlgHom (t ⊗ₜ[B] u (b ⊗ₜ[A] c))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change Algebra.TensorProduct.cancelBaseChange A B T T C (t ⊗ₜ[B] u.symm (u (b ⊗ₜ[A] c))) = _
  rw [u.symm_apply_apply, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]

private theorem embeddedTensorStageExtend_one {T : Type} [CommRing T] [Algebra A T] [Algebra B T]
    (j : T →+* R) (hj : ∀ b : B, j (algebraMap B T b) = (b : R))
    (f : T ⊗[A] C →+* D) (hmap : ∀ t c, f (t ⊗ₜ[A] c) = e (j t ⊗ₜ[A] c))
    (d : embeddedTensorStage e B hAB) :
    letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
    ∀ [IsScalarTower A B T], f (embeddedTensorStageExtend e B hAB hf ((1 : T) ⊗ₜ[B] d)) = (d : D) := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  intro _
  obtain ⟨x, rfl⟩ := (embeddedTensorStageEquiv e B hAB hf).surjective d
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [embeddedTensorStageExtend_tmul, mul_one, hmap, hj, embeddedTensorStageEquiv_coe,
      embeddedTensorStageMap_tmul]
  | add x y hx hy =>
    simpa only [map_add, TensorProduct.tmul_add, Subring.coe_add] using congrArg₂ (· + ·) hx hy

/-- Extending an embedded tensor stage to the union recovers the original algebra. -/
def embeddedTensorStageLimitEquiv : R ⊗[B] embeddedTensorStage e B hAB ≃ₐ[R] D :=
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  letI : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  (embeddedTensorStageExtend e B hAB hf).trans e

/-- The limit equivalence identifies the embedded stage by its literal inclusion. -/
theorem embeddedTensorStageLimitEquiv_one (d : embeddedTensorStage e B hAB) :
    embeddedTensorStageLimitEquiv e B hAB hf ((1 : R) ⊗ₜ[B] d) = (d : D) := by
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  letI : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact embeddedTensorStageExtend_one e B hAB hf (RingHom.id R) (fun _ => rfl)
    e.toRingEquiv.toRingHom (fun _ _ => rfl) d

variable (B' : Subring R) (hAB' : A ≤ B') (hBB' : B ≤ B')
  (hf' : Function.Injective (embeddedTensorStageMap e B' hAB'))

/-- The literal transition of tensor stages, expressed as scalar extension. -/
def embeddedTensorStageTransitionEquiv :
    letI : Algebra B B' := (Subring.inclusion hBB').toAlgebra
    B' ⊗[B] embeddedTensorStage e B hAB ≃ₐ[B'] embeddedTensorStage e B' hAB' :=
  letI : Algebra B B' := (Subring.inclusion hBB').toAlgebra
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  letI : Algebra A B' := (Subring.inclusion hAB').toAlgebra
  letI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  (embeddedTensorStageExtend e B hAB hf).trans (embeddedTensorStageEquiv e B' hAB' hf')

/-- The transition equivalence identifies the lower embedded stage by its literal inclusion. -/
theorem embeddedTensorStageTransitionEquiv_one (d : embeddedTensorStage e B hAB) :
    letI : Algebra B B' := (Subring.inclusion hBB').toAlgebra
    (embeddedTensorStageTransitionEquiv e B hAB hf B' hAB' hBB' hf'
      ((1 : B') ⊗ₜ[B] d) : D) = (d : D) := by
  letI : Algebra B B' := (Subring.inclusion hBB').toAlgebra
  letI : Algebra A B := (Subring.inclusion hAB).toAlgebra
  letI : Algebra A B' := (Subring.inclusion hAB').toAlgebra
  letI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (embeddedTensorStageEquiv e B' hAB' hf'
    (embeddedTensorStageExtend e B hAB hf ((1 : B') ⊗ₜ[B] d)) : D) = _
  rw [embeddedTensorStageEquiv_coe]
  exact embeddedTensorStageExtend_one e B hAB hf B'.subtype (fun _ => rfl)
    (embeddedTensorStageMap e B' hAB') (embeddedTensorStageMap_tmul e B' hAB') d

end Transitions

end

end EValuesFactorization
