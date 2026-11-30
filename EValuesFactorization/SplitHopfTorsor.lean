import WideE.ComponentFaithfulFlatness
import WideE.TorsorBaseChange
import RegularRepresentation
import Mathlib.RingTheory.Bialgebra.Hom

/-! Quotients of affine torsors along split inclusions of the constant Hopf algebras. -/

noncomputable section

open scoped TensorProduct
open TensorProduct WideE StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 90000

variable {k B S H J : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [CommRing J]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  [HopfAlgebra k H] [HopfAlgebra k J]

variable (T : AffineHopfTorsor k B S H) (j : J →ₐc[k] H) (r : H →ₐc[k] J)

local notation "j₀" => (j : J →ₐ[k] H)
local notation "r₀" => (r : H →ₐ[k] J)

/-- The subalgebra whose coaction takes values in the image of the split
Hopf inclusion. -/
abbrev splitHopfFactorAlgebra : Subalgebra B S :=
  componentQuotientAlgebra T j₀ r₀

local notation "Q" => splitHopfFactorAlgebra T j r

private theorem splitHopf_stable (hr : Function.LeftInverse r j) (x : J) :
    Algebra.TensorProduct.map (AlgHom.id k H) ((j₀).comp r₀)
      (Bialgebra.comulAlgHom k H (j x)) = Bialgebra.comulAlgHom k H (j x) := by
  have hcomul := AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom j) x
  change Algebra.TensorProduct.map j₀ j₀ (Bialgebra.comulAlgHom k J x) =
    Bialgebra.comulAlgHom k H (j x) at hcomul
  rw [← hcomul]
  have hsplit : (r₀).comp j₀ = AlgHom.id k J := AlgHom.ext hr
  change ((Algebra.TensorProduct.map (AlgHom.id k H) ((j₀).comp r₀)).comp
    (Algebra.TensorProduct.map j₀ j₀)) (Bialgebra.comulAlgHom k J x) = _
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_assoc, hsplit, AlgHom.comp_id]

/-- The actual chart for the factor algebra over the original torsor. -/
def splitHopfFactorChart (hr : Function.LeftInverse r j) :
    S ⊗[B] Q ≃ₐ[S] S ⊗[k] J :=
  componentQuotientBaseChangeChart T j₀ r₀ hr (splitHopf_stable j r hr)

theorem splitHopfFactorChart_compatible (hr : Function.LeftInverse r j) (x : S ⊗[B] Q) :
    Algebra.TensorProduct.map (AlgHom.id S S) j₀ (splitHopfFactorChart T j r hr x) =
      T.chart.symm (Algebra.TensorProduct.map (AlgHom.id S S) (Q).val x) :=
  componentQuotientBaseChangeChart_inclusion T j₀ r₀ hr (splitHopf_stable j r hr) x

/-- Faithful flatness of the factor descends from its regular chart over the
original faithfully flat torsor. -/
theorem splitHopfFactor_faithfullyFlat (hr : Function.LeftInverse r j) :
    Module.FaithfullyFlat B Q := by
  letI : Module.FaithfullyFlat B S := T.faithfullyFlat
  letI : Nontrivial J := (bialgebra_base_injective (B := k) (H := J)).nontrivial
  letI : Module.FaithfullyFlat k J := inferInstance
  letI : Module.FaithfullyFlat S (S ⊗[k] J) := inferInstance
  letI : Module.FaithfullyFlat S (S ⊗[B] Q) :=
    Module.FaithfullyFlat.of_linearEquiv S (S ⊗[k] J) (splitHopfFactorChart T j r hr).toLinearEquiv
  exact faithfullyFlat_of_faithfullyFlat_tensor B S Q

/-- Before restricting its left factor, the quotient coaction is the
original coaction followed by the group retraction. -/
def splitHopfAmbientCoaction : Q →ₐ[B] S ⊗[k] J :=
  (Algebra.TensorProduct.map (AlgHom.id B S) r₀).comp (T.coaction.comp (Q).val)

theorem splitHopfAmbientCoaction_compatible (x : Q) :
    Algebra.TensorProduct.map (AlgHom.id B S) j₀ (splitHopfAmbientCoaction T j r x) =
      T.coaction x := by
  change ((Algebra.TensorProduct.map (AlgHom.id B S) j₀).comp
    (Algebra.TensorProduct.map (AlgHom.id B S) r₀)) (T.coaction x) = _
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  exact x.property

private theorem splitTensorAssocMap (u : H →ₐ[k] H) (v : H →ₐ[k] J)
    (z : (S ⊗[k] H) ⊗[k] H) :
    Algebra.TensorProduct.assoc k S H J
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k S) u) v z) =
    Algebra.TensorProduct.map (AlgHom.id k S) (Algebra.TensorProduct.map u v)
      (Algebra.TensorProduct.assoc k S H H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    | tmul s a => rfl

private theorem splitHopf_projected_comul (hr : Function.LeftInverse r j) (x : J) :
    Algebra.TensorProduct.map ((j₀).comp r₀) r₀
      (Bialgebra.comulAlgHom k H (j x)) =
    Algebra.TensorProduct.map (AlgHom.id k H) r₀
      (Bialgebra.comulAlgHom k H (j x)) := by
  have hcomul := AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom j) x
  change Algebra.TensorProduct.map j₀ j₀ (Bialgebra.comulAlgHom k J x) =
    Bialgebra.comulAlgHom k H (j x) at hcomul
  rw [← hcomul]
  have hsplit : (r₀).comp j₀ = AlgHom.id k J := AlgHom.ext hr
  change ((Algebra.TensorProduct.map ((j₀).comp r₀) r₀).comp
    (Algebra.TensorProduct.map j₀ j₀)) (Bialgebra.comulAlgHom k J x) =
    ((Algebra.TensorProduct.map (AlgHom.id k H) r₀).comp
      (Algebra.TensorProduct.map j₀ j₀)) (Bialgebra.comulAlgHom k J x)
  simp only [← Algebra.TensorProduct.map_comp, AlgHom.comp_assoc, hsplit, AlgHom.comp_id,
    AlgHom.id_comp]

/-- The ambient coaction already satisfies the defining equalizer on its
left tensor factor. -/
theorem splitHopfAmbientCoaction_fixedLeft (hr : Function.LeftInverse r j) (x : Q) :
    Algebra.TensorProduct.map
      ((componentProjectedCoaction T j₀ r₀).restrictScalars k) (AlgHom.id k J)
      (splitHopfAmbientCoaction T j r x) =
    Algebra.TensorProduct.map (T.coaction.restrictScalars k) (AlgHom.id k J)
      (splitHopfAmbientCoaction T j r x) := by
  let p := (j₀).comp r₀
  let ρ := T.coaction.restrictScalars k
  let z := T.coaction (x : S)
  let w := Algebra.TensorProduct.map ρ (AlgHom.id k H) z
  have hL : Algebra.TensorProduct.map ((componentProjectedCoaction T j₀
      r₀).restrictScalars k) (AlgHom.id k J) (splitHopfAmbientCoaction T j r x) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k S) p) r₀ w := by
    change Algebra.TensorProduct.map ((componentProjectedCoaction T j₀
      r₀).restrictScalars k) (AlgHom.id k J)
        (Algebra.TensorProduct.map (AlgHom.id B S) r₀ z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k S) p) r₀
        (Algebra.TensorProduct.map ρ (AlgHom.id k H) z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul s a => rfl
  have hR : Algebra.TensorProduct.map ρ (AlgHom.id k J) (splitHopfAmbientCoaction T j r x) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k S) (AlgHom.id k H))
        r₀ w := by
    change Algebra.TensorProduct.map ρ (AlgHom.id k J)
        (Algebra.TensorProduct.map (AlgHom.id B S) r₀ z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k S) (AlgHom.id k H))
        r₀ (Algebra.TensorProduct.map ρ (AlgHom.id k H) z)
    rw [Algebra.TensorProduct.map_id]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul s a => rfl
  have hCo : Algebra.TensorProduct.assoc k S H H w =
    Algebra.TensorProduct.map (AlgHom.id S S) (Bialgebra.comulAlgHom k H) z :=
    T.coassociative x
  apply (Algebra.TensorProduct.assoc k S H J).injective
  rw [hL, hR, splitTensorAssocMap, splitTensorAssocMap, hCo]
  change Algebra.TensorProduct.map (AlgHom.id k S)
      (Algebra.TensorProduct.map p r₀)
        (Algebra.TensorProduct.map (AlgHom.id S S) (Bialgebra.comulAlgHom k H) (T.coaction x)) =
    Algebra.TensorProduct.map (AlgHom.id k S)
      (Algebra.TensorProduct.map (AlgHom.id k H) r₀)
        (Algebra.TensorProduct.map (AlgHom.id S S) (Bialgebra.comulAlgHom k H) (T.coaction x))
  rw [← splitHopfAmbientCoaction_compatible T j r x]
  generalize splitHopfAmbientCoaction T j r x = a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg ((s : S) ⊗ₜ[k] ·) (splitHopf_projected_comul j r hr y)

private theorem splitHopfAmbientCoaction_exists_factor (hr : Function.LeftInverse r j) (x : Q) :
    ∃ y : Q ⊗[k] J, Algebra.TensorProduct.map (Q).val (AlgHom.id k J) y =
      splitHopfAmbientCoaction T j r x := by
  let f := (componentProjectedCoaction T j₀ r₀).restrictScalars k
  let g := T.coaction.restrictScalars k
  let e := AlgHom.tensorEqualizerEquiv k J f g
  let z := splitHopfAmbientCoaction T j r x
  have hz := splitHopfAmbientCoaction_fixedLeft T j r hr x
  let W := AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id k J) f)
    (Algebra.TensorProduct.map (AlgHom.id k J) g)
  let w : W :=
    ⟨Algebra.TensorProduct.comm k S J z, by
      change Algebra.TensorProduct.map (AlgHom.id k J) f (Algebra.TensorProduct.comm k S J z) =
        Algebra.TensorProduct.map (AlgHom.id k J) g (Algebra.TensorProduct.comm k S J z)
      rw [← Algebra.TensorProduct.comm_comp_map_apply, ← Algebra.TensorProduct.comm_comp_map_apply]
      exact congrArg (Algebra.TensorProduct.comm k (S ⊗[k] H) J) hz⟩
  have hw := congrArg (fun v : W => (v : J ⊗[k] S)) (e.apply_symm_apply w)
  simp only [e, AlgHom.tensorEqualizerEquiv_apply, AlgHom.coe_tensorEqualizer] at hw
  let v : J ⊗[k] Q := e.symm w
  refine ⟨Algebra.TensorProduct.comm k J Q v, ?_⟩
  apply (Algebra.TensorProduct.comm k S J).injective
  change Algebra.TensorProduct.comm k S J
      (Algebra.TensorProduct.map ((Q).val.restrictScalars k) (AlgHom.id k J)
        (Algebra.TensorProduct.comm k J Q v)) = Algebra.TensorProduct.comm k S J z
  rw [Algebra.TensorProduct.comm_comp_map_apply, ← Algebra.TensorProduct.comm_symm,
    AlgEquiv.symm_apply_apply]
  exact hw

private theorem splitHopfFactorTensor_injective :
    Function.Injective (Algebra.TensorProduct.map (Q).val (AlgHom.id k J)) := by
  change Function.Injective (TensorProduct.map ((Q).val.restrictScalars k).toLinearMap
    (LinearMap.id : J →ₗ[k] J))
  exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Function.injective_id

private def splitHopfFactorCoactionValue (hr : Function.LeftInverse r j) (x : Q) : Q ⊗[k] J :=
  (splitHopfAmbientCoaction_exists_factor T j r hr x).choose

private theorem splitHopfFactorCoactionValue_ambient (hr : Function.LeftInverse r j) (x : Q) :
    Algebra.TensorProduct.map (Q).val (AlgHom.id k J) (splitHopfFactorCoactionValue T j r hr x) =
      splitHopfAmbientCoaction T j r x :=
  (splitHopfAmbientCoaction_exists_factor T j r hr x).choose_spec

/-- The factor coaction obtained by restricting both tensor factors of the
original coaction. -/
def splitHopfFactorCoaction (hr : Function.LeftInverse r j) : Q →ₐ[B] Q ⊗[k] J where
  toFun := splitHopfFactorCoactionValue T j r hr
  map_zero' := by
    apply splitHopfFactorTensor_injective T j r
    rw [splitHopfFactorCoactionValue_ambient, map_zero, map_zero]
  map_one' := by
    apply splitHopfFactorTensor_injective T j r
    rw [splitHopfFactorCoactionValue_ambient, map_one, map_one]
  map_add' x y := by
    apply splitHopfFactorTensor_injective T j r
    rw [map_add, splitHopfFactorCoactionValue_ambient, splitHopfFactorCoactionValue_ambient,
      splitHopfFactorCoactionValue_ambient, map_add]
  map_mul' x y := by
    apply splitHopfFactorTensor_injective T j r
    rw [map_mul, splitHopfFactorCoactionValue_ambient, splitHopfFactorCoactionValue_ambient,
      splitHopfFactorCoactionValue_ambient, map_mul]
  commutes' b := by
    apply splitHopfFactorTensor_injective T j r
    rw [splitHopfFactorCoactionValue_ambient, AlgHom.commutes, AlgHom.commutes]

theorem splitHopfFactorCoaction_ambient (hr : Function.LeftInverse r j) (x : Q) :
    Algebra.TensorProduct.map (Q).val (AlgHom.id k J) (splitHopfFactorCoaction T j r hr x) =
      splitHopfAmbientCoaction T j r x :=
  splitHopfFactorCoactionValue_ambient T j r hr x

/-- Inclusion of the factor algebra is equivariant for the group projection. -/
theorem splitHopfFactorCoaction_compatible (hr : Function.LeftInverse r j) (x : Q) :
    Algebra.TensorProduct.map ((Q).val.restrictScalars k) j₀ (splitHopfFactorCoaction T j r hr x) =
      T.coaction x := by
  have h := splitHopfAmbientCoaction_compatible T j r x
  rw [← splitHopfFactorCoaction_ambient T j r hr x] at h
  change ((Algebra.TensorProduct.map (AlgHom.id B S) j₀).comp
    (Algebra.TensorProduct.map (Q).val (AlgHom.id k J))) (splitHopfFactorCoaction T j r hr x) =
    T.coaction x at h
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id] at h
  exact h

/-- The restricted coaction satisfies coassociativity. -/
theorem splitHopfFactorCoaction_coassociative (hr : Function.LeftInverse r j) (x : Q) :
    Algebra.TensorProduct.assoc k Q J J
      (Algebra.TensorProduct.map ((splitHopfFactorCoaction T j r hr).restrictScalars k)
        (AlgHom.id k J) (splitHopfFactorCoaction T j r hr x)) =
    Algebra.TensorProduct.map (AlgHom.id Q Q) (Bialgebra.comulAlgHom k J)
      (splitHopfFactorCoaction T j r hr x) := by
  let i := (Q).val.restrictScalars k
  let co := splitHopfFactorCoaction T j r hr
  let ρ := co.restrictScalars k
  let M := Algebra.TensorProduct.map i (Algebra.TensorProduct.map j₀ j₀)
  have hJ : Function.Injective j₀ := hr.injective
  have hJJ : Function.Injective (Algebra.TensorProduct.map j₀ j₀) := by
    change Function.Injective (TensorProduct.map (j₀).toLinearMap (j₀).toLinearMap)
    exact TensorProduct.map_injective_of_flat_flat _ _ hJ hJ
  have hM : Function.Injective M := by
    change Function.Injective (TensorProduct.map i.toLinearMap
      (Algebra.TensorProduct.map j₀ j₀).toLinearMap)
    exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective hJJ
  have hL (z : Q ⊗[k] J) :
      M (Algebra.TensorProduct.assoc k Q J J (Algebra.TensorProduct.map ρ (AlgHom.id k J) z)) =
      Algebra.TensorProduct.assoc k S H H
        (Algebra.TensorProduct.map (T.coaction.restrictScalars k) (AlgHom.id k H)
          (Algebra.TensorProduct.map i j₀ z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul q a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.restrictScalars_apply]
      change M (Algebra.TensorProduct.assoc k Q J J (co q ⊗ₜ[k] a)) =
        Algebra.TensorProduct.assoc k S H H (T.coaction (q : S) ⊗ₜ[k] j a)
      rw [← splitHopfFactorCoaction_compatible T j r hr q]
      change M (Algebra.TensorProduct.assoc k Q J J (co q ⊗ₜ[k] a)) =
        Algebra.TensorProduct.assoc k S H H (Algebra.TensorProduct.map i j₀ (co q) ⊗ₜ[k] j a)
      generalize co q = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | tmul q' b => rfl
  have hR (z : Q ⊗[k] J) :
      M (Algebra.TensorProduct.map (AlgHom.id Q Q) (Bialgebra.comulAlgHom k J) z) =
      Algebra.TensorProduct.map (AlgHom.id S S) (Bialgebra.comulAlgHom k H)
        (Algebra.TensorProduct.map i j₀ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul q a =>
      simp only [M, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact congrArg (i q ⊗ₜ[k] ·) (AlgHom.congr_fun
        (BialgHomClass.map_comp_comulAlgHom j) a)
  apply hM
  rw [hL, hR, splitHopfFactorCoaction_compatible T j r hr x]
  exact T.coassociative x

/-- The restricted coaction satisfies the counit law. -/
theorem splitHopfFactorCoaction_counital (hr : Function.LeftInverse r j) (x : Q) :
    coactionCounit (splitHopfFactorCoaction T j r hr x) = x := by
  let i := (Q).val.restrictScalars k
  have h (z : Q ⊗[k] J) :
      i (coactionCounit z) = coactionCounit (Algebra.TensorProduct.map i j₀ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul q a =>
      simp only [coactionCounit, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, map_mul,
        Algebra.ofId_apply, AlgHom.commutes]
      rw [← AlgHom.comp_apply, BialgHomClass.counitAlgHom_comp]
  apply Subtype.ext
  change i (coactionCounit (splitHopfFactorCoaction T j r hr x)) = (x : S)
  rw [h, splitHopfFactorCoaction_compatible T j r hr x]
  exact T.counital x

/-- On the second factor the quotient chart is the ambient coaction. -/
theorem splitHopfFactorChart_one_tmul (hr : Function.LeftInverse r j) (x : Q) :
    splitHopfFactorChart T j r hr ((1 : S) ⊗ₜ[B] x) =
      Algebra.TensorProduct.map (Q).val (AlgHom.id k J) (splitHopfFactorCoaction T j r hr x) := by
  have h : Function.Injective (Algebra.TensorProduct.map (AlgHom.id S S) j₀) := by
    change Function.Injective (TensorProduct.map (LinearMap.id : S →ₗ[k] S) (j₀).toLinearMap)
    exact TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id hr.injective
  apply h
  rw [splitHopfFactorChart_compatible, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul,
    splitHopfFactorCoaction_ambient]
  exact (splitHopfAmbientCoaction_compatible T j r x).symm

end EValuesFactorization
