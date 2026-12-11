import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Pi

/-! Full faithfulness for scalar models over a geometrically integral augmented algebra. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toSMul Algebra.toModule in
private theorem mem_algebraMap_range_of_integral_of_isAlgClosed
    {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]
    {x : A} (hx : IsIntegral k x) : x ∈ Set.range (algebraMap k A) := by
  let F := FractionRing A
  letI : Algebra k F := ((algebraMap A F).comp (algebraMap k A)).toAlgebra
  letI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx' : algebraMap A F x ∈ algebraicClosure k F :=
    mem_algebraicClosure_iff'.mpr hx.algebraMap
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)] at hx'
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx'
  exact ⟨a, (IsFractionRing.injective A F) ha⟩

section Augmentation

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- Evaluating the (A)-factor at its augmentation gives the original scalar algebra. -/
def scalarTensorFiber (r : A →ₐ[k] k) (C : Type) [CommRing C] [Algebra k C] :
    A ⊗[k] C →ₐ[k] C :=
  (Algebra.TensorProduct.lid k C).toAlgHom.comp (Algebra.TensorProduct.map r (AlgHom.id k C))

theorem scalarTensorFiber_tmul (r : A →ₐ[k] k) {C : Type} [CommRing C] [Algebra k C]
    (a : A) (c : C) : scalarTensorFiber r C (a ⊗ₜ[k] c) = (r a) • c := rfl

private theorem integral_tensor_eq_scalar_of_field
    {Ω C : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Field C] [Algebra k C] [IsDomain (A ⊗[k] Ω)]
    (r : A →ₐ[k] k) (q : C →ₐ[k] Ω) {x : A ⊗[k] C} (hx : IsIntegral k x) :
    x = (1 : A) ⊗ₜ[k] scalarTensorFiber r C x := by
  let B := A ⊗[k] Ω
  let j := Algebra.TensorProduct.map (AlgHom.id k A) q
  let g : Ω →ₐ[k] B := Algebra.TensorProduct.includeRight
  letI : Algebra Ω B := g.toRingHom.toAlgebra
  letI : IsScalarTower k Ω B := IsScalarTower.of_algHom g
  have hyI : IsIntegral Ω (j x) := (IsIntegral.map j hx).tower_top
  obtain ⟨a, ha⟩ := mem_algebraMap_range_of_integral_of_isAlgClosed hyI
  have ha' : j x = (1 : A) ⊗ₜ[k] a := ha.symm
  have hcomp : (scalarTensorFiber r Ω).comp j = q.comp (scalarTensorFiber r C) := by
    apply Algebra.TensorProduct.ext'
    intro p c
    change scalarTensorFiber r Ω (j (p ⊗ₜ[k] c)) = q (scalarTensorFiber r C (p ⊗ₜ[k] c))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, scalarTensorFiber_tmul, scalarTensorFiber_tmul, map_smul]
  have hqa : q (scalarTensorFiber r C x) = a := by
    calc
      q (scalarTensorFiber r C x) = scalarTensorFiber r Ω (j x) := (AlgHom.congr_fun hcomp x).symm
      _ = a := by rw [ha', scalarTensorFiber_tmul, map_one, one_smul]
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat' (AlgHom.id k A).toLinearMap q.toLinearMap
      Function.injective_id q.injective
  apply hj
  rw [ha', Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hqa]

set_option maxHeartbeats 850000 in
/-- In the scalar extension of an étale algebra, every element integral over the field
belongs to the original scalar algebra when the augmented base is geometrically integral. -/
theorem integral_tensor_mem_scalar_range
    {C : Type} [CommRing C] [Algebra k C] [Algebra.Etale k C]
    [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (r : A →ₐ[k] k) {x : A ⊗[k] C} (hx : IsIntegral k x) :
    x ∈ Set.range (Algebra.TensorProduct.includeRight : C →ₐ[k] A ⊗[k] C) := by
  classical
  obtain ⟨I, hI, F, _, _, e, hF⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k C).mp inferInstance
  letI : Fintype I := Fintype.ofFinite I
  let t := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).trans
    (Algebra.TensorProduct.piRight k k A F)
  let g (i : I) := (Pi.evalAlgHom k (fun i => A ⊗[k] F i) i).comp t.toAlgHom
  have h (i : I) : t x i = (1 : A) ⊗ₜ[k] scalarTensorFiber r (F i) (t x i) := by
    letI : Module.Finite k (F i) := (hF i).1
    let q : F i →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
    exact integral_tensor_eq_scalar_of_field r q (IsIntegral.map (g i) hx)
  let c : C := e.symm (fun i => scalarTensorFiber r (F i) (t x i))
  refine ⟨c, t.injective ?_⟩
  funext i
  change t (1 ⊗ₜ[k] c) i = t x i
  change Algebra.TensorProduct.piRight k k A F
    (Algebra.TensorProduct.map (AlgHom.id k A) e.toAlgHom (1 ⊗ₜ[k] c)) i = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.piRight_tmul]
  change (1 : A) ⊗ₜ[k] e c i = _
  rw [show e c = (fun i => scalarTensorFiber r (F i) (t x i)) from e.apply_symm_apply _]
  exact (h i).symm

set_option maxHeartbeats 800000 in
/-- Every map between two scalar models is the scalar extension of a unique map
of the original algebras. The target is finite étale over the coefficient field. -/
theorem scalarTensor_algHom_bijective
    {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    [Module.Finite k B] [Algebra.Etale k C] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (r : A →ₐ[k] k) :
    Function.Bijective (fun g : B →ₐ[k] C =>
      Algebra.TensorProduct.map (AlgHom.id A A) g : (B →ₐ[k] C) →
        (A ⊗[k] B) →ₐ[A] (A ⊗[k] C)) := by
  let j : C →ₐ[k] A ⊗[k] C := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := by
    have hleft : Function.LeftInverse r (algebraMap k A) := r.commutes
    exact Algebra.TensorProduct.includeRight_injective (R := k) (A := A) (B := C) hleft.injective
  constructor
  · intro f g h
    ext b
    apply hj
    have hb := AlgHom.congr_fun h ((1 : A) ⊗ₜ[k] b)
    simpa only [j, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply] using hb
  · intro f
    let s : B →ₐ[k] A ⊗[k] C := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
    have hs (b : B) : s b ∈ j.range :=
      integral_tensor_mem_scalar_range r (IsIntegral.map s (Algebra.IsIntegral.isIntegral (R := k) b))
    let u := AlgEquiv.ofInjective j hj
    let g : B →ₐ[k] C := u.symm.toAlgHom.comp (s.codRestrict j.range hs)
    have h (b : B) : j (g b) = s b := congrArg Subtype.val (u.apply_symm_apply ⟨s b, hs b⟩)
    refine ⟨g, ?_⟩
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun a => ((Algebra.TensorProduct.map (AlgHom.id A A) g).commutes a).trans
        (f.commutes a).symm
    · exact AlgHom.ext h

end Augmentation

/-- Every finite étale algebra over an algebraically closed field is a finite product
of copies of the field. This includes the empty product. -/
theorem finiteEtale_split_of_isAlgClosed {k C : Type} [Field k] [IsAlgClosed k]
    [CommRing C] [Algebra k C] [Algebra.Etale k C] :
    ∃ n : ℕ, Nonempty (C ≃ₐ[k] (Fin n → k)) := by
  classical
  obtain ⟨I, hI, F, _, _, e, hF⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k C).mp inferInstance
  letI : Fintype I := Fintype.ofFinite I
  let u (i : I) : F i ≃ₐ[k] k := by
    letI : Algebra.IsSeparable k (F i) := (hF i).2
    exact (AlgEquiv.ofBijective (Algebra.ofId k (F i)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let w : (I → k) ≃ₐ[k] (Fin (Fintype.card I) → k) :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.piCongrLeft' (fun _ : I => k) (Fintype.equivFin I))
      (fun _ => rfl)
  exact ⟨_, ⟨(e.trans (AlgEquiv.piCongrRight u)).trans w⟩⟩

end

end EValuesFactorization
