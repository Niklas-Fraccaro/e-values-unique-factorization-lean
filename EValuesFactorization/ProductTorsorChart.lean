import WideE.TorsorWeightDescent
import WideE.TorsorBaseChange
import BialgebraBaseChange

/-! Comparison of the product torsor and the tensor product of compatible
factor torsors. -/

noncomputable section

open scoped TensorProduct
open TensorProduct WideE StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule

section Factor

variable {k B A C H : Type*} [CommRing k] [CommRing B] [CommRing A] [CommRing C] [CommRing H]
  [Algebra k B] [Algebra k A] [Algebra k C] [Algebra B A] [Algebra B C]
  [IsScalarTower k B A] [IsScalarTower k B C] [HopfAlgebra k H]

/-- The scalar-extended canonical chart attached to a point of a factor torsor. -/
def factorChartAt (T : AffineHopfTorsor k B C H) (p : C →ₐ[B] A) :
    A ⊗[B] C ≃ₐ[A] A ⊗[k] H := by
  letI : Algebra C A := p.toRingHom.toAlgebra
  letI : IsScalarTower B C A := IsScalarTower.of_algebraMap_eq fun x => (p.commutes x).symm
  letI : IsScalarTower k C A := IsScalarTower.of_algebraMap_eq
    fun x => ((p.restrictScalars k).commutes x).symm
  exact (Algebra.TensorProduct.cancelBaseChange B C A A C).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := A)) T.chart.symm).trans
      (Algebra.TensorProduct.cancelBaseChange k C A A H))

theorem factorChartAt_one_tmul (T : AffineHopfTorsor k B C H) (p : C →ₐ[B] A)
    (x : C) :
    factorChartAt T p ((1 : A) ⊗ₜ[B] x) =
      Algebra.TensorProduct.map (p.restrictScalars k) (AlgHom.id k H) (T.coaction x) := by
  letI : Algebra C A := p.toRingHom.toAlgebra
  letI : IsScalarTower B C A := IsScalarTower.of_algebraMap_eq fun b => (p.commutes b).symm
  letI : IsScalarTower k C A := IsScalarTower.of_algebraMap_eq
    fun a => ((p.restrictScalars k).commutes a).symm
  unfold factorChartAt
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  change Algebra.TensorProduct.cancelBaseChange k C A A H
    ((1 : A) ⊗ₜ[C] T.chart.symm ((1 : C) ⊗ₜ[B] x)) = _
  rw [T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
  generalize T.coaction x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [tmul_add, map_add, hz, hw]
  | tmul c h =>
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.smul_def, mul_one]
    rfl

end Factor

section Distribution

variable {k A H H₁ H₂ : Type*} [CommRing k] [CommRing A] [CommRing H] [CommRing H₁]
  [CommRing H₂] [Algebra k A] [Algebra k H] [Algebra k H₁] [Algebra k H₂]

private theorem tensorLift_one_right (j₁ : H₁ →ₐ[k] H) (j₂ : H₂ →ₐ[k] H)
    (z : A ⊗[k] H₁) :
    Algebra.TensorProduct.map (AlgHom.id A A) (Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _))
      (algebraTensorBaseChangeEquiv (k := k) A H₁ H₂ (z ⊗ₜ[A] (1 : A ⊗[k] H₂))) =
      Algebra.TensorProduct.map (AlgHom.id A A) j₁ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
  | tmul a h =>
    rw [Algebra.TensorProduct.one_def, algebraTensorBaseChangeEquiv_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, mul_one,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]

private theorem tensorLift_one_left (j₁ : H₁ →ₐ[k] H) (j₂ : H₂ →ₐ[k] H)
    (z : A ⊗[k] H₂) :
    Algebra.TensorProduct.map (AlgHom.id A A) (Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _))
      (algebraTensorBaseChangeEquiv (k := k) A H₁ H₂ ((1 : A ⊗[k] H₁) ⊗ₜ[A] z)) =
      Algebra.TensorProduct.map (AlgHom.id A A) j₂ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
  | tmul a h =>
    rw [Algebra.TensorProduct.one_def, algebraTensorBaseChangeEquiv_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, one_mul,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]

end Distribution

section Product

variable {k B S C D H H₁ H₂ : Type*}
  [CommRing k] [CommRing B] [CommRing S] [CommRing C] [CommRing D]
  [CommRing H] [CommRing H₁] [CommRing H₂]
  [Algebra k B] [Algebra k S] [Algebra k C] [Algebra k D]
  [Algebra B S] [Algebra B C] [Algebra B D]
  [IsScalarTower k B S] [IsScalarTower k B C] [IsScalarTower k B D]
  [HopfAlgebra k H] [HopfAlgebra k H₁] [HopfAlgebra k H₂]

set_option maxHeartbeats 500000 in
/-- Compatible maps from the two factor torsors induce the tensor-product
presentation of a torsor under the binary product of their groups. -/
theorem affineTorsor_product_tensor_equiv (T : AffineHopfTorsor k B S H)
    (T₁ : AffineHopfTorsor k B C H₁) (T₂ : AffineHopfTorsor k B D H₂)
    (p₁ : C →ₐ[B] S) (p₂ : D →ₐ[B] S) (j₁ : H₁ →ₐ[k] H) (j₂ : H₂ →ₐ[k] H)
    (hGroup : Function.Bijective (Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _)))
    (h₁ : ∀ x, T.coaction (p₁ x) =
      Algebra.TensorProduct.map (p₁.restrictScalars k) j₁ (T₁.coaction x))
    (h₂ : ∀ y, T.coaction (p₂ y) =
      Algebra.TensorProduct.map (p₂.restrictScalars k) j₂ (T₂.coaction y)) :
    ∃ e : C ⊗[B] D ≃ₐ[B] S, ∀ x y, e (x ⊗ₜ[B] y) = p₁ x * p₂ y := by
  let f : C ⊗[B] D →ₐ[B] S := Algebra.TensorProduct.lift p₁ p₂ (fun _ _ => Commute.all _ _)
  let fS : S ⊗[B] (C ⊗[B] D) →ₐ[S] S ⊗[B] S :=
    Algebra.TensorProduct.map (AlgHom.id S S) f
  let F := T.chart.symm.toAlgHom.comp fS
  let eH := AlgEquiv.ofBijective (Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _)) hGroup
  let e := (algebraTensorBaseChangeEquiv (k := B) S C D).symm.trans
    ((Algebra.TensorProduct.congr (factorChartAt T₁ p₁) (factorChartAt T₂ p₂)).trans
      ((algebraTensorBaseChangeEquiv (k := k) S H₁ H₂).trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S)) eH)))
  have hF₁ (x : C) : F ((1 : S) ⊗ₜ[B] (x ⊗ₜ[B] (1 : D))) = T.coaction (p₁ x) := by
    change T.chart.symm (fS ((1 : S) ⊗ₜ[B] (x ⊗ₜ[B] (1 : D)))) = _
    simp only [fS, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, f,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, T.chart_symm_apply,
      ← Algebra.TensorProduct.one_def, one_mul]
  have hF₂ (y : D) : F ((1 : S) ⊗ₜ[B] ((1 : C) ⊗ₜ[B] y)) = T.coaction (p₂ y) := by
    change T.chart.symm (fS ((1 : S) ⊗ₜ[B] ((1 : C) ⊗ₜ[B] y))) = _
    simp only [fS, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, f,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, T.chart_symm_apply,
      ← Algebra.TensorProduct.one_def, one_mul]
  have hE₁ (x : C) : e ((1 : S) ⊗ₜ[B] (x ⊗ₜ[B] (1 : D))) = T.coaction (p₁ x) := by
    simp only [e, AlgEquiv.trans_apply, algebraTensorBaseChangeEquiv_symm_tmul]
    change Algebra.TensorProduct.map (AlgHom.id S S) eH.toAlgHom
      (algebraTensorBaseChangeEquiv (k := k) S H₁ H₂
        (factorChartAt T₁ p₁ ((1 : S) ⊗ₜ[B] x) ⊗ₜ[S]
          factorChartAt T₂ p₂ ((1 : S) ⊗ₜ[B] (1 : D)))) = _
    rw [← Algebra.TensorProduct.one_def, map_one]
    change Algebra.TensorProduct.map (AlgHom.id S S)
      (Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _))
        (algebraTensorBaseChangeEquiv (k := k) S H₁ H₂
          (factorChartAt T₁ p₁ ((1 : S) ⊗ₜ[B] x) ⊗ₜ[S] (1 : S ⊗[k] H₂))) = _
    rw [tensorLift_one_right, factorChartAt_one_tmul, h₁]
    have hMap := Algebra.TensorProduct.map_comp
      (AlgHom.id k S) (p₁.restrictScalars k) j₁ (AlgHom.id k H₁)
    simpa only [AlgHom.comp_apply, AlgHom.id_comp, AlgHom.comp_id] using
      (AlgHom.congr_fun hMap (T₁.coaction x)).symm
  have hE₂ (y : D) : e ((1 : S) ⊗ₜ[B] ((1 : C) ⊗ₜ[B] y)) = T.coaction (p₂ y) := by
    simp only [e, AlgEquiv.trans_apply, algebraTensorBaseChangeEquiv_symm_tmul]
    change Algebra.TensorProduct.map (AlgHom.id S S) eH.toAlgHom
      (algebraTensorBaseChangeEquiv (k := k) S H₁ H₂
        (factorChartAt T₁ p₁ ((1 : S) ⊗ₜ[B] (1 : C)) ⊗ₜ[S]
          factorChartAt T₂ p₂ ((1 : S) ⊗ₜ[B] y))) = _
    rw [← Algebra.TensorProduct.one_def, map_one]
    change Algebra.TensorProduct.map (AlgHom.id S S)
      (Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _))
        (algebraTensorBaseChangeEquiv (k := k) S H₁ H₂
          ((1 : S ⊗[k] H₁) ⊗ₜ[S] factorChartAt T₂ p₂ ((1 : S) ⊗ₜ[B] y))) = _
    rw [tensorLift_one_left, factorChartAt_one_tmul, h₂]
    have hMap := Algebra.TensorProduct.map_comp
      (AlgHom.id k S) (p₂.restrictScalars k) j₂ (AlgHom.id k H₂)
    simpa only [AlgHom.comp_apply, AlgHom.id_comp, AlgHom.comp_id] using
      (AlgHom.congr_fun hMap (T₂.coaction y)).symm
  have hF : F = e.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun s => (F.commutes s).trans (e.commutes s).symm
    · apply Algebra.TensorProduct.ext
      · exact AlgHom.ext fun x => (hF₁ x).trans (hE₁ x).symm
      · exact AlgHom.ext fun y => (hF₂ y).trans (hE₂ y).symm
  have hBase : Function.Bijective (f.toLinearMap.lTensor S) := by
    change Function.Bijective fS
    constructor
    · intro x y hxy
      apply e.injective
      have h : F x = F y := congrArg T.chart.symm hxy
      rw [hF] at h
      exact h
    · intro u
      obtain ⟨x, hx⟩ := e.surjective (T.chart.symm u)
      refine ⟨x, T.chart.symm.injective ?_⟩
      change F x = T.chart.symm u
      rw [hF]
      exact hx
  letI := T.faithfullyFlat
  refine ⟨AlgEquiv.ofBijective f
    ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective B S f.toLinearMap).mp hBase.1,
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S f.toLinearMap).mp hBase.2⟩, ?_⟩
  intro x y
  exact Algebra.TensorProduct.lift_tmul p₁ p₂ (fun _ _ => Commute.all _ _) x y

end Product

end EValuesFactorization
