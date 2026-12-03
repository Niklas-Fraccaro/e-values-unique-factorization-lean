import EValuesFactorization.RelativeTensorAlgebraLift
import WideE.GaloisKernelReduction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! The relative tensor product of affine Hopf groups retains the literal coordinate inclusions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k R B C : Type u} [CommRing k] [CommRing R] [CommRing B] [CommRing C]
  [HopfAlgebra k R] [HopfAlgebra k B] [HopfAlgebra k C]

private def scalarBialgHom (J : Type u) [CommRing J] [HopfAlgebra k J] : k →ₐc[k] J := by
  let a := Algebra.ofId k J
  refine BialgHom.ofAlgHom a (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · exact (Bialgebra.counitAlgHom k J).commutes x
  · let m := Algebra.TensorProduct.map a a
    change m (Bialgebra.comulAlgHom k k x) = Bialgebra.comulAlgHom k J (a x)
    rw [show Bialgebra.comulAlgHom k k x = algebraMap k (k ⊗[k] k) x from
      (Bialgebra.comulAlgHom k k).commutes x, m.commutes]
    exact ((Bialgebra.comulAlgHom k J).commutes x).symm

private def tensorFactorLeft : B →ₐc[k] B ⊗[k] C :=
  (BialgHom.lTensor B (scalarBialgHom C)).comp (Bialgebra.TensorProduct.rid k B).symm.toBialgHom

private def tensorFactorRight : C →ₐc[k] B ⊗[k] C :=
  (BialgHom.rTensor C (scalarBialgHom B)).comp (Bialgebra.TensorProduct.lid k C).symm.toBialgHom

private theorem tensorFactorLeft_algHom :
    ((tensorFactorLeft : B →ₐc[k] B ⊗[k] C) : B →ₐ[k] B ⊗[k] C) =
      Algebra.TensorProduct.includeLeft := by
  apply AlgHom.ext
  intro x
  change x ⊗ₜ[k] scalarBialgHom C (1 : k) = x ⊗ₜ[k] (1 : C)
  rw [map_one]

private theorem tensorFactorRight_algHom :
    ((tensorFactorRight : C →ₐc[k] B ⊗[k] C) : C →ₐ[k] B ⊗[k] C) =
      Algebra.TensorProduct.includeRight := by
  apply AlgHom.ext
  intro x
  change scalarBialgHom B (1 : k) ⊗ₜ[k] x = (1 : B) ⊗ₜ[k] x
  rw [map_one]

private theorem antipode_comp_hopfMap {X Y : Type u} [CommRing X] [CommRing Y]
    [HopfAlgebra k X] [HopfAlgebra k Y] (f : X →ₐc[k] Y) :
    (hopfAntipodeAlgHom k Y).comp (f : X →ₐ[k] Y) =
      (f : X →ₐ[k] Y).comp (hopfAntipodeAlgHom k X) := by
  letI : Group (Y →ₐ[k] Y) := hopfPointGroup
  letI : Group (X →ₐ[k] Y) := hopfPointGroup
  exact (hopfPointPrecompose (A := Y) f).map_inv (AlgHom.id k Y)

set_option maxHeartbeats 2300000 in
/-- The two coordinate maps into the relative tensor product are Hopf maps.
Their underlying algebra maps are the actual tensor inclusions. -/
theorem exists_relativeTensorHopf (f : R →ₐc[k] B) (g : R →ₐc[k] C) :
    letI : Algebra R B := (f : R →ₐ[k] B).toRingHom.toAlgebra
    letI : Algebra R C := (g : R →ₐ[k] C).toRingHom.toAlgebra
    letI : IsScalarTower k R B := IsScalarTower.of_algHom (f : R →ₐ[k] B)
    letI : IsScalarTower k R C := IsScalarTower.of_algHom (g : R →ₐ[k] C)
    let P := B ⊗[R] C
    ∃ I : HopfAlgebra k P,
      I.toBialgebra.toAlgebra = (inferInstance : Algebra k P) ∧
      letI : Algebra k P := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k P := I
      ∃ (l : B →ₐc[k] P) (r : C →ₐc[k] P),
        (l : B →ₐ[k] P).toRingHom = Algebra.TensorProduct.includeLeftRingHom ∧
        (r : C →ₐ[k] P).toRingHom = (Algebra.TensorProduct.includeRight : C →ₐ[R] P).toRingHom ∧
        l.comp f = r.comp g := by
  letI : Algebra R B := (f : R →ₐ[k] B).toRingHom.toAlgebra
  letI : Algebra R C := (g : R →ₐ[k] C).toRingHom.toAlgebra
  letI : IsScalarTower k R B := IsScalarTower.of_algHom (f : R →ₐ[k] B)
  letI : IsScalarTower k R C := IsScalarTower.of_algHom (g : R →ₐ[k] C)
  let P := B ⊗[R] C
  letI : CommRing P := inferInstanceAs (CommRing (B ⊗[R] C))
  letI : Algebra k P := inferInstanceAs (Algebra k (B ⊗[R] C))
  let l : B →ₐ[k] P := relativeTensorLeft
  let r : C →ₐ[k] P := relativeTensorRight
  let T := B ⊗[k] C
  let L : B →ₐc[k] T := tensorFactorLeft
  let R₁ : C →ₐc[k] T := tensorFactorRight
  let p : T →ₐ[k] P := tensorPoint l r
  have hpL : p.comp (L : B →ₐ[k] T) = l := by
    rw [tensorFactorLeft_algHom]
    apply AlgHom.ext
    intro x
    change p (x ⊗ₜ[k] (1 : C)) = _
    exact (tensorPoint_tmul l r x 1).trans (by rw [map_one, mul_one])
  have hpR : p.comp (R₁ : C →ₐ[k] T) = r := by
    rw [tensorFactorRight_algHom]
    apply AlgHom.ext
    intro x
    change p ((1 : B) ⊗ₜ[k] x) = _
    exact (tensorPoint_tmul l r 1 x).trans (by rw [map_one, one_mul])
  have hp : Surjective p := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero p⟩
    | tmul x y =>
      refine ⟨x ⊗ₜ[k] y, ?_⟩
      change p (x ⊗ₜ[k] y) = x ⊗ₜ[R] y
      rw [show p (x ⊗ₜ[k] y) = l x * r y from tensorPoint_tmul l r x y]
      change (x ⊗ₜ[R] (1 : C)) * ((1 : B) ⊗ₜ[R] y) = x ⊗ₜ[R] y
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add z w hz hw =>
      obtain ⟨x, hx⟩ := hz
      obtain ⟨y, hy⟩ := hw
      exact ⟨x + y, (map_add p x y).trans (congrArg₂ (· + ·) hx hy)⟩
  have hBase : l.comp (f : R →ₐ[k] B) = r.comp (g : R →ₐ[k] C) :=
    relativeTensorLeft_comp_base
  let dL := (Algebra.TensorProduct.map l l).comp (Bialgebra.comulAlgHom k B)
  let dR := (Algebra.TensorProduct.map r r).comp (Bialgebra.comulAlgHom k C)
  have hComul {J : Type u} [CommRing J] [HopfAlgebra k J]
      (a : R →ₐc[k] J) (b : J →ₐ[k] P) :
      ((Algebra.TensorProduct.map b b).comp (Bialgebra.comulAlgHom k J)).comp (a : R →ₐ[k] J) =
        (Algebra.TensorProduct.map (b.comp (a : R →ₐ[k] J)) (b.comp (a : R →ₐ[k] J))).comp
          (Bialgebra.comulAlgHom k R) := by
    rw [AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom a, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp]
  have hd : dL.comp (f : R →ₐ[k] B) = dR.comp (g : R →ₐ[k] C) := by
    rw [show dL.comp (f : R →ₐ[k] B) = _ from hComul f l,
      show dR.comp (g : R →ₐ[k] C) = _ from hComul g r, hBase]
  let d : P →ₐ[k] P ⊗[k] P := relativeTensorLift dL dR hd
  let eL := Bialgebra.counitAlgHom k B
  let eR := Bialgebra.counitAlgHom k C
  have he : eL.comp (f : R →ₐ[k] B) = eR.comp (g : R →ₐ[k] C) :=
    (BialgHomClass.counitAlgHom_comp f).trans (BialgHomClass.counitAlgHom_comp g).symm
  let e : P →ₐ[k] k := relativeTensorLift eL eR he
  let sL := l.comp (hopfAntipodeAlgHom k B)
  let sR := r.comp (hopfAntipodeAlgHom k C)
  have hs : sL.comp (f : R →ₐ[k] B) = sR.comp (g : R →ₐ[k] C) := by
    change (l.comp (hopfAntipodeAlgHom k B)).comp (f : R →ₐ[k] B) =
      (r.comp (hopfAntipodeAlgHom k C)).comp (g : R →ₐ[k] C)
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, antipode_comp_hopfMap f, antipode_comp_hopfMap g,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hBase]
  let s : P →ₐ[k] P := relativeTensorLift sL sR hs
  have hdL : d.comp l = dL := relativeTensorLift_comp_left dL dR hd
  have hdR : d.comp r = dR := relativeTensorLift_comp_right dL dR hd
  have heL : e.comp l = eL := relativeTensorLift_comp_left eL eR he
  have heR : e.comp r = eR := relativeTensorLift_comp_right eL eR he
  have hsL : s.comp l = sL := relativeTensorLift_comp_left sL sR hs
  have hsR : s.comp r = sR := relativeTensorLift_comp_right sL sR hs
  have hTensorComp {J : Type u} [CommRing J] [HopfAlgebra k J] (a : J →ₐc[k] T) :
      ((Algebra.TensorProduct.map p p).comp (Bialgebra.comulAlgHom k T)).comp (a : J →ₐ[k] T) =
        (Algebra.TensorProduct.map (p.comp (a : J →ₐ[k] T)) (p.comp (a : J →ₐ[k] T))).comp
          (Bialgebra.comulAlgHom k J) := by
    rw [AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom a, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp]
  have hD : d.comp p = (Algebra.TensorProduct.map p p).comp (Bialgebra.comulAlgHom k T) := by
    apply Algebra.TensorProduct.ext
    · rw [← tensorFactorLeft_algHom, AlgHom.comp_assoc, hpL, hdL, hTensorComp, hpL]
    · change (d.comp p).comp (_ : C →ₐ[k] T) =
        ((Algebra.TensorProduct.map p p).comp (Bialgebra.comulAlgHom k T)).comp (_ : C →ₐ[k] T)
      rw [← tensorFactorRight_algHom, AlgHom.comp_assoc, hpR, hdR, hTensorComp, hpR]
  have hE : e.comp p = Bialgebra.counitAlgHom k T := by
    apply Algebra.TensorProduct.ext
    · rw [← tensorFactorLeft_algHom, AlgHom.comp_assoc, hpL, heL, BialgHomClass.counitAlgHom_comp L]
    · change (e.comp p).comp (_ : C →ₐ[k] T) =
        (Bialgebra.counitAlgHom k T).comp (_ : C →ₐ[k] T)
      rw [← tensorFactorRight_algHom, AlgHom.comp_assoc, hpR, heR, BialgHomClass.counitAlgHom_comp R₁]
  have hS : s.comp p = p.comp (hopfAntipodeAlgHom k T) := by
    apply Algebra.TensorProduct.ext
    · rw [← tensorFactorLeft_algHom, AlgHom.comp_assoc, hpL, hsL, AlgHom.comp_assoc,
        antipode_comp_hopfMap L, ← AlgHom.comp_assoc, hpL]
    · change (s.comp p).comp (_ : C →ₐ[k] T) =
        (p.comp (hopfAntipodeAlgHom k T)).comp (_ : C →ₐ[k] T)
      rw [← tensorFactorRight_algHom, AlgHom.comp_assoc, hpR, hsR, AlgHom.comp_assoc,
        antipode_comp_hopfMap R₁, ← AlgHom.comp_assoc, hpR]
  let I := hopfOfSurjective p hp d e s.toLinearMap hD hE
    (fun a => (AlgHom.congr_fun hS a).trans (congrArg p (hopfAntipodeAlgHom_apply a)))
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k P := I
  let l' : B →ₐc[k] P := BialgHom.ofAlgHom l (LinearMap.ext fun x => AlgHom.congr_fun heL x)
    (LinearMap.ext fun x => (AlgHom.congr_fun hdL x).symm)
  let r' : C →ₐc[k] P := BialgHom.ofAlgHom r (LinearMap.ext fun x => AlgHom.congr_fun heR x)
    (LinearMap.ext fun x => (AlgHom.congr_fun hdR x).symm)
  refine ⟨I, rfl, l', r', rfl, rfl, ?_⟩
  exact BialgHom.coe_algHom_injective hBase

end

end EValuesFactorization
