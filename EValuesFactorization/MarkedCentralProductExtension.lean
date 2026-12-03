import EValuesFactorization.CentralKummerDifferential
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Finiteness, étaleness and faithful flatness for the marked product map. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

attribute [local instance 2000] Algebra.toModule

private theorem tensorLeft_faithfullyFlat
    {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [IsScalarTower k A B]
    [Module.FaithfullyFlat A B] :
    letI : Algebra (A ⊗[k] C) (B ⊗[k] C) :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k C)).toAlgebra
    Module.FaithfullyFlat (A ⊗[k] C) (B ⊗[k] C) := by
  let j := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k C)
  letI : Algebra (A ⊗[k] C) (B ⊗[k] C) := j.toAlgebra
  let e : ((A ⊗[k] C) ⊗[A] B) ≃ₐ[A] B ⊗[k] C :=
    (Algebra.TensorProduct.comm A (A ⊗[k] C) B).trans
      (Algebra.TensorProduct.cancelBaseChange k A A B C)
  have he (z : A ⊗[k] C) : e (z ⊗ₜ[A] (1 : B)) = j z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a c =>
      change Algebra.TensorProduct.cancelBaseChange k A A B C ((1 : B) ⊗ₜ[A] (a ⊗ₜ[k] c)) =
        j (a ⊗ₜ[k] c)
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
  let e' : ((A ⊗[k] C) ⊗[A] B) ≃ₐ[A ⊗[k] C] B ⊗[k] C :=
    { e.toRingEquiv with commutes' := he }
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e'.symm.toLinearEquiv

private theorem tensorRight_faithfullyFlat
    {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [IsScalarTower k A B]
    [Module.FaithfullyFlat A B] :
    letI : Algebra (C ⊗[k] A) (C ⊗[k] B) :=
      (Algebra.TensorProduct.map (AlgHom.id k C) (IsScalarTower.toAlgHom k A B)).toAlgebra
    Module.FaithfullyFlat (C ⊗[k] A) (C ⊗[k] B) := by
  let X := C ⊗[k] A
  let X' := A ⊗[k] C
  let Y := C ⊗[k] B
  let Y' := B ⊗[k] C
  let i := IsScalarTower.toAlgHom k A B
  let f : X' →ₐ[k] Y' := Algebra.TensorProduct.map i (AlgHom.id k C)
  let g : X →ₐ[k] Y := Algebra.TensorProduct.map (AlgHom.id k C) i
  let r : X ≃ₐ[k] X' := Algebra.TensorProduct.comm k C A
  let s : Y' ≃ₐ[k] Y := Algebra.TensorProduct.comm k B C
  have hr : (s.toAlgHom.comp f).comp r.toAlgHom = g :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  letI : Algebra X X' := r.toRingHom.toAlgebra
  letI : Algebra X' Y' := f.toAlgebra
  letI : Algebra X Y' := (f.toRingHom.comp r.toRingHom).toAlgebra
  letI : Algebra X Y := g.toAlgebra
  letI : IsScalarTower X X' Y' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eX : X ≃ₐ[X] X' := {r.toRingEquiv with commutes' := fun _ => rfl}
  let eY : Y' ≃ₐ[X] Y := {s.toRingEquiv with commutes' := DFunLike.congr_fun hr}
  letI : Module.FaithfullyFlat X X' := Module.FaithfullyFlat.of_linearEquiv _ _ eX.symm.toLinearEquiv
  letI : Module.FaithfullyFlat X' Y' := tensorLeft_faithfullyFlat (k := k) (A := A) (B := B) (C := C)
  letI : Module.FaithfullyFlat X Y' := Module.FaithfullyFlat.trans X X' Y'
  exact Module.FaithfullyFlat.of_linearEquiv _ _ eY.symm.toLinearEquiv

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

variable {A J H : Type} [CommRing A] [CommRing J] [CommRing H]
  [Algebra κ A] [HopfAlgebra κ J] [HopfAlgebra κ H]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The literal upper map from the marked lower torsor is finite étale and
faithfully flat, including both the Kummer and central factors. -/
theorem markedCentralProductExtension (p : A ≃ₐ[κ] R ⊗[κ] J) (j : J →ₐc[κ] H)
    (hFinite : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Module.Finite J H)
    (hEtale : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Algebra.Etale J H)
    (hFlat : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Module.FaithfullyFlat J H)
    {e : ℕ} (he : 0 < e) :
    let f := (Algebra.TensorProduct.map (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom
    letI : Algebra A (R ⊗[κ] H) := f.toAlgebra
    Module.Finite A (R ⊗[κ] H) ∧ Algebra.Etale A (R ⊗[κ] H) ∧
      Module.FaithfullyFlat A (R ⊗[κ] H) := by
  let Q := KummerExtension κ e
  let X := R ⊗[κ] J
  let Y := Q ⊗[κ] J
  let Z := R ⊗[κ] H
  let j₀ : J →ₐ[κ] H := j
  letI : Algebra J H := j₀.toAlgebra
  letI : IsScalarTower κ J H := IsScalarTower.of_algHom j₀
  letI : Module.Finite J H := hFinite
  letI : Algebra.Etale J H := hEtale
  letI : Module.FaithfullyFlat J H := hFlat
  letI : Module.Free R Q := KummerExtension.free κ e he
  letI : Nontrivial Q := (KummerExtension.toLaurent κ e).symm.injective.nontrivial
  let a : X →ₐ[κ] Y := Algebra.TensorProduct.map (kummerAlgHom κ e) (AlgHom.id κ J)
  let b : Y →ₐ[κ] Z := Algebra.TensorProduct.map (AlgHom.id κ Q) j₀
  let g : X →ₐ[κ] Z := Algebra.TensorProduct.map (kummerAlgHom κ e) j₀
  have hComp : b.comp a = g := Algebra.TensorProduct.ext' fun _ _ => rfl
  letI : Algebra X Y := a.toAlgebra
  letI : Algebra Y Z := b.toAlgebra
  letI : Algebra X Z := g.toAlgebra
  letI : Module X Y := Algebra.toModule
  letI : Module Y Z := Algebra.toModule
  letI : Module X Z := Algebra.toModule
  letI : IsScalarTower X Y Z := IsScalarTower.of_algebraMap_eq fun x =>
    (DFunLike.congr_fun hComp x).symm
  letI : Module.FaithfullyFlat X Y := tensorLeft_faithfullyFlat (k := κ) (A := R) (B := Q) (C := J)
  letI : Module.FaithfullyFlat Y Z := tensorRight_faithfullyFlat (k := κ) (A := J) (B := H) (C := Q)
  letI : Module.FaithfullyFlat X Z := Module.FaithfullyFlat.trans X Y Z
  obtain ⟨hFin, hEt⟩ := centralKummerProduct_finiteEtale (A := J) (B := H) 1 e he
  letI : Module.Finite X Z := hFin
  letI : Algebra.Etale X Z := hEt
  letI : Algebra A X := p.toAlgHom.toAlgebra
  letI : Algebra A Z := (g.comp p.toAlgHom).toAlgebra
  letI : IsScalarTower A X Z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let pe : A ≃ₐ[A] X := {p.toRingEquiv with commutes' := fun _ => rfl}
  letI : Module.Finite A X := Module.Finite.equiv pe.toLinearEquiv
  letI : Algebra.FormallyEtale A A :=
    { comp_bijective := by
        intro X _ _ _ _
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Algebra.ofId A X, Subsingleton.elim _ _⟩⟩ }
  letI : Algebra.Etale A A := { finitePresentation := Algebra.FinitePresentation.self A }
  letI : Algebra.Etale A X := Algebra.Etale.of_equiv pe
  letI : Module.FaithfullyFlat A X := Module.FaithfullyFlat.of_linearEquiv _ _ pe.symm.toLinearEquiv
  exact ⟨Module.Finite.trans («R» := A) X Z, Algebra.Etale.comp A X Z,
    Module.FaithfullyFlat.trans A X Z⟩

end EValuesFactorization
