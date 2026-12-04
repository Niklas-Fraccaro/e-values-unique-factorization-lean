import EValuesFactorization.HopfDominanceFromDifferential
import EValuesFactorization.HopfInvariantDifferentialTransport
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! Products of commutative Hopf coordinate maps, with a criterion for
injectivity from the original maps on invariant Lie derivatives. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k A B H : Type u} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing H] [HopfAlgebra k H]

/-- The scalar map is a Hopf coordinate map. -/
def scalarHopfMap (S : Type u) [CommRing S] [HopfAlgebra k S] : k →ₐc[k] S := by
  let j := Algebra.ofId k S
  have hε : (Bialgebra.counitAlgHom k S).comp j = Bialgebra.counitAlgHom k k := Subsingleton.elim _ _
  have hΔ : (Algebra.TensorProduct.map j j).comp (Bialgebra.comulAlgHom k k) =
      (Bialgebra.comulAlgHom k S).comp j := Subsingleton.elim _ _
  exact BialgHom.ofAlgHom j (congrArg AlgHom.toLinearMap hε) (congrArg AlgHom.toLinearMap hΔ)

/-- Inclusion of the left factor as a Hopf coordinate map. -/
def hopfTensorIncludeLeft : A →ₐc[k] A ⊗[k] B :=
  (Bialgebra.TensorProduct.map (BialgHom.id k A) (scalarHopfMap (k := k) B)).comp
    (Bialgebra.TensorProduct.rid k A).symm.toBialgHom

/-- Inclusion of the right factor as a Hopf coordinate map. -/
def hopfTensorIncludeRight : B →ₐc[k] A ⊗[k] B :=
  (Bialgebra.TensorProduct.map (scalarHopfMap (k := k) A) (BialgHom.id k B)).comp
    (Bialgebra.TensorProduct.lid k B).symm.toBialgHom

@[simp]
theorem hopfTensorIncludeLeft_apply (x : A) :
    hopfTensorIncludeLeft (k := k) (B := B) x = x ⊗ₜ[k] (1 : B) := by
  change Bialgebra.TensorProduct.map (BialgHom.id k A) (scalarHopfMap (k := k) B)
    ((Bialgebra.TensorProduct.rid k A).symm x) = _
  rw [Bialgebra.TensorProduct.rid_symm_apply, Bialgebra.TensorProduct.map_tmul, map_one]
  rfl

@[simp]
theorem hopfTensorIncludeRight_apply (y : B) :
    hopfTensorIncludeRight (k := k) (A := A) y = (1 : A) ⊗ₜ[k] y := by
  change Bialgebra.TensorProduct.map (scalarHopfMap (k := k) A) (BialgHom.id k B)
    ((Bialgebra.TensorProduct.lid k B).symm y) = _
  rw [Bialgebra.TensorProduct.lid_symm_apply, Bialgebra.TensorProduct.map_tmul, map_one]
  rfl

set_option maxHeartbeats 850000 in
/-- Multiplication of the images of two coordinate maps is a Hopf map
from their tensor product. -/
def hopfTensorProductLift (f : A →ₐc[k] H) (g : B →ₐc[k] H) :
    (A ⊗[k] B) →ₐc[k] H := by
  let X := A ⊗[k] B
  let j := hopfTensorIncludeLeft (k := k) (A := A) (B := B)
  let s := hopfTensorIncludeRight (k := k) (A := A) (B := B)
  let l := Algebra.TensorProduct.productMap (f : A →ₐ[k] H) (g : B →ₐ[k] H)
  have hj : l.comp (j : A →ₐ[k] X) = (f : A →ₐ[k] H) := by
    apply AlgHom.ext
    intro a
    change l (j a) = f a
    rw [hopfTensorIncludeLeft_apply]
    change f a * g 1 = f a
    rw [map_one, mul_one]
  have hs : l.comp (s : B →ₐ[k] X) = (g : B →ₐ[k] H) := by
    apply AlgHom.ext
    intro b
    change l (s b) = g b
    rw [hopfTensorIncludeRight_apply]
    change f 1 * g b = g b
    rw [map_one, one_mul]
  have hε : (Bialgebra.counitAlgHom k H).comp l = Bialgebra.counitAlgHom k X := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change Bialgebra.counitAlgHom k H (f a * g b) = Bialgebra.counitAlgHom k X (a ⊗ₜ[k] b)
    have hf : Bialgebra.counitAlgHom k H (f a) = Bialgebra.counitAlgHom k A a :=
      AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp f) a
    have hg : Bialgebra.counitAlgHom k H (g b) = Bialgebra.counitAlgHom k B b :=
      AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp g) b
    rw [map_mul, hf, hg]
    rfl
  let δX := Bialgebra.comulAlgHom k X
  let δH := Bialgebra.comulAlgHom k H
  let m := Algebra.TensorProduct.map l l
  have hΔ : m.comp δX = δH.comp l := by
    have hLeft : (m.comp δX).comp (j : A →ₐ[k] X) = (δH.comp l).comp (j : A →ₐ[k] X) := by
      rw [AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom j,
        ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hj,
        BialgHomClass.map_comp_comulAlgHom f, AlgHom.comp_assoc, hj]
    have hRight : (m.comp δX).comp (s : B →ₐ[k] X) = (δH.comp l).comp (s : B →ₐ[k] X) := by
      rw [AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom s,
        ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hs,
        BialgHomClass.map_comp_comulAlgHom g, AlgHom.comp_assoc, hs]
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      have he := AlgHom.congr_fun hLeft a
      change m (δX (j a)) = δH (l (j a)) at he
      rw [hopfTensorIncludeLeft_apply] at he
      exact he
    · apply AlgHom.ext
      intro b
      have he := AlgHom.congr_fun hRight b
      change m (δX (s b)) = δH (l (s b)) at he
      rw [hopfTensorIncludeRight_apply] at he
      exact he
  exact BialgHom.ofAlgHom l (congrArg AlgHom.toLinearMap hε) (congrArg AlgHom.toLinearMap hΔ)

@[simp]
theorem hopfTensorProductLift_tmul (f : A →ₐc[k] H) (g : B →ₐc[k] H) (a : A) (b : B) :
    hopfTensorProductLift f g (a ⊗ₜ[k] b) = f a * g b := rfl

@[simp]
theorem hopfTensorProductLift_comp_left (f : A →ₐc[k] H) (g : B →ₐc[k] H) :
    (hopfTensorProductLift f g).comp hopfTensorIncludeLeft = f := by
  apply BialgHom.ext
  intro a
  change hopfTensorProductLift f g (hopfTensorIncludeLeft (k := k) (B := B) a) = f a
  rw [hopfTensorIncludeLeft_apply, hopfTensorProductLift_tmul, map_one, mul_one]

@[simp]
theorem hopfTensorProductLift_comp_right (f : A →ₐc[k] H) (g : B →ₐc[k] H) :
    (hopfTensorProductLift f g).comp hopfTensorIncludeRight = g := by
  apply BialgHom.ext
  intro b
  change hopfTensorProductLift f g (hopfTensorIncludeRight (k := k) (A := A) b) = g b
  rw [hopfTensorIncludeRight_apply, hopfTensorProductLift_tmul, map_one, one_mul]

set_option maxHeartbeats 850000 in
/-- The two factor restrictions determine an invariant derivative on
the tensor product. -/
theorem hopfTensorLie_ext (x y : hopfInvariantDerivations k (A ⊗[k] B))
    (hA : hopfInvariantDerivationsMap hopfTensorIncludeLeft x =
      hopfInvariantDerivationsMap hopfTensorIncludeLeft y)
    (hB : hopfInvariantDerivationsMap hopfTensorIncludeRight x =
      hopfInvariantDerivationsMap hopfTensorIncludeRight y) : x = y := by
  let X := A ⊗[k] B
  let ε := Bialgebra.counitAlgHom k X
  let dx := ε.toLinearMap.comp x.val.toLinearMap
  let dy := ε.toLinearMap.comp y.val.toLinearMap
  have ha (a : A) : dx (a ⊗ₜ[k] (1 : B)) = dy (a ⊗ₜ[k] (1 : B)) := by
    have hx := hopfInvariantDerivationsMap_counit (hopfTensorIncludeLeft (k := k) (B := B)) x a
    have hy := hopfInvariantDerivationsMap_counit (hopfTensorIncludeLeft (k := k) (B := B)) y a
    rw [hA, hy] at hx
    simpa only [hopfTensorIncludeLeft_apply] using hx.symm
  have hb (b : B) : dx ((1 : A) ⊗ₜ[k] b) = dy ((1 : A) ⊗ₜ[k] b) := by
    have hx := hopfInvariantDerivationsMap_counit (hopfTensorIncludeRight (k := k) (A := A)) x b
    have hy := hopfInvariantDerivationsMap_counit (hopfTensorIncludeRight (k := k) (A := A)) y b
    rw [hB, hy] at hx
    simpa only [hopfTensorIncludeRight_apply] using hx.symm
  have hEq : dx = dy := by
    apply TensorProduct.ext'
    intro a b
    let c : X := a ⊗ₜ[k] (1 : B)
    let d : X := (1 : A) ⊗ₜ[k] b
    have he : c * d = a ⊗ₜ[k] b := by
      change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = a ⊗ₜ[k] b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hMul (v : hopfInvariantDerivations k X) : ε (v.val (c * d)) =
        ε c * ε (v.val d) + ε d * ε (v.val c) := by
      rw [Derivation.leibniz, map_add ε, smul_eq_mul, smul_eq_mul, map_mul ε, map_mul ε]
    rw [← he]
    change ε (x.val (c * d)) = ε (y.val (c * d))
    rw [hMul, hMul]
    exact congrArg₂ (· + ·) (congrArg (ε c * ·) (hb b)) (congrArg (ε d * ·) (ha a))
  exact hopfInvariantDerivations_ext x y (fun z => DFunLike.congr_fun hEq z)

/-- If both factor tangents lift simultaneously, multiplication of their
Hopf coordinates is injective. -/
theorem hopfTensorProductLift_injective_of_jointLie_lift [CharZero k]
    [IsDomain (A ⊗[k] B)] [Algebra.FiniteType k (A ⊗[k] B)]
    (f : A →ₐc[k] H) (g : B →ₐc[k] H)
    (h : ∀ a : hopfInvariantDerivations k A, ∀ b : hopfInvariantDerivations k B,
      ∃ z : hopfInvariantDerivations k H,
        hopfInvariantDerivationsMap f z = a ∧ hopfInvariantDerivationsMap g z = b) :
    Injective (hopfTensorProductLift f g) := by
  apply injective_hopfMap_of_surjective_differential
  intro x
  obtain ⟨z, ha, hb⟩ := h (hopfInvariantDerivationsMap hopfTensorIncludeLeft x)
    (hopfInvariantDerivationsMap hopfTensorIncludeRight x)
  refine ⟨z, hopfTensorLie_ext _ _ ?_ ?_⟩
  · rw [← hopfInvariantDerivationsMap_comp_apply, hopfTensorProductLift_comp_left]
    exact ha
  · rw [← hopfInvariantDerivationsMap_comp_apply, hopfTensorProductLift_comp_right]
    exact hb

end
end EValuesFactorization
