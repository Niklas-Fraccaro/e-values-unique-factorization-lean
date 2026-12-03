import EValuesFactorization.HopfMapFromPoints
import Mathlib.RingTheory.TensorProduct.Pi
import WideE.HopfPointGroup
import WideE.HopfRestriction

/-! Coordinate maps for a finite group acting on an affine Hopf group. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k D C : Type*} [Field k] [CommRing D] [HopfAlgebra k D]
  [Group C] [Fintype C] [DecidableEq C]

local notation "M" => C → D

private def finiteSemidirectTensorChart : (M ⊗[k] M) ≃ₐ[k] (C → C → D ⊗[k] D) :=
  (Algebra.TensorProduct.comm k M M).trans
    ((Algebra.TensorProduct.piRight k k M (fun _ : C => D)).trans
      (AlgEquiv.piCongrRight fun _ : C => (Algebra.TensorProduct.comm k M D).trans
        (Algebra.TensorProduct.piRight k k D (fun _ : C => D))))

private theorem finiteSemidirectTensorChart_tmul (a b : M) (c d : C) :
    finiteSemidirectTensorChart (k := k) (D := D) (C := C) (a ⊗ₜ[k] b) c d = a c ⊗ₜ[k] b d := by
  rw [finiteSemidirectTensorChart, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul,
    AlgEquiv.trans_apply, Algebra.TensorProduct.piRight_tmul]
  change ((Algebra.TensorProduct.comm k M D).trans (Algebra.TensorProduct.piRight k k D (fun _ : C => D)))
    (b ⊗ₜ[k] a c) d = _
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.piRight_tmul]

/-- Comultiplication for the branchwise multiplication
`(p,c)(q,d) = (p θ(c)(q),cd)`. -/
def finiteSemidirectComul (θ : C → D →ₐ[k] D) : M →ₐ[k] M ⊗[k] M :=
  (finiteSemidirectTensorChart (k := k) (D := D) (C := C)).symm.toAlgHom.comp
    (Pi.algHom k (fun _ : C => C → D ⊗[k] D) fun c =>
      Pi.algHom k (fun _ : C => D ⊗[k] D) fun d =>
        (Algebra.TensorProduct.map (AlgHom.id k D) (θ c)).comp
          ((Bialgebra.comulAlgHom k D).comp (Pi.evalAlgHom k (fun _ : C => D) (c * d))))

/-- Inversion on the cyclic component `c` uses the inverse component and
the corresponding conjugation action on the connected factor. -/
def finiteSemidirectAntipode (θ : C → D →ₐ[k] D) : M →ₐ[k] M :=
  Pi.algHom k (fun _ : C => D) fun c =>
    ((hopfAntipodeAlgHom k D).comp (θ c⁻¹)).comp (Pi.evalAlgHom k (fun _ : C => D) c⁻¹)

/-- Evaluate a point on its prescribed cyclic branch. -/
def finiteSemidirectPoint (p : D →ₐ[k] k) (c : C) : M →ₐ[k] k :=
  p.comp (Pi.evalAlgHom k (fun _ : C => D) c)

theorem finiteSemidirectComul_point (θ : C → D →ₐ[k] D)
    (p q : D →ₐ[k] k) (c d : C) (a : M) :
    tensorPoint (finiteSemidirectPoint p c) (finiteSemidirectPoint q d) (finiteSemidirectComul θ a) =
      finiteSemidirectPoint (hopfPointMul p (q.comp (θ c))) (c * d) a := by
  let e : (M ⊗[k] M) ≃ₐ[k] (C → C → D ⊗[k] D) := finiteSemidirectTensorChart
  let v : (C → C → D ⊗[k] D) →ₐ[k] D ⊗[k] D :=
    (Pi.evalAlgHom k (fun _ : C => D ⊗[k] D) d).comp (Pi.evalAlgHom k (fun _ : C => C → D ⊗[k] D) c)
  have h : tensorPoint (finiteSemidirectPoint p c) (finiteSemidirectPoint q d) =
      (tensorPoint p q).comp (v.comp e.toAlgHom) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [tensorPoint_tmul]
    change p (a c) * q (b d) = tensorPoint p q (e (a ⊗ₜ[k] b) c d)
    rw [show e (a ⊗ₜ[k] b) c d = a c ⊗ₜ[k] b d from finiteSemidirectTensorChart_tmul a b c d,
      tensorPoint_tmul]
  rw [h]
  have hmap : (tensorPoint p q).comp (Algebra.TensorProduct.map (AlgHom.id k D) (θ c)) =
      tensorPoint p (q.comp (θ c)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPoint_tmul]
  let z := Bialgebra.comulAlgHom k D (a (c * d))
  change tensorPoint p q (e (finiteSemidirectComul θ a) c d) = tensorPoint p (q.comp (θ c)) z
  change tensorPoint p q (e (e.symm _) c d) = tensorPoint p (q.comp (θ c)) z
  rw [e.apply_symm_apply]
  exact AlgHom.congr_fun hmap z

theorem finiteSemidirectAntipode_point (θ : C → D →ₐ[k] D)
    (p : D →ₐ[k] k) (c : C) (a : M) :
    finiteSemidirectPoint p c (finiteSemidirectAntipode θ a) =
      finiteSemidirectPoint ((p.comp (hopfAntipodeAlgHom k D)).comp (θ c⁻¹)) c⁻¹ a := rfl

section Quotient

variable {G : Type*} [CommRing G] [HopfAlgebra k G]

local instance finiteSemidirectSourcePoints : Group (G →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 1300000 in
/-- A regular injection realizing the semidirect point quotient transports
the literal coordinate comultiplication and antipode from the source group. -/
theorem finiteSemidirectMaps_compatible
    (θ : C → D →ₐ[k] D) (f : M →ₐ[k] G) (τ : (G →ₐ[k] k) → (D →ₐ[k] k) × C)
    (hSep : ∀ b : G, b ≠ 0 → ∃ p : G →ₐ[k] k, p b ≠ 0)
    (hEval : ∀ p, p.comp f = finiteSemidirectPoint (τ p).1 (τ p).2)
    (hMul : ∀ p q, τ (p * q) =
      (hopfPointMul (τ p).1 ((τ q).1.comp (θ (τ p).2)), (τ p).2 * (τ q).2))
    (hInv : ∀ p, τ p⁻¹ =
      (((τ p).1.comp (hopfAntipodeAlgHom k D)).comp (θ (τ p).2⁻¹), (τ p).2⁻¹)) :
    (∀ a, Algebra.TensorProduct.map f f (finiteSemidirectComul θ a) = Bialgebra.comulAlgHom k G (f a)) ∧
    ∀ a, f (finiteSemidirectAntipode θ a) = HopfAlgebra.antipode (R := k) (A := G) (f a) := by
  classical
  constructor
  · intro a
    by_contra h
    obtain ⟨p, q, hpq⟩ := tensorPoint_separates_of_separates hSep _ (sub_ne_zero.mpr h)
    apply hpq
    rw [map_sub, sub_eq_zero]
    have hmap : (tensorPoint p q).comp (Algebra.TensorProduct.map f f) = tensorPoint (p.comp f) (q.comp f) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul]
    change ((tensorPoint p q).comp (Algebra.TensorProduct.map f f)) (finiteSemidirectComul θ a) = (p * q) (f a)
    rw [hmap, hEval p, hEval q, finiteSemidirectComul_point]
    have h₁ := AlgHom.congr_fun (hEval (p * q)) a
    rw [hMul] at h₁
    exact h₁.symm
  · intro a
    by_contra h
    obtain ⟨p, hp⟩ := hSep _ (sub_ne_zero.mpr h)
    apply hp
    rw [map_sub, sub_eq_zero]
    rw [← hopfAntipodeAlgHom_apply]
    change (p.comp f) (finiteSemidirectAntipode θ a) = (p⁻¹ : G →ₐ[k] k) (f a)
    rw [hEval p, finiteSemidirectAntipode_point]
    have h₁ := AlgHom.congr_fun (hEval p⁻¹) a
    rw [hInv] at h₁
    exact h₁.symm

end Quotient

end EValuesFactorization
