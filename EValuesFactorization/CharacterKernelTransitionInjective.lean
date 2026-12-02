import EValuesFactorization.CharacterStageEmbedding
import EValuesFactorization.SplitHopfTensor

/-! The geometric kernel coordinate maps inherit injectivity from the
embeddings of the base-changed stages. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

section Chart

variable {k Q H B : Type*} [CommRing k] [CommRing Q] [CommRing H] [CommRing B]
  [HopfAlgebra k Q] [HopfAlgebra k H] [Algebra k B]
  (b : Q →ₐc[k] H) (r : H →ₐ[k] B)

private def characterKernelRingChart :
    letI : Algebra Q H := (b : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := (r.comp (b : Q →ₐ[k] H)).toRingHom.toAlgebra
    B ⊗[Q] H ≃+* B ⊗[k] (H ⧸ hopfKernelIdeal b) :=
  (splitHopfTensor b r).toRingEquiv

private theorem characterKernelRingChart_tmul_one (a : B) :
    letI : Algebra Q H := (b : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := (r.comp (b : Q →ₐ[k] H)).toRingHom.toAlgebra
    characterKernelRingChart b r (a ⊗ₜ[Q] (1 : H)) =
      a ⊗ₜ[k] (1 : H ⧸ hopfKernelIdeal b) :=
  (splitHopfTensor b r).commutes a

end Chart

variable {k Q B H J : Type*} [CommRing k] [CommRing Q] [CommRing B]
  [CommRing H] [CommRing J] [HopfAlgebra k Q] [HopfAlgebra k B]
  [HopfAlgebra k H] [HopfAlgebra k J]
  (d : Q →ₐc[k] B) (b : Q →ₐc[k] H) (c : B →ₐc[k] J) (i : H →ₐc[k] J)
  (h : i.comp b = c.comp d)
  (s : J →ₐ[k] B) (hs : s.comp (c : B →ₐ[k] J) = AlgHom.id k B)

local notation "d₀" => (d : Q →ₐ[k] B)
local notation "b₀" => (b : Q →ₐ[k] H)
local notation "c₀" => (c : B →ₐ[k] J)
local notation "i₀" => (i : H →ₐ[k] J)
local notation "h₀" => congrArg (fun f : Q →ₐc[k] J => (f : Q →ₐ[k] J)) h

include hs in
set_option maxHeartbeats 1500000 in
/-- Compare the two kernel charts over the full character group algebra. -/
theorem hopfKernelTransition_injective_of_stageTensorMultiplication
    (hi : Injective (stageTensorMultiplication d₀ b₀ c₀ i₀ h₀)) :
    Injective (hopfKernelTransition b c i d h₀) := by
  let r := s.comp i₀
  have hAlg : AlgHom.comp i₀ b₀ = AlgHom.comp c₀ d₀ := h₀
  have hr : r.comp b₀ = d₀ := by
    rw [show r = s.comp i₀ from rfl, AlgHom.comp_assoc, hAlg, ← AlgHom.comp_assoc, hs, AlgHom.id_comp]
  have hSmall : AlgHom.comp i₀ b₀ = AlgHom.comp c₀ (r.comp b₀) := by rw [hr]; exact hAlg
  have hLarge : (AlgHom.id k J).comp c₀ = AlgHom.comp c₀ (s.comp c₀) := by
    rw [hs, AlgHom.id_comp, AlgHom.comp_id]
  letI : Algebra Q H := (AlgHom.toRingHom b₀).toAlgebra
  letI : Algebra Q B := (r.comp b₀).toRingHom.toAlgebra
  let μ := stageTensorMultiplication (r.comp b₀) b₀ c₀ i₀ hSmall
  have hμ : Injective μ := by
    let P (a : Q →ₐ[k] B) := ∀ ha : AlgHom.comp i₀ b₀ = AlgHom.comp c₀ a,
      Injective (stageTensorMultiplication a b₀ c₀ i₀ ha)
    have hd : P d₀ := fun _ => hi
    exact ((congrArg P hr).mpr hd) hSmall
  let D := H ⧸ hopfKernelIdeal b
  let E := J ⧸ hopfKernelIdeal c
  let κ : D →ₐ[k] E := hopfKernelTransition b c i d h₀
  let e := characterKernelRingChart b r
  let e' := characterKernelRingChart c s
  let p : B ⊗[k] D →+* B ⊗[k] E :=
    (Algebra.TensorProduct.map (AlgHom.id B B) κ).toRingHom
  letI : Algebra B J := (AlgHom.toRingHom c₀).toAlgebra
  letI : Algebra B B := (s.comp c₀).toRingHom.toAlgebra
  let ν := stageTensorMultiplication (s.comp c₀) c₀ c₀ (AlgHom.id k J) hLarge
  let g : B ⊗[Q] H →+* B ⊗[B] J := e'.symm.toRingHom.comp (p.comp e.toRingHom)
  have hright (x : H) : g ((1 : B) ⊗ₜ[Q] x) = (1 : B) ⊗ₜ[B] i x := by
    apply e'.injective
    change e' (e'.symm (p (e ((1 : B) ⊗ₜ[Q] x)))) = e' ((1 : B) ⊗ₜ[B] i x)
    rw [RingEquiv.apply_symm_apply]
    exact splitHopfTensor_natural_on_stage b r c s i κ (hopfKernelTransition_comp b c i d h₀) rfl x
  have hleft (a : B) : g (a ⊗ₜ[Q] (1 : H)) = a ⊗ₜ[B] (1 : J) := by
    apply e'.injective
    change e' (e'.symm (p (e (a ⊗ₜ[Q] (1 : H))))) = e' (a ⊗ₜ[B] (1 : J))
    have h₁ : e (a ⊗ₜ[Q] (1 : H)) = a ⊗ₜ[k] (1 : D) := characterKernelRingChart_tmul_one b r a
    have h₂ : e' (a ⊗ₜ[B] (1 : J)) = a ⊗ₜ[k] (1 : E) := characterKernelRingChart_tmul_one c s a
    rw [RingEquiv.apply_symm_apply, h₁, h₂]
    change a ⊗ₜ[k] κ 1 = a ⊗ₜ[k] (1 : E)
    rw [map_one]
  have htmul (a : B) (x : H) : g (a ⊗ₜ[Q] x) = a ⊗ₜ[B] i x := by
    have h₁ : (a ⊗ₜ[Q] x : B ⊗[Q] H) = (a ⊗ₜ[Q] (1 : H)) * ((1 : B) ⊗ₜ[Q] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h₁, map_mul, hleft, hright, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hFactor (t : B ⊗[Q] H) : μ t = ν (g t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      rw [htmul]
      exact rfl
  have hp : Injective p := by
    intro x y he
    apply e.symm.injective
    apply hμ
    rw [hFactor, hFactor]
    exact congrArg (fun z => ν (e'.symm z)) (by
      change p (e (e.symm x)) = p (e (e.symm y))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact he)
  let ε := Bialgebra.counitAlgHom k B
  let l : B ⊗[k] D →ₐ[k] D := (Algebra.TensorProduct.lid k D).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k D))
  intro x y he
  have ht : (1 : B) ⊗ₜ[k] x = (1 : B) ⊗ₜ[k] y := hp (by
    change p ((1 : B) ⊗ₜ[k] x) = p ((1 : B) ⊗ₜ[k] y)
    exact congrArg ((1 : B) ⊗ₜ[k] ·) he)
  have hl (z : D) : l ((1 : B) ⊗ₜ[k] z) = z := by
    change Algebra.TensorProduct.lid k D
      (Algebra.TensorProduct.map ε (AlgHom.id k D) ((1 : B) ⊗ₜ[k] z)) = z
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Algebra.TensorProduct.lid_tmul, one_smul]
  simpa only [hl] using congrArg l ht

end

end EValuesFactorization
