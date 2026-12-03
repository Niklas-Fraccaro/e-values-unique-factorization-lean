import EValuesFactorization.TorsorPointDeckAction

/-! The marked cyclic point induces the downstairs deck generator of the
connected residual torsor. -/

open scoped TensorProduct

namespace EValuesFactorization

open WideE

noncomputable section

variable {k B S D C J : Type*} [Field k] [CommRing B] [CommRing S] [CommRing D] [CommRing J]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  [Group C] [HopfAlgebra k D] [HopfAlgebra k J]

local instance cyclicConnectedPointGroup : Group (D →ₐ[k] k) := hopfPointGroup
local instance cyclicAbsolutePointGroup : Group (J →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The marked semidirect multiplication supplies the exact cyclic period
and the twisted connected coaction on the original proper quotient. -/
theorem exists_markedSemidirectDeckAction (T : AffineHopfTorsor k B S J)
    (u : J ≃ₐ[k] (C → D)) (l : (D →ₐ[k] k) → C → (J →ₐ[k] k)) (π : J →ₐ[k] D)
    (θ : C →* MulAut (D →ₐ[k] k)) (θc : C → D →ₐ[k] D)
    (hθ : ∀ c p, θ c p = p.comp (θc c))
    (hl : ∀ p c a, l p c a = p (u a c)) (hπ : ∀ a, π a = u a 1)
    (hOne : l (Bialgebra.counitAlgHom k D) 1 = Bialgebra.counitAlgHom k J)
    (hMul : ∀ p q c d, hopfPointMul (l p c) (l q d) =
      l (hopfPointMul p (q.comp (θc c))) (c * d))
    (hSep : ∀ a : D, a ≠ 0 → ∃ p : D →ₐ[k] k, p a ≠ 0)
    (c : C) {q : ℕ} (hOrder : c ^ q = 1) :
    let p := l (Bialgebra.counitAlgHom k D) c
    let σ := (Algebra.TensorProduct.map (AlgHom.id B S) π).comp T.coaction
    ∃ E : S ≃ₐ[B] S, E.toAlgHom = torsorPointDeckMap T p ∧ E ^ q = 1 ∧
      ∀ a, σ (E a) = Algebra.TensorProduct.map E.toAlgHom (θc c⁻¹) (σ a) := by
  intro p σ
  let ε : D →ₐ[k] k := Bialgebra.counitAlgHom k D
  have hε : ε = (1 : D →ₐ[k] k) := rfl
  have hPeriod : p ^ q = 1 := by
    have hPow (n : ℕ) : p ^ n = l ε (c ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero]; exact hOne.symm
      | succ n hn =>
        rw [pow_succ, hn, pow_succ]
        change hopfPointMul (l ε (c ^ n)) (l ε c) = _
        rw [hMul, ← hθ, hε, map_one]
        exact congrArg (fun z : D →ₐ[k] k => l z (c ^ n * c)) (one_mul 1)
    rw [hPow, hOrder]
    exact hOne
  have hPoint (z : D →ₐ[k] k) : z.comp π = l z 1 :=
    AlgHom.ext fun a => (congrArg z (hπ a)).trans (hl z 1 a).symm
  have hConj (z : D →ₐ[k] k) : hopfPointMul (z.comp π) p =
      hopfPointMul p ((z.comp (θc c⁻¹)).comp π) := by
    rw [hPoint z, hPoint (z.comp (θc c⁻¹))]
    change hopfPointMul (l z 1) (l ε c) = hopfPointMul (l ε c) (l (z.comp (θc c⁻¹)) 1)
    rw [hMul, hMul, one_mul, mul_one]
    simp only [← hθ]
    have hAct : θ c (θ c⁻¹ z) = z := by
      change (θ c * θ c⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one] <;> rfl
    rw [hAct, hε, map_one]
    have hlm : hopfPointMul z (1 : D →ₐ[k] k) = z := mul_one z
    have hrm : hopfPointMul (1 : D →ₐ[k] k) z = z := one_mul z
    rw [hlm, hrm]
  let E := torsorPointDeckAction T p
  refine ⟨E, rfl, torsorPointDeckAction_pow T p hPeriod, ?_⟩
  exact torsorPointDeckAction_twists_coaction T π (θc c⁻¹) p
    (torsorDeck_conjugation_of_points π (θc c⁻¹) p hSep hConj)

end

end EValuesFactorization
