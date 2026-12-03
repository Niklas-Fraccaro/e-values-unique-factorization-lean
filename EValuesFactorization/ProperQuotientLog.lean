import EValuesFactorization.AbsoluteFiniteSemidirectCoordinate
import EValuesFactorization.HopfPointTower
import EValuesFactorization.PolynomialLogAdjoining

/-! The proper absolute quotient forgets all translations of the original
logarithm, even when it absorbs the additive action through the adjoint group. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct Polynomial

universe u

variable {k R P G J H D : Type u} {C : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [Algebra k R] [CommRing P] [Algebra k P] [IsDomain P]
  [Algebra R P] [IsScalarTower k R P]
  [CommRing G] [HopfAlgebra k G] [CommRing J] [HopfAlgebra k J] [Group C]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]

local instance properQuotientLogAbsPoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance properQuotientLogRelPoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance properQuotientLogAdjPoints : Group (D →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 1500000 in
/-- The kernel of the actual proper quotient supplies every scalar
translation. The original logarithm is transcendental over the marked
lower quotient, in its literal embedding. -/
theorem properQuotient_log_eval₂_injective
    (T : AffineHopfTorsor k R P G) (A : Subalgebra R P) (Y : AffineHopfTorsor k R A J)
    (f : J →ₐc[k] G)
    (hρ : ∀ a, Algebra.TensorProduct.map A.val (f : J →ₐ[k] G) (Y.coaction a) = T.coaction (A.val a))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (i : D →ₐc[k] H) (hi : Injective i)
    (m : Multiplicative k → (D →ₐ[k] k))
    (l : (D →ₐ[k] k) → C → (J →ₐ[k] k))
    (hOne : l 1 1 = Bialgebra.counitAlgHom k J)
    (hEval : ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : J →ₐ[k] G) =
      l ((p.comp (i : D →ₐ[k] H)) * m a) c)
    (s : P)
    (hDeck : ∀ p c a, affineTorsorPointEndomorphism T (F ⟨p, (c, a)⟩) s =
      s + algebraMap k P a.toAdd) :
    Injective (Polynomial.eval₂RingHom A.val.toRingHom s) := by
  let e : A →ₐ[k] P := A.val.restrictScalars k
  apply polynomial_eval₂_injective_of_translations e Subtype.val_injective s
  intro t
  let a := Multiplicative.ofAdd t
  have hSurj : Surjective (fun p : H →ₐ[k] k => p.comp (i : D →ₐ[k] H)) :=
    hopfPointRestriction_surjective_of_injective (k := k) (Q := D) (H := H) i hi
  obtain ⟨p, hp⟩ := hSurj ((m a)⁻¹)
  change p.comp (i : D →ₐ[k] H) = (m a)⁻¹ at hp
  let g := F ⟨p, (1, a)⟩
  let σ := affineTorsorPointEndomorphism T g
  have hg : g.comp (f : J →ₐ[k] G) = Bialgebra.counitAlgHom k J := by
    change (F ⟨p, (1, a)⟩).comp (f : J →ₐ[k] G) = _
    rw [hEval, hp, inv_mul_cancel, hOne]
  refine ⟨σ.restrictScalars k, ?_, hDeck p 1 a⟩
  apply AlgHom.ext
  intro y
  let u := (Algebra.ofId k P).comp g
  let H₁ : P ⊗[k] G →ₐ[k] P := tensorPoint (AlgHom.id k P) u
  let H₂ : A ⊗[k] J →ₐ[k] A :=
    tensorPoint (AlgHom.id k A) ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k J))
  have hTensor : H₁.comp (Algebra.TensorProduct.map e (f : J →ₐ[k] G)) = e.comp H₂ := by
    apply Algebra.TensorProduct.ext'
    intro x z
    change H₁ (e x ⊗ₜ[k] f z) = e (H₂ (x ⊗ₜ[k] z))
    rw [tensorPoint_tmul, tensorPoint_tmul]
    have h : g (f z) = Bialgebra.counitAlgHom k J z := AlgHom.congr_fun hg z
    simp only [u, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, h, map_mul, AlgHom.commutes]
  have hY : H₂ (Y.coaction y) = y := by
    have h := AlgHom.congr_fun (Y.actPoint_one (AlgHom.id R A)) y
    exact h
  change H₁ (T.coaction (A.val y)) = e y
  have h := hρ y
  change Algebra.TensorProduct.map e (f : J →ₐ[k] G) (Y.coaction y) = T.coaction (A.val y) at h
  rw [← h]
  change (H₁.comp (Algebra.TensorProduct.map e (f : J →ₐ[k] G))) (Y.coaction y) = _
  rw [hTensor]
  exact congrArg e hY

end

end EValuesFactorization
