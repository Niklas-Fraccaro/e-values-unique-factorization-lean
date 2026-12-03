import EValuesFactorization.CoverRegularAction
import EValuesFactorization.CentralProductCoaction

/-! Read the regular multiplier of a finite cyclic deck step from the
identity section of the connected product. -/

open scoped TensorProduct

namespace EValuesFactorization

open WideE

noncomputable section

universe u

variable {k B H : Type u} [Field k] [CommRing B] [CommRing H]
  [Algebra k B] [HopfAlgebra k H]

local notation "S" => (B ⊗[k] H)
local notation "l" => (Algebra.TensorProduct.includeLeft : B →ₐ[k] S)
local notation "r" => (Algebra.TensorProduct.includeRight : H →ₐ[k] S)

private def productIdentitySection : S →ₐ[k] B :=
  tensorPoint (AlgHom.id k B)
    ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k H))

private theorem productIdentitySection_left (a : B) : productIdentitySection ((l) a) = a := by
  change tensorPoint (AlgHom.id k B) ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k H))
    (a ⊗ₜ[k] (1 : H)) = a
  rw [tensorPoint_tmul, AlgHom.id_apply, map_one, mul_one]

private theorem productIdentitySection_right :
    (productIdentitySection : S →ₐ[k] B).comp (r) = hopfPointOne := by
  apply AlgHom.ext
  intro a
  change tensorPoint (AlgHom.id k B) ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k H))
    ((1 : B) ⊗ₜ[k] a) = (Algebra.ofId k B) (Bialgebra.counitAlgHom k H a)
  rw [tensorPoint_tmul, AlgHom.id_apply, one_mul]
  rfl

set_option maxHeartbeats 850000 in
/-- The left multiplier is obtained by evaluating the conjugated deck
generator at the connected identity, and is regular on the same base. -/
theorem exists_regularCoverCoordinateStep_of_equivariant (E : S ≃ₐ[k] S)
    (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H)
    (hBase : ∀ a, E ((l) a) = (l) (ρ a))
    (hEquiv : ∀ a, productConstantCoaction k B H (E a) =
      Algebra.TensorProduct.map E.toAlgHom (θ : H →ₐ[k] H) (productConstantCoaction k B H a)) :
    ∃ σ : H →ₐ[k] B, E.toAlgHom = regularCoverCoordinateStep ρ θ σ := by
  let e : S →ₐ[k] B := productIdentitySection
  let σ : H →ₐ[k] B := e.comp (E.toAlgHom.comp (r))
  let t : H →ₐ[k] H := θ
  let P : S ⊗[k] H →ₐ[k] S := Algebra.TensorProduct.map e (AlgHom.id k H)
  have hPComp : P.comp (productConstantCoaction k B H) = AlgHom.id k S := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change P (productConstantCoaction k B H (a ⊗ₜ[k] b)) = a ⊗ₜ[k] b
    rw [productConstantCoaction_tmul]
    have hCounit (u : H ⊗[k] H) : P ((Algebra.TensorProduct.assoc k B H H).symm
        (a ⊗ₜ[k] u)) =
        a ⊗ₜ[k] TensorProduct.lid k H ((Bialgebra.counitAlgHom k H).toLinearMap.rTensor H u) := by
      induction u using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y =>
        change (e (a ⊗ₜ[k] x) ⊗ₜ[k] y) = a ⊗ₜ[k] ((Bialgebra.counitAlgHom k H x) • y)
        rw [TensorProduct.tmul_smul]
        change (a * algebraMap k B (Bialgebra.counitAlgHom k H x)) ⊗ₜ[k] y =
          (Bialgebra.counitAlgHom k H x) • (a ⊗ₜ[k] y)
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    rw [hCounit]
    change a ⊗ₜ[k] TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H
      (Coalgebra.comul (R := k) b)) = _
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  have hP (z : S) : P (productConstantCoaction k B H z) = z :=
    DFunLike.congr_fun hPComp z
  have hPoint (u : H ⊗[k] H) :
      P (Algebra.TensorProduct.map E.toAlgHom t
        ((Algebra.TensorProduct.assoc k B H H).symm ((1 : B) ⊗ₜ[k] u))) =
        tensorPoint ((l).comp σ) ((r).comp t) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y =>
      change (σ x) ⊗ₜ[k] t y = tensorPoint ((l).comp σ) ((r).comp t) (x ⊗ₜ[k] y)
      rw [tensorPoint_tmul]
      change _ = (σ x ⊗ₜ[k] (1 : H)) * ((1 : B) ⊗ₜ[k] t y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨σ, ?_⟩
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    change E ((l) a) = regularCoverCoordinateStep ρ θ σ ((l) a)
    rw [hBase, regularCoverCoordinateStep_left]
  · apply AlgHom.ext
    intro a
    change E ((r) a) = regularCoverCoordinateStep ρ θ σ ((r) a)
    rw [← hP (E ((r) a)), hEquiv, show regularCoverCoordinateStep ρ θ σ ((r) a) =
      tensorPoint ((l).comp σ) ((r).comp t) (Coalgebra.comul (R := k) a) from
        DFunLike.congr_fun (regularCoverCoordinateStep_right ρ θ σ) a]
    change P (Algebra.TensorProduct.map E.toAlgHom t
      (productConstantCoaction k B H ((1 : B) ⊗ₜ[k] a))) = _
    rw [productConstantCoaction_tmul]
    exact hPoint (Coalgebra.comul (R := k) a)

set_option maxHeartbeats 850000 in
/-- The period of the original deck action implies the exact product identity
for the extracted regular cyclic multiplier. -/
theorem coverRegularMultiplier_eq_one_of_coordinatePeriod
    (E : S ≃ₐ[k] S) (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) (σ : H →ₐ[k] B)
    (hE : E.toAlgHom = regularCoverCoordinateStep ρ θ σ)
    {q : ℕ} (hOrder : E ^ q = 1) :
    coverRegularMultiplier ρ θ σ q = (hopfPointOne : H →ₐ[k] B) := by
  let p : S →ₐ[k] B := productIdentitySection
  let f (n : ℕ) : S →ₐ[k] B := p.comp (E ^ n).toAlgHom
  have hComp (n : ℕ) : f (n + 1) = (f n).comp E.toAlgHom := by
    apply AlgHom.ext
    intro a
    change p ((E ^ (n + 1)) a) = p ((E ^ n) (E a))
    rw [pow_succ, AlgEquiv.mul_apply]
  have hLeft (n : ℕ) : (f n).comp (l) = (ρ ^ n).toAlgHom := by
    induction n with
    | zero =>
      apply AlgHom.ext
      intro a
      change p ((E ^ (0 : ℕ)) ((l) a)) = (ρ ^ (0 : ℕ)) a
      rw [pow_zero, pow_zero, AlgEquiv.one_apply, AlgEquiv.one_apply]
      exact productIdentitySection_left a
    | succ n hn =>
      apply AlgHom.ext
      intro a
      rw [hComp]
      change f n (E.toAlgHom ((l) a)) = (ρ ^ (n + 1)) a
      rw [hE, regularCoverCoordinateStep_left, pow_succ, AlgEquiv.mul_apply]
      exact DFunLike.congr_fun hn (ρ a)
  have hRight (n : ℕ) : (f n).comp (r) = coverRegularMultiplier ρ θ σ n := by
    induction n with
    | zero =>
      change (p.comp (E ^ (0 : ℕ)).toAlgHom).comp (r) = hopfPointOne
      rw [pow_zero]
      exact productIdentitySection_right
    | succ n hn =>
      rw [hComp, hE, AlgHom.comp_assoc, regularCoverCoordinateStep_right, hopfPointMul_postcompose,
        ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hLeft, hn]
      rfl
  rw [← hRight q]
  change (p.comp (E ^ q).toAlgHom).comp (r) = hopfPointOne
  rw [hOrder]
  exact productIdentitySection_right

end

end EValuesFactorization
