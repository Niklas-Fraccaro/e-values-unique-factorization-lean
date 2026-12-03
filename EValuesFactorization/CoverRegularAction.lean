import EValuesFactorization.CoverRegularMultiplier

/-! The corrected cyclic step is a periodic morphism of affine product coordinates. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

universe u

variable {k B H : Type u} [Field k] [CommRing B] [CommRing H]
  [Algebra k B] [HopfAlgebra k H]

local notation "S" => B ⊗[k] H
local notation "l" => (Algebra.TensorProduct.includeLeft : B →ₐ[k] S)
local notation "r" => (Algebra.TensorProduct.includeRight : H →ₐ[k] S)

/-- The coordinate pullback of a cyclic step on the trivialized affine
product, including the regular left multiplier. -/
def regularCoverCoordinateStep (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) (σ : H →ₐ[k] B) : S →ₐ[k] S :=
  Algebra.TensorProduct.lift ((l).comp ρ.toAlgHom)
    (hopfPointMul ((l).comp σ) ((r).comp (θ : H →ₐ[k] H))) (fun _ _ => Commute.all _ _)

theorem regularCoverCoordinateStep_left (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) (σ : H →ₐ[k] B)
    (a : B) : regularCoverCoordinateStep ρ θ σ (l a) = l (ρ a) := by
  change Algebra.TensorProduct.lift ((l).comp ρ.toAlgHom)
    (hopfPointMul ((l).comp σ) ((r).comp (θ : H →ₐ[k] H))) _ (a ⊗ₜ[k] (1 : H)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

theorem regularCoverCoordinateStep_right (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) (σ : H →ₐ[k] B) :
    (regularCoverCoordinateStep ρ θ σ).comp r = hopfPointMul ((l).comp σ) ((r).comp (θ : H →ₐ[k] H)) := by
  apply AlgHom.ext
  intro h
  change Algebra.TensorProduct.lift ((l).comp ρ.toAlgHom)
    (hopfPointMul ((l).comp σ) ((r).comp (θ : H →ₐ[k] H))) (fun _ _ => Commute.all _ _)
      ((1 : B) ⊗ₜ[k] h) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Iteration of a Hopf coordinate endomorphism under composition. -/
def coverGroupActionIterate (θ : H →ₐc[k] H) : ℕ → H →ₐc[k] H
  | 0 => BialgHom.id k H
  | n + 1 => (coverGroupActionIterate θ n).comp θ

private def coverCoordinateIterate (f : S →ₐ[k] S) : ℕ → S →ₐ[k] S
  | 0 => AlgHom.id k S
  | n + 1 => (coverCoordinateIterate f n).comp f

private theorem coverCoordinateIterate_apply (f : S →ₐ[k] S) (n : ℕ) (x : S) :
    coverCoordinateIterate f n x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n hn =>
    change coverCoordinateIterate f n (f x) = _
    rw [hn, Function.iterate_succ_apply]

/-- The period relation holds on the actual affine coordinate algebra when
the base, group action and regular multiplier satisfy their period relations. -/
theorem regularCoverCoordinateStep_period (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H)
    (σ : H →ₐ[k] B) (n : ℕ) (hρ : ρ ^ n = 1)
    (hθ : coverGroupActionIterate θ n = BialgHom.id k H)
    (hσ : coverRegularMultiplier ρ θ σ n = hopfPointOne) :
    (regularCoverCoordinateStep ρ θ σ)^[n] = id := by
  let ψ := regularCoverCoordinateStep ρ θ σ
  let M := coverRegularMultiplier ρ θ σ
  let Θ := coverGroupActionIterate θ
  letI : Group (H →ₐ[k] S) := hopfPointGroup
  have hL (m : ℕ) (a : B) : coverCoordinateIterate ψ m (l a) = l ((ρ ^ m) a) := by
    induction m generalizing a with
    | zero => rfl
    | succ m hm =>
        change coverCoordinateIterate ψ m (ψ (l a)) = _
        rw [regularCoverCoordinateStep_left, hm, pow_succ, AlgEquiv.mul_apply]
  have hR (m : ℕ) : (coverCoordinateIterate ψ m).comp r =
      hopfPointMul ((l).comp (M m)) ((r).comp (Θ m : H →ₐ[k] H)) := by
    induction m with
    | zero =>
        change r = hopfPointMul ((l).comp hopfPointOne) r
        rw [hopfPointOne_postcompose, hopfPointMul_one_left]
    | succ m hm =>
        let ψₘ := coverCoordinateIterate ψ m
        have hFirst : ψₘ.comp ((l).comp σ) = (l).comp ((ρ ^ m).toAlgHom.comp σ) :=
          AlgHom.ext fun a => hL m (σ a)
        have hSecond : ψₘ.comp ((r).comp (θ : H →ₐ[k] H)) =
            hopfPointMul ((l).comp ((M m).comp (θ : H →ₐ[k] H))) ((r).comp (Θ (m + 1) : H →ₐ[k] H)) := by
          rw [← AlgHom.comp_assoc, hm]
          have hh := map_mul (hopfPointPrecompose (A := S) θ) ((l).comp (M m)) ((r).comp (Θ m : H →ₐ[k] H))
          exact hh
        change (ψₘ.comp ψ).comp r = _
        rw [AlgHom.comp_assoc, regularCoverCoordinateStep_right, hopfPointMul_postcompose, hFirst, hSecond]
        change hopfPointMul ((l).comp ((ρ ^ m).toAlgHom.comp σ))
            (hopfPointMul ((l).comp ((M m).comp (θ : H →ₐ[k] H))) ((r).comp (Θ (m + 1) : H →ₐ[k] H))) =
          hopfPointMul ((l).comp (hopfPointMul _ _)) _
        rw [hopfPointMul_postcompose, hopfPointMul_assoc]
  have hIter : coverCoordinateIterate ψ n = AlgHom.id k S := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change coverCoordinateIterate ψ n (l a) = l a
      rw [hL, hρ]
      rfl
    · change (coverCoordinateIterate ψ n).comp r = r
      rw [hR]
      change hopfPointMul ((l).comp (coverRegularMultiplier ρ θ σ n))
        ((r).comp (coverGroupActionIterate θ n : H →ₐ[k] H)) = r
      rw [hσ, hθ, hopfPointOne_postcompose, hopfPointMul_one_left]
      rfl
  funext x
  exact (coverCoordinateIterate_apply ψ n x).symm.trans (DFunLike.congr_fun hIter x)

/-- The positive period relation makes the regular cyclic step an actual
automorphism of the affine product, with the same period. -/
theorem exists_regularCoverCoordinateAut
    (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) (σ : H →ₐ[k] B) {n : ℕ} (hn : 0 < n)
    (hρ : ρ ^ n = 1) (hθ : coverGroupActionIterate θ n = BialgHom.id k H)
    (hσ : coverRegularMultiplier ρ θ σ n = hopfPointOne) :
    ∃ e : S ≃ₐ[k] S, e.toAlgHom = regularCoverCoordinateStep ρ θ σ ∧ e ^ n = 1 := by
  let ψ := regularCoverCoordinateStep ρ θ σ
  have h := regularCoverCoordinateStep_period ρ θ σ n hρ hθ hσ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hLeft : Function.LeftInverse (ψ^[m]) ψ := by
    intro x
    exact (Function.iterate_succ_apply ψ m x).symm.trans (congrFun (hm ▸ h) x)
  have hRight : Function.RightInverse (ψ^[m]) ψ := by
    intro x
    exact (Function.iterate_succ_apply' ψ m x).symm.trans (congrFun (hm ▸ h) x)
  let E := AlgEquiv.ofBijective ψ ⟨hLeft.injective, hRight.surjective⟩
  have hPow (d : ℕ) (x : S) : (E ^ d) x = ψ^[d] x := by
    induction d with
    | zero => rfl
    | succ d hd =>
      rw [pow_succ', AlgEquiv.mul_apply, hd, Function.iterate_succ_apply']
      rfl
  refine ⟨E, rfl, AlgEquiv.ext fun x => ?_⟩
  exact (hPow n x).trans (congrFun h x)

end EValuesFactorization
