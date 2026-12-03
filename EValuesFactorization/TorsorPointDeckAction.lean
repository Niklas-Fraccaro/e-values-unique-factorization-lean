import EValuesFactorization.CoverRealization
import EValuesFactorization.AbsoluteDeckPointAction
import WideE.HopfPointGroup

/-! A constant group point acts by a differential automorphism of the
original affine torsor, with its finite order preserved. -/

open scoped TensorProduct

namespace EValuesFactorization

open StrictEUnit WideE

noncomputable section

variable {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]

local instance torsorPointDeckGroup : Group (H →ₐ[k] k) := hopfPointGroup

/-- Evaluating the coaction at a constant point acts on the torsor algebra. -/
abbrev torsorPointDeckMap (T : AffineHopfTorsor k B S H) (p : H →ₐ[k] k) : S →ₐ[B] S :=
  affineTorsorPointEndomorphism T p

theorem torsorPointDeckMap_one (T : AffineHopfTorsor k B S H) :
    torsorPointDeckMap T (1 : H →ₐ[k] k) = AlgHom.id B S :=
  map_one (affineTorsorPointEndomorphism T)

theorem torsorPointDeckMap_mul (T : AffineHopfTorsor k B S H) (p q : H →ₐ[k] k) :
    torsorPointDeckMap T (p * q) = (torsorPointDeckMap T p).comp (torsorPointDeckMap T q) :=
  map_mul (affineTorsorPointEndomorphism T) p q

/-- The point action packages as an automorphism and preserves the prescribed
period of a finite cyclic point. -/
def torsorPointDeckAction (T : AffineHopfTorsor k B S H) :
    (H →ₐ[k] k) →* (S ≃ₐ[B] S) where
  toFun p := AlgEquiv.ofAlgHom (torsorPointDeckMap T p) (torsorPointDeckMap T p⁻¹)
    (by rw [← torsorPointDeckMap_mul, mul_inv_cancel, torsorPointDeckMap_one])
    (by rw [← torsorPointDeckMap_mul, inv_mul_cancel, torsorPointDeckMap_one])
  map_one' := by
    apply AlgEquiv.ext
    intro a
    exact DFunLike.congr_fun (torsorPointDeckMap_one T) a
  map_mul' p q := by
    apply AlgEquiv.ext
    intro a
    exact DFunLike.congr_fun (torsorPointDeckMap_mul T p q) a

@[simp] theorem torsorPointDeckAction_toAlgHom (T : AffineHopfTorsor k B S H) (p : H →ₐ[k] k) :
    (torsorPointDeckAction T p).toAlgHom = torsorPointDeckMap T p := rfl

theorem torsorPointDeckAction_pow (T : AffineHopfTorsor k B S H)
    (p : H →ₐ[k] k) {q : ℕ} (h : p ^ q = 1) :
    (torsorPointDeckAction T p) ^ q = 1 := by
  rw [← map_pow, h, map_one]

/-- On a marked eigenfunction, the deck step scales by the value of its
character at the prescribed point. -/
theorem torsorPointDeckAction_on_eigenfunction (T : AffineHopfTorsor k B S H)
    (p : H →ₐ[k] k) (a : S) (χ : H) (h : T.coaction a = a ⊗ₜ[k] χ) :
    torsorPointDeckAction T p a = a * algebraMap k S (p χ) := by
  change tensorPoint (AlgHom.id B S) ((Algebra.ofId k S).comp p) (T.coaction a) = _
  rw [h, tensorPoint_tmul, AlgHom.id_apply] <;> rfl

/-- The torsor automorphism remains differential for the same derivation. -/
theorem torsorPointDeckAction_differential (T : AffineHopfTorsor k B S H)
    (D : Derivation k S S)
    (hD : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (p : H →ₐ[k] k) (s : S) :
    D (torsorPointDeckAction T p s) = torsorPointDeckAction T p (D s) := by
  let f := tensorPoint (AlgHom.id B S) ((Algebra.ofId k S).comp p)
  have h (z : S ⊗[k] H) : D (f z) = f (tensorDerivation D z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a b =>
      change D (tensorPoint (AlgHom.id B S) ((Algebra.ofId k S).comp p) (a ⊗ₜ[k] b)) =
        f (tensorDerivation D (a ⊗ₜ[k] b))
      rw [tensorPoint_tmul, tensorDerivation_tmul]
      change D (a * algebraMap k S (p b)) = D a * algebraMap k S (p b)
      rw [Derivation.leibniz, D.map_algebraMap, smul_zero, zero_add, smul_eq_mul, mul_comm]
  change D (f (T.coaction s)) = f (T.coaction (D s))
  rw [h, hD]

section Conjugation

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra B A] [Algebra B C]
  [Algebra k A] [Algebra k C] [IsScalarTower k B A] [IsScalarTower k B C]

private theorem actPoint_postcompose_algebra (T : AffineHopfTorsor k B S H)
    (f : A →ₐ[B] C) (a : S →ₐ[B] A) (g : H →ₐ[k] A) :
    f.comp (T.actPoint a g) = T.actPoint (f.comp a) ((f.restrictScalars k).comp g) := by
  apply AlgHom.ext
  intro s
  change f (tensorPoint a g (T.coaction s)) =
    tensorPoint (f.comp a) ((f.restrictScalars k).comp g) (T.coaction s)
  generalize T.coaction s = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [tensorPoint_tmul, map_mul, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

end Conjugation

section RestrictedCoaction

variable {J : Type*} [CommRing J] [Algebra k J]

/-- The pointwise conjugation law in the connected group determines its
regular universal-point identity. -/
theorem torsorDeck_conjugation_of_points
    (π : H →ₐ[k] J) (θ : J →ₐ[k] J) (p : H →ₐ[k] k)
    (hSep : ∀ a : J, a ≠ 0 → ∃ z : J →ₐ[k] k, z a ≠ 0)
    (hConj : ∀ z : J →ₐ[k] k, hopfPointMul (z.comp π) p =
      hopfPointMul p ((z.comp θ).comp π)) :
    hopfPointMul π ((Algebra.ofId k J).comp p) =
      hopfPointMul ((Algebra.ofId k J).comp p) (θ.comp π) := by
  let g := (Algebra.ofId k J).comp p
  let f₀ := hopfPointMul π g
  let f₁ := hopfPointMul g (θ.comp π)
  have hPt (z : J →ₐ[k] k) : z.comp f₀ = z.comp f₁ := by
    have hg : z.comp g = p := by
      apply AlgHom.ext
      intro a
      exact z.commutes (p a)
    change z.comp (hopfPointMul π g) = z.comp (hopfPointMul g (θ.comp π))
    simp only [hopfPointMul_postcompose, hg, ← AlgHom.comp_assoc]
    exact hConj z
  apply AlgHom.ext
  intro a
  change f₀ a = f₁ a
  by_contra ha
  obtain ⟨z, hz⟩ := hSep _ (sub_ne_zero.mpr ha)
  apply hz
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (hPt z) a)

set_option maxHeartbeats 850000 in
/-- The point action on the original torsor twists the connected coaction
by the given conjugation. The hypothesis is tested at the universal point
of the same connected subgroup. -/
theorem torsorPointDeckAction_twists_coaction (T : AffineHopfTorsor k B S H)
    (π : H →ₐ[k] J) (θ : J →ₐ[k] J) (p : H →ₐ[k] k)
    (hConj : hopfPointMul π ((Algebra.ofId k J).comp p) =
      hopfPointMul ((Algebra.ofId k J).comp p) (θ.comp π)) :
    let σ := (Algebra.TensorProduct.map (AlgHom.id B S) π).comp T.coaction
    ∀ a, σ (torsorPointDeckAction T p a) =
      Algebra.TensorProduct.map (torsorPointDeckMap T p) θ (σ a) := by
  intro σ
  let e := torsorPointDeckMap T p
  let l : S →ₐ[B] S ⊗[k] J := IsScalarTower.toAlgHom B S (S ⊗[k] J)
  let r : J →ₐ[k] S ⊗[k] J := Algebra.TensorProduct.includeRight
  let P := (Algebra.ofId k (S ⊗[k] J)).comp p
  let K := r.comp π
  let F : S ⊗[k] J →ₐ[B] S ⊗[k] J := Algebra.TensorProduct.map e θ
  have hσ : σ = T.actPoint l K := by
    have hT : (Algebra.TensorProduct.map (AlgHom.id B S) π) = tensorPoint l K := by
      apply Algebra.TensorProduct.ext'
      intro a b
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorPoint_tmul]
      change (a ⊗ₜ[k] π b) = (a ⊗ₜ[k] (1 : J)) * ((1 : S) ⊗ₜ[k] π b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact congrArg (fun f => f.comp T.coaction) hT
  have hσE : σ.comp e = T.actPoint σ P := by
    have h := actPoint_postcompose_algebra T σ (AlgHom.id B S) ((Algebra.ofId k S).comp p)
    have hConst : (σ.restrictScalars k).comp ((Algebra.ofId k S).comp p) = P :=
      AlgHom.ext fun a => (σ.restrictScalars k).commutes (p a)
    rw [AlgHom.comp_id, hConst] at h
    exact h
  have hL : F.comp l = T.actPoint l P := by
    have hl : F.comp l = l.comp e := by
      apply AlgHom.ext
      intro a
      change F (a ⊗ₜ[k] (1 : J)) = e a ⊗ₜ[k] (1 : J)
      rw [Algebra.TensorProduct.map_tmul, map_one]
    have h := actPoint_postcompose_algebra T l (AlgHom.id B S) ((Algebra.ofId k S).comp p)
    have hConst : (l.restrictScalars k).comp ((Algebra.ofId k S).comp p) = P :=
      AlgHom.ext fun a => (l.restrictScalars k).commutes (p a)
    rw [AlgHom.comp_id, hConst] at h
    exact hl.trans h
  have hR : (F.restrictScalars k).comp K = r.comp (θ.comp π) := by
    apply AlgHom.ext
    intro a
    change F ((1 : S) ⊗ₜ[k] π a) = (1 : S) ⊗ₜ[k] θ (π a)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hMul : hopfPointMul K P = hopfPointMul P (r.comp (θ.comp π)) := by
    have h := congrArg (fun f : H →ₐ[k] J => r.comp f) hConj
    simp only [hopfPointMul_postcompose] at h
    have hConst : r.comp ((Algebra.ofId k J).comp p) = P :=
      AlgHom.ext fun a => r.commutes (p a)
    rw [hConst] at h
    exact h
  have hSq : σ.comp e = F.comp σ := by
    calc
      _ = T.actPoint σ P := hσE
      _ = T.actPoint l (hopfPointMul K P) := by rw [hσ, T.actPoint_mul]
      _ = T.actPoint l (hopfPointMul P (r.comp (θ.comp π))) := congrArg (T.actPoint l) hMul
      _ = T.actPoint (T.actPoint l P) (r.comp (θ.comp π)) := (T.actPoint_mul _ _ _).symm
      _ = F.comp σ := by rw [hσ, actPoint_postcompose_algebra, hL, hR]
  exact DFunLike.congr_fun hSq

end RestrictedCoaction

end

end EValuesFactorization
