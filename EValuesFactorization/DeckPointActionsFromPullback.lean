import WideE.GaloisKernelReduction

/-! Coordinate pullbacks act covariantly on scalar group points. -/

noncomputable section

open Function WideE

namespace EValuesFactorization

variable {k H C : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Group C]

/-- Inverse deck coordinate pullbacks give the literal group action on
points. -/
theorem exists_hopfDeckPointAction
    (B : C → H →ₐc[k] H) (hOne : B 1 = BialgHom.id k H)
    (hMul : ∀ a b, B (a * b) = (B b).comp (B a)) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    ∃ θ : C →* MulAut (H →ₐ[k] k), ∀ c p, θ c p = p.comp (B c : H →ₐ[k] H) := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let f (c : C) := hopfPointPrecompose (A := k) (B c)
  have h₀ (p : H →ₐ[k] k) : f 1 p = p := by
    change p.comp (B 1 : H →ₐ[k] H) = p
    rw [hOne]
    exact AlgHom.comp_id p
  have h₁ (c d : C) (p : H →ₐ[k] k) : f (c * d) p = f c (f d p) := by
    change p.comp (B (c * d) : H →ₐ[k] H) =
      (p.comp (B d : H →ₐ[k] H)).comp (B c : H →ₐ[k] H)
    rw [hMul]
    rfl
  have hf (c : C) : Bijective (f c) := by
    have hL : LeftInverse (f c⁻¹) (f c) := fun p => (h₁ c⁻¹ c p).symm.trans (by rw [inv_mul_cancel, h₀])
    have hR : RightInverse (f c⁻¹) (f c) := fun p => (h₁ c c⁻¹ p).symm.trans (by rw [mul_inv_cancel, h₀])
    exact ⟨hL.injective, hR.surjective⟩
  let θ (c : C) := MulEquiv.ofBijective (f c) (hf c)
  let Θ : C →* MulAut (H →ₐ[k] k) :=
    { toFun := θ
      map_one' := MulEquiv.ext h₀
      map_mul' := fun c d => MulEquiv.ext (h₁ c d) }
  exact ⟨Θ, fun _ _ => rfl⟩

/-- An injective coordinate inclusion makes regular factorization of deck
pullbacks preserve their identity and composition laws. -/
theorem exists_deckPullbackFactor {Q : Type*} [CommRing Q] [HopfAlgebra k Q]
    (q : Q →ₐc[k] H) (hq : Injective q)
    (B : C → H →ₐc[k] H) (hOne : B 1 = BialgHom.id k H)
    (hMul : ∀ a b, B (a * b) = (B b).comp (B a))
    (hFactor : ∀ a, ∃ M : Q →ₐc[k] Q, q.comp M = (B a).comp q) :
    ∃ B' : C → Q →ₐc[k] Q,
      (∀ a, q.comp (B' a) = (B a).comp q) ∧
      B' 1 = BialgHom.id k Q ∧ ∀ a b, B' (a * b) = (B' b).comp (B' a) := by
  choose B' hB using hFactor
  have hCancel {f g : Q →ₐc[k] Q} (h : q.comp f = q.comp g) : f = g :=
    BialgHom.ext fun x => hq (DFunLike.congr_fun h x)
  refine ⟨B', hB, ?_, ?_⟩
  · apply hCancel
    rw [hB, hOne, BialgHom.id_comp, BialgHom.comp_id]
  · intro a b
    apply hCancel
    calc
      q.comp (B' (a * b)) = (B (a * b)).comp q := hB _
      _ = ((B b).comp (B a)).comp q := congrArg (·.comp q) (hMul a b)
      _ = (B b).comp ((B a).comp q) := BialgHom.comp_assoc _ _ _
      _ = (B b).comp (q.comp (B' a)) := congrArg ((B b).comp ·) (hB a).symm
      _ = ((B b).comp q).comp (B' a) := (BialgHom.comp_assoc _ _ _).symm
      _ = (q.comp (B' b)).comp (B' a) := congrArg (·.comp (B' a)) (hB b).symm
      _ = _ := BialgHom.comp_assoc _ _ _

/-- The regular pullbacks of the steps of a group action on an affine group. -/
structure DeckBialgPullback (k H C : Type*) [Field k] [CommRing H]
    [HopfAlgebra k H] [Group C] where
  map : C → H →ₐc[k] H
  map_one : map 1 = BialgHom.id k H
  map_mul : ∀ a b, map (a * b) = (map b).comp (map a)

/-- Regular factorizations of deck steps give a single pullback action downstairs. -/
theorem exists_deckBialgPullbackFactor {Q : Type*} [CommRing Q] [HopfAlgebra k Q]
    (q : Q →ₐc[k] H) (hq : Injective q) (B : DeckBialgPullback k H C)
    (hFactor : ∀ a, ∃ M : Q →ₐc[k] Q, q.comp M = (B.map a).comp q) :
    ∃ B' : DeckBialgPullback k Q C, ∀ a, q.comp (B'.map a) = (B.map a).comp q := by
  obtain ⟨B', hB, hOne, hMul⟩ := exists_deckPullbackFactor q hq B.map B.map_one B.map_mul hFactor
  exact ⟨⟨B', hOne, hMul⟩, hB⟩

end EValuesFactorization
