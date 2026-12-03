import EValuesFactorization.AbsoluteDeckPointAction
import EValuesFactorization.AbsoluteKummerDeckPoints
import EValuesFactorization.SplitDeckPointGroup

/-! The group law on the actual absolute ramified chart. -/

noncomputable section

open WideE
open scoped TensorProduct Polynomial

namespace EValuesFactorization

private def algEndomorphismFunctions (B P : Type*) [CommRing B] [CommRing P] [Algebra B P] :
    (P →ₐ[B] P) →* Function.End P where
  toFun := fun f x => f x
  map_one' := rfl
  map_mul' _ _ := rfl

private def restrictEndomorphismScalars (k B P : Type*) [CommRing k] [CommRing B] [CommRing P]
    [Algebra k B] [Algebra k P] [Algebra B P] [IsScalarTower k B P] :
    (P →ₐ[B] P) →* (P →ₐ[k] P) where
  toFun := fun f => f.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl

variable {k S H G : Type*} [Field k]
  [CommRing S] [Algebra k S] [Algebra (LaurentPolynomial k) S]
  [IsScalarTower k (LaurentPolynomial k) S]
  [CommRing H] [HopfAlgebra k H] [CommRing G] [HopfAlgebra k G] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k q
local notation "P" => RamifiedRelativeStage k q S
local notation "J" => P ⊗[k] H
local notation "Γ" => (rootsOfUnity q k × Multiplicative k)
local notation "M" => Fin q → H[X]

local instance absolutePointGroupRelative : Group (H →ₐ[k] k) := hopfPointGroup
local instance absolutePointGroupAbsolute : Group (G →ₐ[k] k) := hopfPointGroup
local instance absolutePointGroupStageRing : CommRing P := Algebra.TensorProduct.instCommRing
local instance absolutePointGroupScalarAlgebra : Algebra k P := Algebra.TensorProduct.leftAlgebra
local instance absolutePointGroupTensorRing : CommRing J := Algebra.TensorProduct.instCommRing
local instance absolutePointGroupRightAlgebra : Algebra Q P := Algebra.TensorProduct.rightAlgebra

private def absolutePointGroupBaseDeckEquiv : Γ →* (Q ≃ₐ[R] Q) :=
  MonoidHom.mk'
    (fun c : Γ => ramifiedLogDeck k (c.1 : kˣ) ((mem_rootsOfUnity q _).mp c.1.property) c.2.toAdd)
    (fun c d => AlgEquiv.ext fun a =>
      (laurentLogDeck_comp k (c.1 : kˣ) (d.1 : kˣ) c.2.toAdd d.2.toAdd a).symm)

private def absolutePointGroupBaseDeck : Γ →* (Q →ₐ[R] Q) where
  toFun := fun c => (absolutePointGroupBaseDeckEquiv c).toAlgHom
  map_one' := by rw [map_one]; rfl
  map_mul' c d := by rw [map_mul]; rfl

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- For the absolute torsor with its literal polynomial chart, multiplication
of points is the semidirect product of the connected relative points and the
original Kummer and logarithmic deck group. -/
theorem exists_absoluteRamifiedPointGroup [Nontrivial P] [IsScalarTower k Q P]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (T : AffineHopfTorsor k R P G) (X : AffineHopfTorsor k Q P H)
    (j : M ≃ₐ[k] G) (E : (P ⊗[R] P) ≃ₐ[P] (Fin q → J[X]))
    (hj : Function.Injective (Algebra.TensorProduct.includeRight : Q →ₐ[R] P))
    (hMark : ∀ h : M, E (T.chart ((1 : P) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : P) ⊗ₜ[k] h))
    (hE : ∀ (a b : P) (i : Fin q) (x : k),
      (E (a ⊗ₜ[R] b) i).eval (algebraMap k J x) =
        (a ⊗ₜ[k] (1 : H)) * X.coaction (ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
          (kummerLogDeckUnit_pow hq ζ hζ i) x b)) :
    ∃ (φ : Γ →* MulAut (H →ₐ[k] k)) (F : ((H →ₐ[k] k) ⋊[φ] Γ) ≃* (G →ₐ[k] k)),
      ∀ p (c : Γ), F ⟨p, c⟩ = (polynomialDeckPoint
        ((kummerLogDeckBranches hq ζ hζ).symm c.1) c.2.toAdd p).comp j.symm.toAlgHom := by
  let dP : Γ →* (P →ₐ[R] P) :=
    { toFun := fun c => (ramifiedRelativeDeckAction k q c).toAlgHom
      map_one' := by change (ramifiedRelativeDeckAction k q 1).toAlgHom = _; rw [map_one]; rfl
      map_mul' := fun c d => by
        change (ramifiedRelativeDeckAction k q (c * d)).toAlgHom = _
        rw [map_mul]
        rfl }
  let dQ : Γ →* (Q →ₐ[R] Q) := absolutePointGroupBaseDeck
  let br := kummerLogDeckBranches hq ζ hζ
  let e₀ : (H →ₐ[k] k) × Γ ≃ (H →ₐ[k] k) × (Fin q × k) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr br.symm (Equiv.refl k))
  let e₁ : (M →ₐ[k] k) ≃ (G →ₐ[k] k) :=
    { toFun := fun p => p.comp j.symm.toAlgHom
      invFun := fun p => p.comp j.toAlgHom
      left_inv := fun p => AlgHom.ext fun a => congrArg p (j.symm_apply_apply a)
      right_inv := fun p => AlgHom.ext fun a => congrArg p (j.apply_symm_apply a) }
  let e := e₀.trans (polynomialDeckPointEquiv.trans e₁)
  let act := (restrictEndomorphismScalars k R P).comp (affineTorsorPointEndomorphism T)
  let rel := (restrictEndomorphismScalars k Q P).comp (affineTorsorPointEndomorphism X)
  let deck := (restrictEndomorphismScalars k R P).comp dP
  let g (i : Fin q) (x : k) : P →ₐ[k] P :=
    ((ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
      (kummerLogDeckUnit_pow hq ζ hζ i) x).restrictScalars k).toAlgHom
  have hEval (p : H →ₐ[k] k) (c : Γ) : act (e (p, c)) = rel p * deck c := by
    have hStep : ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ (br.symm c.1))
        (kummerLogDeckUnit_pow hq ζ hζ (br.symm c.1)) c.2.toAdd = ramifiedRelativeDeckAction (S := S) k q c := by
      rw [← ramifiedRelativeDeckAction_branch_eq hq ζ hζ (br.symm c.1) c.2]
      change ramifiedRelativeDeckAction k q (br (br.symm c.1), c.2) = _
      rw [br.apply_symm_apply]
    apply AlgHom.ext
    intro a
    change (T.actPoint (AlgHom.id R P)
      ((Algebra.ofId k P).comp ((polynomialDeckPoint (br.symm c.1) c.2.toAdd p).comp j.symm.toAlgHom))) a =
      tensorPoint (AlgHom.id k P) ((Algebra.ofId k P).comp p) (X.coaction (ramifiedRelativeDeckAction k q c a))
    exact (polynomialDeckPoint_action T j E hMark g (X.coaction.restrictScalars k) hE (br.symm c.1) c.2.toAdd p a).trans
      (congrArg (fun b => tensorPoint (AlgHom.id k P) ((Algebra.ofId k P).comp p) (X.coaction b))
        (AlgEquiv.congr_fun hStep a))
  have hdQ : Function.Injective dQ := by
    intro c d h
    have h₁ : dQ (d⁻¹ * c) = 1 := by rw [map_mul, h, ← map_mul, inv_mul_cancel, map_one]
    have h₂ : d⁻¹ * c = 1 := ramifiedRelativeDeckAction_eq_one_of_fixes_base _ hj (fun a => by
      change (1 : S) ⊗ₜ[R] dQ (d⁻¹ * c) a = (1 : S) ⊗ₜ[R] a
      rw [h₁]
      rfl)
    exact (eq_of_inv_mul_eq_one h₂).symm
  let i : Q →ₐ[R] P := Algebra.TensorProduct.includeRight
  let actF : (G →ₐ[k] k) →* Function.End P := (algEndomorphismFunctions k P).comp act
  let deckF : Γ →* Function.End Q := (algEndomorphismFunctions R Q).comp dQ
  have hdF : Function.Injective deckF := by
    intro a b h
    apply hdQ
    apply AlgHom.ext
    exact congrFun h
  have hEvalF (p : H →ₐ[k] k) (c : Γ) (b : Q) : actF (e (p, c)) (i b) = i (deckF c b) := by
    change act (e (p, c)) (i b) = i (dQ c b)
    rw [hEval]
    change rel p (i (dQ c b)) = i (dQ c b)
    exact (affineTorsorPointEndomorphism X p).commutes (dQ c b)
  let r : (G →ₐ[k] k) →* Γ := splitDeckProjection e actF deckF i hj hdF hEvalF
  exact exists_semidirectEquiv_of_splitDeckPoints e act rel deck
    (fun p p' h => affineTorsorPointEndomorphism_injective T (AlgHom.ext fun a => by
      change act p a = act p' a
      exact AlgHom.congr_fun h a)) hEval r
    (fun p c => congrArg Prod.snd (e.symm_apply_apply (p, c)))

end EValuesFactorization
