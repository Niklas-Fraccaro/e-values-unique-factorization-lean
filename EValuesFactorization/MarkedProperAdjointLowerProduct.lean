import EValuesFactorization.AbsoluteKummerMarkDescent
import EValuesFactorization.AbsoluteFiniteSemidirectRelative
import EValuesFactorization.ActualCyclicProductCore
import EValuesFactorization.ProperQuotientRelativeCoaction
import EValuesFactorization.MarkedCoordinateAlgebra

/-! The proper adjoint quotient has a product trivialization over the
original Kummer coordinates. The relative coaction is the prescribed one. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped TensorProduct Polynomial

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

variable {P H D G C : Type} [IsAlgClosed κ]
  [CommRing P] [Algebra κ P] [Algebra R P] [IsScalarTower κ R P]
  [CommRing H] [HopfAlgebra κ H] [IsDomain H] [Algebra.FiniteType κ H]
  [CommRing D] [HopfAlgebra κ D] [Algebra.Smooth κ D] [ConnectedSpace (PrimeSpectrum D)]
  [CommRing G] [HopfAlgebra κ G] [Group C] [Fintype C] [DecidableEq C]
  [I : HopfAlgebra κ (C → D)] {q : ℕ}

local instance markedLowerAdjointAbsoluteQuotientAlgebra : Algebra κ (C → D) := I.toBialgebra.toAlgebra
attribute [local instance 4000] Algebra.toModule
local instance markedLowerAdjointRelativePoints : Group (H →ₐ[κ] κ) := hopfPointGroup
local instance markedLowerAdjointAbsolutePoints : Group (G →ₐ[κ] κ) := hopfPointGroup
local instance markedLowerAdjointPointGroup : Group (D →ₐ[κ] κ) := hopfPointGroup

local notation "B" => KummerExtension κ q
local notation "β" => KummerExtension.power κ q 1

omit [IsAlgClosed κ] [IsDomain H] [Algebra.FiniteType κ H]
  [Algebra.Smooth κ D] [ConnectedSpace (PrimeSpectrum D)] [Fintype C] [DecidableEq C] in
set_option maxHeartbeats 850000 in
private theorem markedFiniteSemidirect_identityEval
    (f : (C → D) →ₐc[κ] G) (j : D →ₐc[κ] H) (d : D →ₐ[κ] κ[X])
    (φ : C × Multiplicative κ →* MulAut (H →ₐ[κ] κ))
    (F : ((H →ₐ[κ] κ) ⋊[φ] (C × Multiplicative κ)) ≃* (G →ₐ[κ] κ))
    (l : (D →ₐ[κ] κ) → C → ((C → D) →ₐ[κ] κ))
    (hl : ∀ p c x, l p c x = p (x c))
    (hlOne : l (Bialgebra.counitAlgHom κ D) 1 = Bialgebra.counitAlgHom κ (C → D))
    (hlComp : ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[κ] G) =
      l ((p.comp (j : D →ₐ[κ] H)) * ((Polynomial.aeval a.toAdd).comp d)) c) :
    ∀ (p : H →ₐ[κ] κ) x, (F ⟨p, (1, 1)⟩).comp (f : (C → D) →ₐ[κ] G) x = p (j (x 1)) := by
  let d₀ := (Polynomial.aeval (0 : κ)).comp d
  have h₀ : (F 1).comp (f : (C → D) →ₐ[κ] G) = l (1 * d₀) 1 := by
    have h := hlComp (Bialgebra.counitAlgHom κ H) 1 1
    rw [BialgHomClass.counitAlgHom_comp] at h
    exact h
  rw [map_one, one_mul] at h₀
  change (Bialgebra.counitAlgHom κ G).comp (f : (C → D) →ₐ[κ] G) = l d₀ 1 at h₀
  rw [BialgHomClass.counitAlgHom_comp, ← hlOne] at h₀
  have hd : d₀ = 1 := by
    apply AlgHom.ext
    intro x
    have h := (AlgHom.congr_fun h₀ (fun _ => x)).symm
    simpa only [hl] using h
  intro p x
  have h := AlgHom.congr_fun (hlComp p 1 1) x
  change _ = l ((p.comp (j : D →ₐ[κ] H)) * d₀) 1 x at h
  simpa only [hd, mul_one, hl, AlgHom.comp_apply] using h

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The marked finite adjoint quotient descends the literal Kummer coordinate,
and the product trivialization preserves the corresponding relative coaction. -/
theorem exists_markedProperAdjointLowerProduct
    (hPianzola : PianzolaForKummerAlgebras κ)
    (X : AffineHopfTorsor κ R P G) (A : Subalgebra R P) (T : AffineHopfTorsor κ R A (C → D))
    (f : (C → D) →ₐc[κ] G) (hf : Injective f)
    (hCoaction : ∀ a, Algebra.TensorProduct.map A.val (f : (C → D) →ₐ[κ] G) (T.coaction a) =
      X.coaction (A.val a))
    (e : Fin q ≃ C) (chart : G ≃ₐ[κ] (Fin q → H[X]))
    (j : D →ₐc[κ] H) (hj : Injective j) (d : D →ₐ[κ] κ[X])
    (hF : (f : (C → D) →ₐ[κ] G).toRingHom =
      (letI : Algebra κ (C → D) := Pi.algebra C (fun _ => D)
       (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[κ] H) d)).toRingHom))
    (r : G →ₐc[κ] H) (φ : C × Multiplicative κ →* MulAut (H →ₐ[κ] κ))
    (F : ((H →ₐ[κ] κ) ⋊[φ] (C × Multiplicative κ)) ≃* (G →ₐ[κ] κ))
    (hRel : ∀ p : H →ₐ[κ] κ, p.comp (r : G →ₐ[κ] H) = F (SemidirectProduct.inl (φ := φ) p))
    (l : (D →ₐ[κ] κ) → C → ((C → D) →ₐ[κ] κ))
    (hl : ∀ p c x, l p c x = p (x c))
    (hlOne : l (Bialgebra.counitAlgHom κ D) 1 = Bialgebra.counitAlgHom κ (C → D))
    (hlComp : ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[κ] G) =
      l ((p.comp (j : D →ₐ[κ] H)) * ((Polynomial.aeval a.toAdd).comp d)) c)
    (fKummer : B →ₐ[R] P) (hfKummer : Injective fKummer)
    (hq : 0 < q) (ζ : κ) (hζ : IsPrimitiveRoot ζ q)
    (hMark : X.coaction (fKummer β) =
      fKummer β ⊗ₜ[κ] chart.symm (fun i => algebraMap κ H[X] (ζ ^ i.val)))
    (σ : P →ₐ[κ] P ⊗[κ] H)
    (hσ : ∀ a, σ a = Algebra.TensorProduct.map (AlgHom.id κ P) (r : G →ₐ[κ] H) (X.coaction a)) :
    I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) ∧
    ∃ (g : B →ₐ[R] A) (π : (C → D) →ₐc[κ] D) (v : A ≃ₐ[κ] B ⊗[κ] D),
      A.val.comp g = fKummer ∧ Injective g ∧
      (T.coaction (g β) = g β ⊗ₜ[κ] (fun c => algebraMap κ D (ζ ^ (e.symm c).val))) ∧
      (∀ a, π a = a 1) ∧ Surjective π ∧ r.comp f = j.comp π ∧
      (∀ a, v (g a) = a ⊗ₜ[κ] (1 : D)) ∧
      (∀ a, productConstantCoaction κ B D (v a) =
        Algebra.TensorProduct.map v.toAlgHom (π : (C → D) →ₐ[κ] D) (T.coaction a)) ∧
      ∀ a, σ (A.val a) =
        Algebra.TensorProduct.map A.val (j : D →ₐ[κ] H)
          (Algebra.TensorProduct.map (AlgHom.id κ A) (π : (C → D) →ₐ[κ] D) (T.coaction a)) := by
  obtain ⟨π, hπ, hπSurj, hSquare⟩ :=
    exists_absoluteFiniteSemidirectRelativeRestriction I f r j hj φ F hRel
      (markedFiniteSemidirect_identityEval f j d φ F l hl hlOne hlComp)
  let a (c : C) := ζ ^ (e.symm c).val
  have hMark' : X.coaction (fKummer β) =
      fKummer β ⊗ₜ[κ] chart.symm (fun i => algebraMap κ H[X] (a (e i))) := by
    simpa only [a, Equiv.symm_apply_apply] using hMark
  obtain ⟨g, hg, hβ⟩ := exists_absoluteKummerMark_of_properQuotient X A T f hf hCoaction
    e chart.symm (j : D →ₐ[κ] H) d hF fKummer hq a hMark'
  have hgInj : Injective g := fun x y h => hfKummer <|
    (AlgHom.congr_fun hg x).symm.trans ((congrArg A.val h).trans (AlgHom.congr_fun hg y))
  let fStd :=
    letI : Algebra κ (C → D) := Pi.algebra C (fun _ => D)
    chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[κ] H) d)
  have hAlg : I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) :=
    algebra_eq_of_injective_algHom_ringHom_eq _ _ (f : (C → D) →ₐ[κ] G) fStd hf hF
  let u := @AlgEquiv.ofRingEquiv κ (C → D) (C → D) _ _ _
    I.toBialgebra.toAlgebra (Pi.algebra C (fun _ => D)) (RingEquiv.refl _) (fun b =>
      RingHom.congr_fun (congrArg (fun A : Algebra κ (C → D) => A.algebraMap) hAlg) b)
  letI : Algebra.FiniteType κ (C → D) := T.group_finiteType
  have hComponent : (productComponentHopfPresentation u).inclusion a = fun c => algebraMap κ D (a c) := by
    funext c
    exact productComponentHopfPresentation_inclusion u a c
  have hβ' : T.coaction (g β) = g β ⊗ₜ[κ] (productComponentHopfPresentation u).inclusion a := by
    rw [hComponent]
    exact hβ
  obtain ⟨v, hv, hVcoaction⟩ := exists_actualCyclicResidualProduct_of_pianzola hPianzola T u e.symm 1 π hπ
    g hgInj hq ζ hζ hβ'
  refine ⟨hAlg, g, π, v, hg, hgInj, hβ, hπ, hπSurj, hSquare, hv, hVcoaction, ?_⟩
  intro x
  let ρ := T.coaction.restrictScalars κ
  let ξ := X.coaction.restrictScalars κ
  exact relativeCoaction_of_absoluteQuotientSquare (A.val.restrictScalars κ) (f : (C → D) →ₐ[κ] G)
    (r : G →ₐ[κ] H) (π : (C → D) →ₐ[κ] D) (j : D →ₐ[κ] H)
    (congrArg (fun w : (C → D) →ₐc[κ] H => (w : (C → D) →ₐ[κ] H)) hSquare)
    ρ ξ ((Algebra.TensorProduct.map (AlgHom.id κ A) (π : (C → D) →ₐ[κ] D)).comp ρ) σ
    (fun a => (hCoaction a).symm) (fun _ => rfl) hσ x

end

end EValuesFactorization
