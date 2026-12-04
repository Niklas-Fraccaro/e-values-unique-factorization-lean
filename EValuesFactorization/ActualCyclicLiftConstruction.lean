import EValuesFactorization.ActualCyclicProductCore
import EValuesFactorization.CyclicSemidirectDeckAction
import EValuesFactorization.ActualCyclicCentralDifferential
import EValuesFactorization.FiniteCoverKernelCentral
import EValuesFactorization.AbsoluteCoverKernelFrame

/-! The marked proper quotient produces its differential central cyclic lift. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial
open scoped TensorProduct WideE

set_option synthInstance.maxHeartbeats 110000

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

private def actualCyclicLiftLaurentAlgebra : Algebra κ R := inferInstance
local instance (priority := 4500) actualCyclicLiftLaurentGroundAlgebra : Algebra κ R :=
  actualCyclicLiftLaurentAlgebra
local instance (priority := 4500) actualCyclicLiftLaurentGroundSMul : SMul κ R :=
  actualCyclicLiftLaurentAlgebra.toSMul

variable {A J H C G : Type} [CommRing A] [CommRing J] [CommRing H] [CommRing G]
  [Algebra κ A] [Algebra R A] [IsScalarTower κ R A]
  [HopfAlgebra κ J] [HopfAlgebra κ H] [HopfAlgebra κ G]
  [Group C] [Fintype C] [DecidableEq C] [IsAlgClosed κ]
  [Algebra.Smooth κ J] [ConnectedSpace (PrimeSpectrum J)] [IsDomain H]

local notation "M" => Algebra.TensorProduct.map
local instance actualCyclicLiftLowerPointGroup : Group (J →ₐ[κ] κ) := hopfPointGroup
local instance (priority := 4500) actualCyclicLiftTensorSelfModule :
    Module (R ⊗[κ] H) (R ⊗[κ] H) := Semiring.toModule

omit [Fintype C] [DecidableEq C] [IsAlgClosed κ] [Algebra.Smooth κ J] [ConnectedSpace (PrimeSpectrum J)] in
private theorem coverCyclicActionIterate_eq_one (θ : C → J →ₐc[κ] J)
    (hOne : θ 1 = BialgHom.id κ J) (hMul : ∀ a b, θ (a * b) = (θ b).comp (θ a))
    (c : C) {q : ℕ} (hOrder : c ^ q = 1) :
    coverGroupActionIterate (θ c⁻¹) q = BialgHom.id κ J := by
  have hIter (n : ℕ) : coverGroupActionIterate (θ c⁻¹) n = θ (c⁻¹ ^ n) := by
    induction n with
    | zero => rw [pow_zero, hOne]; rfl
    | succ n hn => rw [coverGroupActionIterate, hn, pow_succ', hMul]
  rw [hIter, inv_pow, hOrder, inv_one, hOne]

set_option maxHeartbeats 1900000 in
/-- The marked semidirect quotient gives the original Kummer product,
the exact corrected cyclic action of its lifted group and a compatible
derivation on the upper connected product. -/
theorem exists_actualCyclicDifferentialLift
    (hPianzola : PianzolaForKummerAlgebras κ)
    (T : AffineHopfTorsor κ R A G) (u : G ≃ₐ[κ] (C → J)) {q : ℕ} (hq : 0 < q)
    (ix : C ≃ Fin q) (π : G →ₐc[κ] J) (hπ : ∀ a, π a = u a 1)
    (f : KummerExtension κ q →ₐ[R] A) (hf : Function.Injective f)
    (ζ : κˣ) (hζ : IsPrimitiveRoot ζ q)
    (χ : G)
    (hχ : ∀ d, u χ d = algebraMap κ J ((ζ : κ) ^ (ix d).val))
    (hβ : T.coaction (f (KummerExtension.power κ q 1)) =
      f (KummerExtension.power κ q 1) ⊗ₜ[κ] χ)
    (l : (J →ₐ[κ] κ) → C → (G →ₐ[κ] κ))
    (θ : C →* MulAut (J →ₐ[κ] κ)) (θc : C → J →ₐc[κ] J)
    (hθ : ∀ d p, θ d p = p.comp (θc d : J →ₐ[κ] J))
    (hθOne : θc 1 = BialgHom.id κ J)
    (hθMul : ∀ a b, θc (a * b) = (θc b).comp (θc a))
    (hl : ∀ p d a, l p d a = p (u a d))
    (hOne : l (Bialgebra.counitAlgHom κ J) 1 = Bialgebra.counitAlgHom κ G)
    (hMul : ∀ p q d d', hopfPointMul (l p d) (l q d') =
      l (hopfPointMul p (q.comp (θc d : J →ₐ[κ] J))) (d * d'))
    (hSep : ∀ a : J, a ≠ 0 → ∃ p : J →ₐ[κ] κ, p a ≠ 0)
    (c : C) (hC : c ^ q = 1) (hζc : (ζ : κ) ^ (ix c).val = ζ)
    (j : J →ₐc[κ] H)
    (hFinite : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Module.Finite J H)
    (hEtale : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Algebra.Etale J H)
    (hFlat : letI : Algebra J H := (j : J →ₐ[κ] H).toAlgebra; Module.FaithfullyFlat J H)
    (θH : H →ₐc[κ] H) (hθH : ∀ a, θH (j a) = j (θc c⁻¹ a))
    (dA : Derivation κ A A) (hT : ∀ a, tensorDerivation dA (T.coaction a) = T.coaction (dA a)) :
    ∃ (p : A ≃ₐ[κ] R ⊗[κ] J) (e : ℕ), 0 < e ∧
      ∃ (ξ : κˣ) (E : (R ⊗[κ] H) ≃ₐ[κ] R ⊗[κ] H) (D : Derivation κ (R ⊗[κ] H) (R ⊗[κ] H)),
      let F := (M (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom
      IsPrimitiveRoot ξ (q * e) ∧ ξ ^ e = ζ ∧ E ^ (q * e) = 1 ∧
      (∀ a, p (f a) = a ⊗ₜ[κ] (1 : J)) ∧
      (∀ a, productConstantCoaction κ R J (p a) =
        M p.toAlgHom (AlgHom.id κ J) (M (AlgHom.id κ A) (π : G →ₐ[κ] J) (T.coaction a))) ∧
      (∀ a, (E ^ q) (F a) = F a) ∧
      E ((LaurentPolynomial.T 1 : R) ⊗ₜ[κ] (1 : H)) = (LaurentPolynomial.C (ξ : κ) * LaurentPolynomial.T 1) ⊗ₜ[κ] (1 : H) ∧
      (∀ a, D (F a) = F (dA a)) ∧ (∀ b, D (E b) = E (D b)) ∧
      (∀ b, tensorDerivation D (productConstantCoaction κ R H b) =
        productConstantCoaction κ R H (D b)) ∧
      ∀ a, productConstantCoaction κ R H (F a) =
        M F ((j : J →ₐ[κ] H).comp (π : G →ₐ[κ] J)) (T.coaction a) := by
  letI := T.group_finiteType
  let values : C → κ := fun d => (ζ : κ) ^ (ix d).val
  have hChar : χ = (productComponentHopfPresentation u).inclusion values := by
    apply u.injective
    funext d
    exact (hχ d).trans (productComponentHopfPresentation_inclusion u values d).symm
  obtain ⟨p, hp, hProduct⟩ := exists_actualCyclicResidualProduct_of_pianzola hPianzola
    T u ix 1 π hπ f hf hq (ζ : κ) (IsPrimitiveRoot.coe_units_iff.mpr hζ) (hChar ▸ hβ)
  let ρ := (M (AlgHom.id R A) (π : G →ₐ[κ] J)).comp T.coaction
  have hpCo (a : A) : productConstantCoaction κ R J (p a) =
      M p.toAlgHom (AlgHom.id κ J) (ρ a) := by
    change productConstantCoaction κ (KummerExtension κ q) J (p a) = _
    rw [hProduct]
    change _ = ((M p.toAlgHom (AlgHom.id κ J)).comp
      (M (AlgHom.id κ A) (π : G →ₐ[κ] J))) (T.coaction a)
    simp only [← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]
  let b := l (Bialgebra.counitAlgHom κ J) c
  let E₀ := (torsorPointDeckAction T b).restrictScalars κ
  obtain ⟨E', hE', hOrder', hTwist⟩ := exists_markedSemidirectDeckAction T u l
    (π : G →ₐ[κ] J) θ (fun d => (θc d : J →ₐ[κ] J)) hθ hl hπ hOne hMul hSep c hC
  have hEeq : E' = torsorPointDeckAction T b := AlgEquiv.ext fun a => AlgHom.congr_fun hE' a
  subst E'
  have hPow (n : ℕ) : E₀ ^ n = ((torsorPointDeckAction T b) ^ n).restrictScalars κ := by
    induction n with
    | zero => rfl
    | succ n hn => rw [pow_succ, pow_succ, hn] <;> rfl
  have hOrder : E₀ ^ q = 1 := (hPow q).trans (congrArg (AlgEquiv.restrictScalars κ) hOrder')
  have hTwist' (a : A) : ρ (E₀ a) =
      M E₀.toAlgHom (θc c⁻¹ : J →ₐ[κ] J) (ρ a) := hTwist a
  have hPeriod := coverCyclicActionIterate_eq_one θc hθOne hθMul c hC
  letI : Module.Finite κ (H ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j hFinite
  have hθOrder := coverGroupActionIterate_eq_id_of_finite_lift j hθH hPeriod
  have hβEval : b χ = ζ := by
    change l (Bialgebra.counitAlgHom κ J) c χ = (ζ : κ)
    rw [hl, hχ, AlgHom.commutes, hζc]
    rfl
  have hβScale : E₀ (f (KummerExtension.power κ q 1)) =
      f (KummerExtension.power κ q 1) * algebraMap κ A (ζ : κ) := by
    exact (torsorPointDeckAction_on_eigenfunction T b _ χ hβ).trans (by rw [hβEval])
  have hMark : E₀ (p.symm ((LaurentPolynomial.T 1 : R) ⊗ₜ[κ] (1 : J))) =
      p.symm (laurentScale ζ (LaurentPolynomial.T 1) ⊗ₜ[κ] (1 : J)) := by
    have hRoot : p.symm ((LaurentPolynomial.T 1 : R) ⊗ₜ[κ] (1 : J)) = f (KummerExtension.power κ q 1) := by
      apply p.injective
      exact (p.apply_symm_apply _).trans (hp _).symm
    apply p.injective
    rw [hRoot, hβScale, map_mul, p.commutes, hp, p.apply_symm_apply]
    rw [show laurentScale ζ (LaurentPolynomial.T 1) = LaurentPolynomial.C (ζ : κ) * LaurentPolynomial.T 1 by
      simpa only [Nat.cast_one, pow_one] using laurentScale_T_nat ζ 1]
    change ((LaurentPolynomial.T 1 : R) ⊗ₜ[κ] (1 : J)) * (LaurentPolynomial.C (ζ : κ) ⊗ₜ[κ] (1 : J)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm (LaurentPolynomial.T 1 : R)]
  obtain ⟨e, he, ξ, σ, τ, E, hξ, hξζ, _, hE, hUpperOrder, hDeck⟩ :=
    exists_actualCyclicCentralCover j hFinite hEtale hFlat hθH hq ζ hζ hθOrder
      (ρ.restrictScalars κ) p hpCo E₀ hOrder hMark hTwist'
  have hρ (a : A) : tensorDerivation dA (ρ a) = ρ (dA a) :=
    coverCoaction_restrict_differential dA (T.coaction.restrictScalars κ) hT (π : G →ₐ[κ] J)
      (ρ.restrictScalars κ) (fun _ => rfl) a
  obtain ⟨D, hD, hDE, hCo⟩ := exists_actualCyclicCentralCoverDerivation j hFinite hEtale q e he
    (ρ.restrictScalars κ) p hpCo dA hρ E₀ E (torsorPointDeckAction_differential T dA hT b) hDeck
  have hIter (n : ℕ) (a : A) :
      (E ^ n) (((M (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom) a) =
        ((M (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom) ((E₀ ^ n) a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n hn => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hDeck, hn]
  refine ⟨p, e, he, ξ, E, D, hξ, hξζ, hUpperOrder, hp, hpCo, fun a => ?_, ?_, hD, hDE, hCo, ?_⟩
  · rw [hIter, hOrder]
    rfl
  · rw [← AlgEquiv.coe_algHom E, hE]
    let left := (Algebra.TensorProduct.includeLeft : R →ₐ[κ] R ⊗[κ] H)
    change regularCoverCoordinateStep (laurentScale ξ) θH τ (left (LaurentPolynomial.T 1)) =
      left (LaurentPolynomial.C (ξ : κ) * LaurentPolynomial.T 1)
    exact (regularCoverCoordinateStep_left (laurentScale ξ) θH τ
      (LaurentPolynomial.T 1)).trans
      (congrArg left (by simpa only [Nat.cast_one, pow_one] using laurentScale_T_nat ξ 1))
  · intro a
    let g := M (kummerAlgHom κ e) (j : J →ₐ[κ] H)
    change productConstantCoaction κ R H (g (p a)) = _
    rw [productConstantCoaction_natural (kummerAlgHom κ e) j, hpCo]
    change (((M g (j : J →ₐ[κ] H)).comp (M p.toAlgHom (AlgHom.id κ J))).comp
        (M (AlgHom.id κ A) (π : G →ₐ[κ] J))) (T.coaction a) = _
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      AlgHom.comp_id] <;> rfl

end EValuesFactorization
