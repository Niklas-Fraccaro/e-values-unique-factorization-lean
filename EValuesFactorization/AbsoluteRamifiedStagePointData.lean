import EValuesFactorization.AbsoluteRamifiedStageTorsor
import EValuesFactorization.AbsoluteRamifiedPointGroup
import EValuesFactorization.AbsoluteRelativeRestriction
import EValuesFactorization.AbsoluteKummerQuotientMark
import EValuesFactorization.RelativeTensorBaseChange

/-! Assemble the marked absolute torsor, its relative subgroup, and the
literal semidirect law before specializing the ground and stage algebras. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit
open scoped TensorProduct Polynomial

universe u

variable {k P H : Type u} [Field k] [CommRing P] [Algebra k P]
  [Algebra (LaurentPolynomial k) P] [IsScalarTower k (LaurentPolynomial k) P]
  [CommRing H] [HopfAlgebra k H]

/-- The marked polynomial chart puts the absolute action and its relative
restriction on the original differential algebra. -/
def HasAbsoluteRamifiedStagePointData (q : ℕ) (D : Derivation k P P)
    (ρ : P →ₐ[k] P ⊗[k] H) (root log : P) : Prop :=
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let Γ := rootsOfUnity q k × Multiplicative k
  ∃ (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q) (G : Type u) (ring : CommRing G),
    letI : CommRing G := ring
    ∃ (hopf : HopfAlgebra k G),
    letI : HopfAlgebra k G := hopf
    letI : Group (G →ₐ[k] k) := hopfPointGroup
    ∃ (T : AffineHopfTorsor k (LaurentPolynomial k) P G) (j : (Fin q → H[X]) ≃ₐ[k] G)
      (r : G →ₐc[k] H) (φ : Γ →* MulAut (H →ₐ[k] k))
      (E : ((H →ₐ[k] k) ⋊[φ] Γ) ≃* (G →ₐ[k] k)),
      (∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a)) ∧
      (r : G →ₐ[k] H) = absoluteDeckRelativeRestriction j ⟨0, hq⟩ ∧ Surjective r ∧
      (∀ p (c : Γ), E ⟨p, c⟩ = (polynomialDeckPoint
        ((kummerLogDeckBranches hq ζ hζ).symm c.1) c.2.toAdd p).comp j.symm.toAlgHom) ∧
      (∀ a, Algebra.TensorProduct.map (AlgHom.id k P) (r : G →ₐ[k] H) (T.coaction a) = ρ a) ∧
      T.coaction root = root ⊗ₜ[k] j (fun i => algebraMap k H[X] (ζ ^ i.val)) ∧
      ∀ p (c : Γ), affineTorsorPointEndomorphism T (E ⟨p, c⟩) log =
        log + algebraMap k P c.2.toAdd

section Assembly

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra (LaurentPolynomial k) S]
  [IsScalarTower k (LaurentPolynomial k) S] [CharZero k] [IsAlgClosed k]
  [IsDomain H] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k q
local notation "Sₚ" => RamifiedRelativeStage k q S
local notation "J" => Sₚ ⊗[k] H

local instance absoluteRamifiedPointDataStageRing : CommRing Sₚ := Algebra.TensorProduct.instCommRing
local instance absoluteRamifiedPointDataGroundAlgebra : Algebra k Sₚ := Algebra.TensorProduct.leftAlgebra
local instance absoluteRamifiedPointDataTensorRing : CommRing J := Algebra.TensorProduct.instCommRing
local instance absoluteRamifiedPointDataBaseAlgebra : Algebra Q Sₚ := Algebra.TensorProduct.rightAlgebra
local instance absoluteRamifiedPointDataLaurentTower : IsScalarTower R Q Sₚ :=
  Algebra.TensorProduct.right_isScalarTower
local instance (priority := 4500) absoluteRamifiedPointDataGroundSMul : SMul k Sₚ :=
  absoluteRamifiedPointDataGroundAlgebra.toSMul
local instance (priority := 4500) absoluteRamifiedPointDataBaseSMul : SMul Q Sₚ :=
  absoluteRamifiedPointDataBaseAlgebra.toSMul
local instance (priority := 4500) absoluteRamifiedPointDataSMulComm : SMulCommClass k Q Sₚ :=
  ⟨fun a b x => by
    simp only [Algebra.smul_def]
    ac_rfl⟩
local instance absoluteRamifiedPointDataRelativeGroup : Group (H →ₐ[k] k) := hopfPointGroup

local instance absoluteRamifiedPointDataGroundTower : IsScalarTower k Q Sₚ :=
  relativeTensorRightScalarTower («R» := R) (B := Q) (S := S) (k := k)

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The actual native relative torsor gives the marked absolute and relative
groups on the same ramified differential algebra. -/
theorem exists_absoluteRamifiedStagePointData
    [IsDomain Sₚ] [Module.FaithfullyFlat R Sₚ]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (laurentEulerDerivation b))
    (X : AffineHopfTorsor k Q Sₚ H)
    (hBase : Injective (Algebra.TensorProduct.includeRight : Q →ₐ[R] Sₚ)) :
    let D := ramifiedRelativeStageEulerDerivation k hq dS hS
    (∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a)) →
    (∀ a, D a = 0 → ∃ c : k, algebraMap k Sₚ c = a) →
    HasAbsoluteRamifiedStagePointData (H := H) q D (X.coaction.restrictScalars k)
      (ramifiedRelativeCoordinate k q S) (ramifiedRelativeLog k q S) := by
  intro D hX hC
  classical
  letI : Algebra.FiniteType k H := X.group_finiteType
  obtain ⟨hD, m, T, j, C, hT, hMark, hEval⟩ :=
    exists_absoluteRamifiedStageTorsor hq ζ hζ dS hS X hX hC
  let I := pvConstantHopfAlgebra laurentEulerDerivation
    (ramifiedRelativeStageEulerDerivation k hq dS hS) hD m hC
  let G := pvConstantAlgebra laurentEulerDerivation (ramifiedRelativeStageEulerDerivation k hq dS hS) hD
  letI : HopfAlgebra k G := I
  letI : Nontrivial Sₚ := IsDomain.toNontrivial
  obtain ⟨φ, E, hE⟩ :=
    exists_absoluteRamifiedPointGroup (S := S) (G := G) hq ζ hζ T X j C hBase hMark hEval
  have h₀ : (kummerLogDeckBranches hq ζ hζ).symm 1 = ⟨0, hq⟩ := by
    apply (kummerLogDeckBranches hq ζ hζ).injective
    rw [Equiv.apply_symm_apply, kummerLogDeckBranches_zero]
  have h₁ : (1 : Multiplicative k).toAdd = 0 := rfl
  obtain ⟨r, hr, hSurj⟩ := exists_absoluteRelativeBialgRestriction j ⟨0, hq⟩ φ E (fun p => by
    simpa only [Prod.fst_one, Prod.snd_one, h₁, h₀] using hE p 1)
  letI : Algebra.FiniteType k H[X] := Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  letI : Algebra.FiniteType k R := AddMonoidAlgebra.finiteType_iff_group_fg.mpr
    (AddGroup.fg_iff.mpr ⟨{1}, AddSubgroup.closure_singleton_int_one_eq_top, Set.finite_singleton 1⟩)
  letI : Algebra.FiniteType R Sₚ := T.finiteType
  letI : Algebra.FiniteType k Sₚ := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hSep (a : G) (ha : a ≠ 0) : ∃ p : G →ₐ[k] k, p a ≠ 0 := by
    have h : ∃ i : Fin q, j.symm a i ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      apply ha
      apply j.symm.injective
      rw [map_zero]
      exact funext fun i => Classical.not_not.mp fun hi => hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := h
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hi
    exact ⟨p.comp ((Pi.evalAlgHom k (fun _ : Fin q => H[X]) i).comp j.symm.toAlgHom), hp⟩
  have hρ (a : Sₚ) : Algebra.TensorProduct.map (AlgHom.id k Sₚ) (r : G →ₐ[k] H) (T.coaction a) =
      (X.coaction.restrictScalars k) a := by
    rw [hr]
    exact absoluteRamifiedCoaction_restrict hq ζ hζ T X j C hMark hEval a
  have hRoot := absoluteRamifiedKummerCoordinate_coaction hq ζ hζ T X j C hMark hEval hSep
  have hLog (p : H →ₐ[k] k) (c : rootsOfUnity q k × Multiplicative k) :
      affineTorsorPointEndomorphism T (E ⟨p, c⟩) (ramifiedRelativeLog k q S) =
        ramifiedRelativeLog k q S + algebraMap k Sₚ c.2.toAdd := by
    let b := (kummerLogDeckBranches hq ζ hζ).symm c.1
    rw [hE p c]
    change affineTorsorPointEndomorphism T ((polynomialDeckPoint b c.2.toAdd p).comp j.symm.toAlgHom)
      (algebraMap Q Sₚ (Polynomial.X : Q)) = _
    rw [absoluteRamifiedPoint_action_on_base hq ζ hζ T X j C hMark hEval]
    change (ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ b)
      (kummerLogDeckUnit_pow hq ζ hζ b) c.2.toAdd) ((1 : S) ⊗ₜ[R] (Polynomial.X : Q)) = _
    rw [ramifiedRelativeDeck_tmul]
    have hX : ramifiedLogDeck k (kummerLogDeckUnit hq ζ hζ b)
        (kummerLogDeckUnit_pow hq ζ hζ b) c.2.toAdd (Polynomial.X : Q) =
        Polynomial.X + algebraMap k Q c.2.toAdd := by
      exact laurentLogDeck_X k (kummerLogDeckUnit hq ζ hζ b) c.2.toAdd
    rw [hX, TensorProduct.tmul_add]
    exact congrArg (ramifiedRelativeLog k q S + ·)
      (IsScalarTower.algebraMap_apply k Q Sₚ c.2.toAdd).symm
  exact ⟨hq, ζ, hζ, G, inferInstance, I, T, j, r, φ, E, hT, hr, hSurj, hE, hρ, hRoot, hLog⟩

end Assembly

end

end EValuesFactorization
