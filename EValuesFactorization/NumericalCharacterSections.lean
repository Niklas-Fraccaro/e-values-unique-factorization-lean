import EValuesFactorization.DetectingTorusTower
import EValuesFactorization.TorusAdditiveCoordinates
import EValuesFactorization.NumericalCharacterLattice
import EValuesFactorization.CharacterTowerSections
import EValuesFactorization.BialgHomTower
import Stage16AlgebraicCoefficientField

/-! Compatible detecting tori give sections on the actual numerical character lattices. -/

namespace EValuesFactorization

noncomputable section

open WideE Function

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

local notation "k₀" => WideE.AlgebraicComplex
local notation "K" => AddMonoidAlgebra k₀
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k₀

variable {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, IsDomain (H n)]
  [∀ n, HopfAlgebra k₀ (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
  (j : ∀ n, H n →ₐ[k₀] ℂ) (hj : ∀ n, Injective (j n))
  (hjStep : ∀ n, (j (n + 1)).comp (i n : H n →ₐ[k₀] H (n + 1)) = j n)
  (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (j n (u : H n)))

local notation "V" => (fun n => numericalCharacterLattice (j n) (classify n))
local notation "b" => (fun n => numericalCharacterGroupBialgHom (j n) (classify n) (hj n))
local notation "φ" => bialgHomTowerTransition i

omit [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)] in
include hjStep in
theorem numericalTowerCharacterLattice_monotone : Monotone V := by
  intro n m h
  exact numericalCharacterLattice_le (j n) (j m) (classify n) (classify m)
    (φ n m h) (algHom_comp_bialgHomTowerTransition i j hjStep h)

private theorem splitTorusNumericalCharacter_monomial
    {D Λ : Type*} [CommRing D] [HopfAlgebra k₀ D] [CommGroup Λ]
    (f : D →ₐc[k₀] MonoidAlgebra k₀ Λ) (q : D →ₐ[k₀] ℂ) (hq : Injective q)
    (c : ∀ u : Dˣ, IsAlgebraicScalarExp (q (u : D)))
    (a : numericalCharacterLattice q c) :
    f (numericalCharacterGroupBialgHom q c hq (AddMonoidAlgebra.single a 1)) =
      MonoidAlgebra.of k₀ Λ (splitTorusCharacterRestriction k₀ f
        (Additive.toMul ((numericalCharacterPhaseEquiv q c hq).symm a))) := by
  simp only [numericalCharacterGroupBialgHom, characterGroupBialgHom_single, one_smul,
    splitTorusCharacterRestriction_monomial]
  rfl

include hi hjStep in
/-- The phase subgroup of every stage admits the same retraction to all phases. -/
theorem exists_numericalCharacterTowerSections
    (cover : ∀ a : k₀, ∃ n, a ∈ V n) :
    ∃ s : ∀ n, H n →ₐc[k₀] K k₀,
      (∀ n, (s n).comp (b n) = M (V n).subtype) ∧
      ∀ n m h, (s m).comp (φ n m h) = s n := by
  letI : IsAlgClosed k₀ := StrictEUnit.algebraicComplex_isAlgClosed
  have hV : Monotone V := numericalTowerCharacterLattice_monotone i j hjStep classify
  obtain ⟨T, t, ht⟩ := exists_compatible_characterDetectingTori H i hi
  let Λ (n : ℕ) := Multiplicative (diagonalCharacterLattice (T n).weights)
  let τ (n m : ℕ) (h : n ≤ m) : MonoidAlgebra k₀ (Λ n) →ₐc[k₀] MonoidAlgebra k₀ (Λ m) :=
    bialgHomTowerTransition t n m h
  have hτ (n m : ℕ) (h : n ≤ m) : (τ n m h).comp (T n).quotient = (T m).quotient.comp (φ n m h) := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [show τ n n le_rfl = BialgHom.id k₀ (MonoidAlgebra k₀ (Λ n)) from
        bialgHomTowerTransition_self t n, bialgHomTowerTransition_self,
        BialgHom.id_comp, BialgHom.comp_id]
    | succ m hm ih =>
      rw [show τ n (m + 1) (Nat.le_succ_of_le hm) =
        (t m).comp (τ n m hm) from bialgHomTowerTransition_succ t hm,
        bialgHomTowerTransition_succ i hm, BialgHom.comp_assoc, ih,
        ← BialgHom.comp_assoc, (ht m).2, BialgHom.comp_assoc]
  have hτinj (n m : ℕ) (h : n ≤ m) : Injective (τ n m h) := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [show τ n n le_rfl = BialgHom.id k₀ (MonoidAlgebra k₀ (Λ n)) from
        bialgHomTowerTransition_self t n]
      exact injective_id
    | succ m hm ih =>
      rw [show τ n (m + 1) (Nat.le_succ_of_le hm) =
        (t m).comp (τ n m hm) from bialgHomTowerTransition_succ t hm]
      exact (ht m).1.comp ih
  let l (n m : ℕ) (h : n ≤ m) := (splitTorusLatticeMap k₀ (τ n m h)).toAdditive
  letI : DirectedSystem (fun n => Additive (Λ n)) (fun n m h => l n m h) := by
    constructor
    · intro n x
      have hId : splitTorusLatticeMap k₀ (τ n n le_rfl) = MonoidHom.id (Λ n) := by
        rw [show τ n n le_rfl = BialgHom.id k₀ (MonoidAlgebra k₀ (Λ n)) from
          bialgHomTowerTransition_self t n, ← MonoidAlgebra.mapDomainBialgHom_id,
          splitTorusLatticeMap_mapDomainBialgHom]
      exact DFunLike.congr_fun hId x
    · intro r m n hnm hmr x
      have hComp : splitTorusLatticeMap k₀ (τ n r (hnm.trans hmr)) =
          (splitTorusLatticeMap k₀ (τ m r hmr)).comp (splitTorusLatticeMap k₀ (τ n m hnm)) := by
        rw [← splitTorusLatticeMap_comp]
        exact congrArg (splitTorusLatticeMap k₀) (bialgHomTowerTransition_comp t hnm hmr).symm
      exact (DFunLike.congr_fun hComp x).symm
  have hl (n m : ℕ) (h : n ≤ m) : Injective (l n m h) := by
    change Injective (splitTorusLatticeMap k₀ (τ n m h))
    intro x y heq
    apply (MonoidAlgebra.of_injective (k := k₀) (G := Λ n))
    apply hτinj n m h
    rw [← mapDomainBialgHom_splitTorusLatticeMap k₀ (τ n m h),
      splitTorus_mapDomain_monomial, splitTorus_mapDomain_monomial]
    exact congrArg (MonoidAlgebra.of k₀ (Λ m)) heq
  let ρ (n : ℕ) : V n →+ Additive (Λ n) :=
    (splitTorusCharacterRestriction k₀ (T n).quotient).toAdditive.comp
      (numericalCharacterPhaseEquiv (j n) (classify n) (hj n)).symm.toAddMonoidHom
  have hρ (n : ℕ) : Injective (ρ n) :=
    (T n).detects.comp (numericalCharacterPhaseEquiv (j n) (classify n) (hj n)).symm.injective
  let a (n : ℕ) : H n →ₐc[k₀] K (Additive (Λ n)) :=
    monoidAlgebraToAdditiveBialgHom.comp (T n).quotient
  have ha (n : ℕ) : (a n).comp (b n) = M (ρ n) := by
    apply BialgHom.coe_algHom_injective
    apply AddMonoidAlgebra.algHom_ext
    intro x
    change monoidAlgebraToAdditiveBialgHom ((T n).quotient (b n (AddMonoidAlgebra.single x 1))) =
      AddMonoidAlgebra.mapDomain (ρ n) (AddMonoidAlgebra.single x 1)
    rw [splitTorusNumericalCharacter_monomial, AddMonoidAlgebra.mapDomain_single]
    exact monoidAlgebraToAdditiveBialgHom_single _ _
  have haτ (n m : ℕ) (h : n ≤ m) : (a m).comp (φ n m h) = (M (l n m h)).comp (a n) := by
    let c (r : ℕ) : MonoidAlgebra k₀ (Λ r) →ₐc[k₀] K (Additive (Λ r)) :=
      monoidAlgebraToAdditiveBialgHom
    change ((c m).comp (T m).quotient).comp (φ n m h) =
      (M (l n m h)).comp ((c n).comp (T n).quotient)
    rw [BialgHom.comp_assoc, ← hτ, ← BialgHom.comp_assoc, ← BialgHom.comp_assoc]
    congr 1
    change (c m).comp (τ n m h) = (M (l n m h)).comp (c n)
    conv_lhs => rw [← mapDomainBialgHom_splitTorusLatticeMap k₀ (τ n m h)]
    exact monoidAlgebraToAdditiveBialgHom_natural _
  have hρl (n m : ℕ) (h : n ≤ m) :
      (ρ m).comp (AddSubgroup.inclusion (hV h)) = (l n m h).comp (ρ n) := by
    have hb := numericalCharacterGroupBialgHom_natural (j n) (j m) (classify n) (classify m)
      (hj n) (hj m) (φ n m h) (algHom_comp_bialgHomTowerTransition i j hjStep h)
    let v := AddSubgroup.inclusion (hV h)
    have heq : M ((ρ m).comp v) = M ((l n m h).comp (ρ n)) := calc
      _ = (M (ρ m)).comp (M v) := AddMonoidAlgebra.mapDomainBialgHom_comp _ _
      _ = (a m).comp ((b m).comp (M v)) := by rw [← ha, BialgHom.comp_assoc]
      _ = ((a m).comp (φ n m h)).comp (b n) :=
        (congrArg (fun f : K (V n) →ₐc[k₀] H m => (a m).comp f) hb.symm).trans
          (BialgHom.comp_assoc _ _ _).symm
      _ = (M (l n m h)).comp (M (ρ n)) := by rw [haτ, BialgHom.comp_assoc, ha]
      _ = _ := (AddMonoidAlgebra.mapDomainBialgHom_comp _ _).symm
    apply AddMonoidHom.ext
    intro x
    have hx := DFunLike.congr_fun heq (AddMonoidAlgebra.single x 1)
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single x (1 : k₀)) =
      AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single x (1 : k₀)) at hx
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single] at hx
    exact Finsupp.single_left_injective (one_ne_zero : (1 : k₀) ≠ 0) hx
  exact exists_compatible_characterTowerSections V hV l ρ cover hl hρ hρl b a ha φ haτ

end

end EValuesFactorization
