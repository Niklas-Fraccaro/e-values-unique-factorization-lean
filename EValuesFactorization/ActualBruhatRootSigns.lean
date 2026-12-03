import EValuesFactorization.ActualWeylRepresentatives
import EValuesFactorization.BlockBorelPoints
import EValuesFactorization.PrincipalSimpleRootCoordinate
import EValuesFactorization.WeylRootPointTransport
import EValuesFactorization.WeylRootTransport

/-! The sign of a transported root determines which actual root subgroup enters the Borel. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 2400000 in
/-- Of the two opposite one-parameter subgroups, one has its conjugate by
the inverse of an actual Weyl representative in the actual upper Borel. -/
theorem bruhatRootConjugate_mem_upperBorel_of_generatedWeyl
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (n : b.support → G)
    (hn : ∀ (i : b.support) (z : C), hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (F z) =
      F ((Φ).coreflection i.val z : C))
    (i r : C.root) (hr : (Φ).root r = -(Φ).root i)
    (x y : L) (hx : x ∈ rootVectorSpace r) (hy : y ∈ rootVectorSpace i)
    (X Y : k → G)
    (hX : ∀ t, U.val.map (X t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F x)))
    (hY : ∀ t, U.val.map (Y t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F y)))
    (p : G) :
    letI : Group G := hopfPointGroup
    p ∈ Subgroup.closure (Set.range n) →
    (∀ t, p⁻¹ * X t * p ∈ blockTriangularPoints (k := k) (H := H) w U hΔ hε) ∨
      ∀ t, p⁻¹ * Y t * p ∈ blockTriangularPoints (k := k) (H := H) w U hΔ hε := by
  classical
  letI : Group G := hopfPointGroup
  let N := Subgroup.closure (Set.range n)
  let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
  let T := hopfLieMatrixHom U.val hΔ
  let ρ := T.comp F
  intro hp
  obtain ⟨s, _, A, hA, hs⟩ :=
    exists_weylPermutation_of_actualRepresentative c U hΔ hε hGen F b n hn p⁻¹ (N.inv_mem hp)
  have hInto (j : C.root) (v : L) (hv : v ∈ rootVectorSpace j) (Z : k → G)
      (hZ : ∀ t, U.val.map (Z t) = IsNilpotent.exp (t • ρ v))
      (hNeg : -(Φ).root (s j) ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
      ∀ t, p⁻¹ * Z t * p ∈ B := by
    have hNZ : ∃ h : C, (Φ).root j h ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact (Φ).ne_zero j (LinearMap.ext hc)
    obtain ⟨h, hh⟩ := hNZ
    have hNil : IsNilpotent (ρ v) := by
      apply isNilpotent_of_lie_eq_smul_ne_zero (ρ (h : L)) (ρ v) ((Φ).root j h) hh
      have hWeight : ⁅(h : L), v⁆ = (Φ).root j h • v := lie_eq_smul_of_mem_rootSpace hv h
      rw [← LieHom.map_lie, hWeight, LieHom.map_smul]
    let S : Set C.root := {j}
    intro t
    have ht : t • v ∈ ⨆ j : S, rootVectorSpace j.val :=
      le_iSup (fun j : S => rootVectorSpace j.val) ⟨j, Set.mem_singleton j⟩ ((rootVectorSpace j).smul_mem t hv)
    have hStrict := principalUpperMatrix_of_negativeWeylImages c U hΔ hε hGen F b w hDiag p⁻¹ A hA s hs S
      (fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ hNeg) (t • v) ht
    have hMatrix : ρ (t • v) = t • ρ v := LieHom.map_smul ρ t v
    have htNil : IsNilpotent (ρ (t • v)) := hMatrix.symm ▸ hNil.smul t
    have htExp : U.val.map (Z t) = IsNilpotent.exp (ρ (t • v)) := by rw [hZ, hMatrix]
    have hPt := blockUnitriangular_conjugate_of_exponentialPoint c U hΔ hε hGen p⁻¹ (Z t) (F (t • v))
      htNil htExp w hStrict
    exact (by simpa only [inv_inv] using hPt : BlockUnitriangular w (U.val.map (p⁻¹ * Z t * p))).1
  rcases b.root_mem_or_neg_mem (s i) with hPos | hNeg
  · have hOpp : (Φ).root (s r) = -(Φ).root (s i) := by
      apply LinearMap.ext
      intro z
      change (Φ).root (s r) z = -((Φ).root (s i) z)
      rw [hs r z, hs i z, hr, LinearMap.neg_apply]
    exact Or.inl (hInto r x hx X hX (by rw [hOpp, neg_neg]; exact hPos))
  · exact Or.inr (hInto i y hy Y hY hNeg)

end

end EValuesFactorization
