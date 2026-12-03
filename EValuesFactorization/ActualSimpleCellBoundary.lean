import EValuesFactorization.ActualOppositeCellSpecialization
import EValuesFactorization.BruhatLeadingMinors
import EValuesFactorization.OppositePrincipalCartan
import EValuesFactorization.WeylBoundaryDescent
import EValuesFactorization.WeylOppositeChamber
import WideE.LieMatrixCentralizer

/-! Every non-open opposite cell is contained in the closure of a simple cell. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 4100000 in
/-- The vanishing ideals of the simple cells detect vanishing on the
entire leading-minor boundary of the actual opposite decomposition. -/
theorem vanishing_on_actual_boundary_of_simple_cells
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (R : ∀ i : b.support, ActualBruhatRootFamily c U hΔ hε hGen F i.val) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
    let d := blockLeadingDetProduct w U.val
    (∀ p : G, ∃ v ∈ Subgroup.closure (Set.range n), ∃ l ∈ B', ∃ r ∈ B, p = l * v * r) →
    ∀ a : H, (∀ i : b.support, ∀ l ∈ B', ∀ r ∈ B, (l * n i * r) a = 0) →
      ∀ p : G, p d = 0 → p a = 0 := by
  classical
  letI : Group G := hopfPointGroup
  letI : Fintype C.root := Fintype.ofFinite _
  letI : NoZeroSMulDivisors ℤ C := NoZeroSMulDivisors.int_of_charZero k C
  letI : NoZeroSMulDivisors ℤ (C →ₗ[k] k) := NoZeroSMulDivisors.int_of_charZero k _
  let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
  let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
  let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
  let d := blockLeadingDetProduct w U.val
  let N := Subgroup.closure (Set.range n)
  let P := AddSubmonoid.closure ((Φ).root '' b.support)
  let h := principalCartanElement b
  let Adj := hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let t := E.symm (F h)
  change (∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r) →
    ∀ a : H, (∀ i : b.support, ∀ l ∈ B', ∀ r ∈ B, (l * n i * r) a = 0) →
      ∀ p : G, p d = 0 → p a = 0
  intro hCover a ha p hp
  have hn (i : b.support) (z : C) : Adj (n i) (F z) = F ((Φ).coreflection i.val z : C) :=
    (R i).coreflection z
  have hAdjMul (p q : G) (X : g) : Adj (p * q) X = Adj p (Adj q X) := by
    change (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (p * q)) X =
      (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p)
        ((hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen q) X)
    simp only [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfAdjoint_mul c, LinearEquiv.symm_apply_apply]
  obtain ⟨o, ho, hoPos, _⟩ := exists_weylPermutation_reversingSigns b
  obtain ⟨_, _, O, _, hO⟩ := exists_actualWeylRepresentative c U hΔ hε hGen F b n hn o ho
  have hOH : O h = -h := cartanAction_principal_eq_neg_of_oppositeWeyl b o O hO hoPos
  have hCartanMat : hopfCotangentMatrix U.val t = Matrix.diagonal ((fun z : ℤ => (z : k)) ∘ w) := by
    rw [← hopfLieMatrix_invariantDerivations, E.apply_symm_apply]
    exact hDiag
  have hZeroMem (v : G) (A : C ≃ₗ[k] C) (s : Equiv.Perm C.root)
      (hA : ∀ z : C, Adj v⁻¹ (F z) = F (A z))
      (hs : ∀ (i : C.root) (z : C), (Φ).root (s i) z = (Φ).root i (A.symm z))
      (hZero : (rootInversions b s).card = 0) : v ∈ B := by
    have hsPos (j : C.root) (hj : (Φ).root j ∈ P) : (Φ).root (s j) ∈ P := by
      apply (b.root_mem_or_neg_mem (s j)).resolve_right
      intro hj'
      have h := (mem_rootInversions b s j).mpr ⟨hj, hj'⟩
      rw [Finset.card_eq_zero.mp hZero] at h
      simp at h
    have hOA (j : C.root) (z : C) :
        (Φ).root ((o * s) j) z = (Φ).root j ((A.trans O).symm z) := by
      change (Φ).root (o (s j)) z = (Φ).root j (A.symm (O.symm z))
      rw [hO, hs]
    have hOAH : O (A h) = -h :=
      cartanAction_principal_eq_neg_of_oppositeWeyl b (o * s) (A.trans O) hOA
        (fun j hj => hoPos (s j) (hsPos j hj))
    have hAH : A h = h := O.injective (hOAH.trans hOH.symm)
    have hFix : hopfAdjoint v⁻¹ t = t := by
      apply E.injective
      change E (hopfAdjoint v⁻¹ (E.symm (F h))) = E (E.symm (F h))
      rw [← hopfAdjointInvariantDerivationsLieEquiv_apply c U hΔ hε hGen v⁻¹, hA, hAH, E.apply_symm_apply]
    apply (B.inv_mem_iff).mp
    change (U.val.map (v⁻¹ : G)).BlockTriangular w
    intro j l hjl
    have hId : (Algebra.ofId k k).toLinearMap.comp t = t := by
      ext
      rfl
    have hBlock := (hopfAdjoint_eq_self_iff_weightBlocks U hΔ hε hGen w (fun z : ℤ => (z : k))
      (fun r s h e => h (Int.cast_injective e)) t hCartanMat v⁻¹).mp
        (by rwa [hId])
    exact hBlock j l (ne_of_gt hjl)
  have hInduct (m : ℕ) : ∀ (v : G) (A : C ≃ₗ[k] C) (s : Equiv.Perm C.root),
      (∀ z : C, Adj v⁻¹ (F z) = F (A z)) →
      (∀ (i : C.root) (z : C), (Φ).root (s i) z = (Φ).root i (A.symm z)) →
      (rootInversions b s).card = m → 0 < m →
      ∀ l ∈ B', ∀ r ∈ B, (l * v * r) a = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v A s hA hs hCard hPositive
      let T := A.symm.dualMap
      have hT (j : C.root) : T ((Φ).root j) = (Φ).root (s j) := by
        ext z
        exact (hs j z).symm
      obtain ⟨i, hi⟩ := exists_inverted_simpleRoot b s T hT
        (Finset.card_pos.mp (hCard ▸ hPositive))
      let q := (n i)⁻¹ * v
      let D := (Φ).coreflection i.val
      let W := (Φ).reflection_perm i.val
      let s₀ := s * W
      let A₀ := D.trans A
      have hq : q⁻¹ = v⁻¹ * n i := by
        dsimp only [q]
        group
      have hv : v = n i * q := by
        dsimp only [q]
        group
      have hA₀ (z : C) : Adj q⁻¹ (F z) = F (A₀ z) := by
        rw [hq, hAdjMul, hn, hA]
        rfl
      have hs₀ (j : C.root) (z : C) : (Φ).root (s₀ j) z = (Φ).root j (A₀.symm z) := by
        change (Φ).root (s (W j)) z = (Φ).root j (D.symm (A.symm z))
        rw [hs, root_coreflection_apply i.val j (A.symm z)]
      have hDrop : (rootInversions b s₀).card + 1 = m :=
        (card_rootInversions_mul_simple_of_inverted b s T hT i hi).trans hCard
      by_cases hZero : (rootInversions b s₀).card = 0
      · intro l hl r hr
        have hqB := hZeroMem q A₀ s₀ hA₀ hs₀ hZero
        rw [hv, mul_assoc l, mul_assoc (n i), ← mul_assoc l]
        exact ha i l hl (q * r) (B.mul_mem hqB hr)
      · have hPos : (Φ).root (s₀ i.val) ∈ P := by
          have he : (Φ).root (W i.val) = -(Φ).root i.val := by
            rw [(Φ).root_reflection_perm, (Φ).reflection_apply_self]
          change (Φ).root (s (W i.val)) ∈ P
          rwa [← hT (W i.val), he, map_neg, hT]
        obtain ⟨γ, h₀, hCurve⟩ :=
          exists_actual_oppositeCell_specialization c U hΔ hε hGen F b w hDiag i (R i) q A₀ s₀ hA₀ hs₀ hPos
        have hVan := ih (rootInversions b s₀).card (by omega) q A₀ s₀ hA₀ hs₀ rfl (Nat.pos_of_ne_zero hZero)
        rw [hv]
        exact vanishing_on_oppositeCell_specialization γ (n i) q B' B h₀ hCurve a hVan
  obtain ⟨v, hv, l, hl, r, hr, hEq⟩ := hCover p
  obtain ⟨s, _, A, hA, hs⟩ := exists_weylPermutation_of_actualRepresentative c U hΔ hε hGen F b n hn
    v⁻¹ (N.inv_mem hv)
  have hNonzero : (rootInversions b s).card ≠ 0 := by
    intro hc
    have hvB := hZeroMem v A s hA hs hc
    have hOpen : (l * 1 * (v * r)) d ≠ 0 := by
      apply (blockLeadingDetProduct_ne_zero_iff_oppositeBorel w U hΔ hε l 1 (v * r) hl
        (B.mul_mem hvB hr)).mpr
      change (Bialgebra.counitAlgHom k H).toRingHom (blockLeadingDetProduct w U.val) ≠ 0
      rw [blockLeadingDetProduct_map]
      have hI : U.val.map (Bialgebra.counitAlgHom k H).toRingHom = (1 : Matrix ι ι k) := by
        ext j l
        exact (hε j l).trans Matrix.one_apply.symm
      rw [hI]
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      rw [Matrix.toBlock_one_self, Matrix.det_one]
      exact one_ne_zero
    apply hOpen
    rw [mul_one, ← mul_assoc, ← hEq]
    exact hp
  rw [hEq]
  exact hInduct _ v A s hA hs rfl (Nat.pos_of_ne_zero hNonzero) l hl r hr

end

end EValuesFactorization
