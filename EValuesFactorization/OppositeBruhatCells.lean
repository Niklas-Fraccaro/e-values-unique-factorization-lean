import EValuesFactorization.BruhatLeadingMinors
import EValuesFactorization.UpperBorelWeylGeneration
import WideE.LieMatrixCentralizer

/-! Opposite Bruhat coverage detects the boundary of the actual leading-minor big cell. -/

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

set_option maxHeartbeats 1500000 in
/-- Multiplication by the opposite Weyl representative converts the actual
upper Borel coverage into coverage by the opposite Borel double cosets. -/
theorem exists_oppositeBruhatCell_of_upperCoverage
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (n : b.support → G)
    (hn : ∀ (i : b.support) (z : C), hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (F z) =
      F ((Φ).coreflection i.val z : C)) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (H := H) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    let N := Subgroup.closure (Set.range n)
    (∀ p : G, ∃ v ∈ N, ∃ l ∈ B, ∃ r ∈ B, p = l * v * r) →
    ∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r := by
  letI : Group G := hopfPointGroup
  let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
  let B' : Subgroup G := blockTriangularPoints (k := k) (H := H) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
  let N := Subgroup.closure (Set.range n)
  change (∀ p : G, ∃ v ∈ N, ∃ l ∈ B, ∃ r ∈ B, p = l * v * r) →
    ∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r
  intro hCells p
  obtain ⟨s, hs, hFlip⟩ := exists_actualCartanFlip_of_simpleRepresentatives c U hΔ hε hGen F b n hn
  obtain ⟨v, hv, l, hl, r, hr, hEq⟩ := hCells (s⁻¹ * p)
  have hl' : s * l * s⁻¹ ∈ B' :=
    blockTriangular_opposite_of_actualCartanFlip c U hΔ hε hGen s l (F (principalCartanElement b : L))
      w hDiag hFlip hl
  refine ⟨s * v, N.mul_mem hs hv, s * l * s⁻¹, hl', r, hr, ?_⟩
  calc
    p = s * (s⁻¹ * p) := by group
    _ = s * (l * v * r) := by rw [hEq]
    _ = _ := by group

set_option maxHeartbeats 2500000 in
/-- One actual representative for each of the finitely many Weyl
permutations suffices for opposite cell coverage. Representatives with
the same permutation have a ratio in the Cartan block centralizer. -/
theorem exists_finite_representatives_for_oppositeCells
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (n : b.support → G)
    (hn : ∀ (i : b.support) (z : C), hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (F z) =
      F ((Φ).coreflection i.val z : C)) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (H := H) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    let N := Subgroup.closure (Set.range n)
    let W := Subgroup.closure (Set.range fun i : b.support => (Φ).reflection_perm i.val)
    (∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r) →
    ∃ repr : W → G, (∀ a, repr a ∈ N) ∧
      ∀ p : G, ∃ a : W, ∃ l ∈ B', ∃ r ∈ B, p = l * repr a * r := by
  classical
  letI : Group G := hopfPointGroup
  let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
  let B' : Subgroup G := blockTriangularPoints (k := k) (H := H) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
  let N := Subgroup.closure (Set.range n)
  let W := Subgroup.closure (Set.range fun i : b.support => (Φ).reflection_perm i.val)
  let J := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let h := principalCartanElement b
  let t := J.symm (F h)
  have hCartanMat : hopfCotangentMatrix U.val t = Matrix.diagonal ((fun z : ℤ => (z : k)) ∘ w) := by
    rw [← hopfLieMatrix_invariantDerivations, J.apply_symm_apply]
    exact hDiag
  change (∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r) →
    ∃ repr : W → G, (∀ a, repr a ∈ N) ∧
      ∀ p : G, ∃ a : W, ∃ l ∈ B', ∃ r ∈ B, p = l * repr a * r
  intro hCells
  choose repr hRepr A hA hRoots using fun a : W =>
    exists_actualWeylRepresentative c U hΔ hε hGen F b n hn a.val a.prop
  refine ⟨repr, hRepr, fun p => ?_⟩
  obtain ⟨v, hv, l, hl, r, hr, hEq⟩ := hCells p
  obtain ⟨s, hs, Av, hV, hRootsV⟩ :=
    exists_weylPermutation_of_actualRepresentative c U hΔ hε hGen F b n hn v hv
  let a : W := ⟨s, hs⟩
  have hInv : Av.symm = (A a).symm := by
    apply LinearEquiv.ext
    intro z
    apply Module.eval_apply_injective k
    apply b.toWeightBasis.ext
    intro i
    have hBasis : b.toWeightBasis i = (Φ).root i.val := by
      unfold RootPairing.Base.toWeightBasis
      exact Basis.mk_apply _ _ i
    rw [hBasis]
    exact (hRootsV i.val z).symm.trans (hRoots a i.val z)
  have hAeq : Av = A a := congrArg LinearEquiv.symm hInv
  have hAdj : hopfAdjoint v t = hopfAdjoint (repr a) t := by
    apply J.injective
    change J (hopfAdjoint v (J.symm (F h))) = J (hopfAdjoint (repr a) (J.symm (F h)))
    rw [← hopfAdjointInvariantDerivationsLieEquiv_apply c U hΔ hε hGen v,
      ← hopfAdjointInvariantDerivationsLieEquiv_apply c U hΔ hε hGen (repr a),
      hV h, hA a h, hAeq]
  let q := (repr a)⁻¹ * v
  have hq : hopfAdjoint q t = t := by
    change hopfAdjoint ((repr a)⁻¹ * v) t = t
    rw [hopfAdjoint_mul c, hAdj, ← hopfAdjoint_mul c, inv_mul_cancel]
    exact hopfAdjoint_one_point c t
  have hqBlock : q ∈ B := by
    change (U.val.map q).BlockTriangular w
    intro i j hij
    have hFixed : (Algebra.ofId k k).toLinearMap.comp t = t := by
      apply LinearMap.ext
      intro x
      rfl
    have hContra := (hopfAdjoint_eq_self_iff_weightBlocks U hΔ hε hGen w (fun z : ℤ => (z : k))
      (fun r s h e => h (Int.cast_injective e)) t hCartanMat q).mp
        (by rwa [hFixed])
    exact hContra i j (ne_of_gt hij)
  refine ⟨a, l, hl, q * r, B.mul_mem hqBlock hr, ?_⟩
  rw [hEq]
  change l * v * r = l * repr a * ((repr a)⁻¹ * v * r)
  group

omit [CharZero k] [Fintype η] [DecidableEq η] in
/-- The boundary is precisely the union of the opposite double cosets
whose representative has vanishing leading-minor product. -/
theorem leadingMinor_boundary_iff_of_oppositeCoverage
    (w : ι → ℤ) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (H := H) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    ∀ N : Subgroup G,
      (∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r) →
      ∀ p : G, p (blockLeadingDetProduct w U.val) = 0 ↔
        ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r ∧ v (blockLeadingDetProduct w U.val) = 0 := by
  letI : Group G := hopfPointGroup
  let B : Subgroup G := blockTriangularPoints (k := k) (H := H) w U hΔ hε
  let B' : Subgroup G := blockTriangularPoints (k := k) (H := H) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
  let d := blockLeadingDetProduct w U.val
  change ∀ N : Subgroup G, (∀ p : G, ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r) →
    ∀ p : G, p d = 0 ↔ ∃ v ∈ N, ∃ l ∈ B', ∃ r ∈ B, p = l * v * r ∧ v d = 0
  intro N hCells p
  have hZero (l : G) (hl : l ∈ B') (v r : G) (hr : r ∈ B) :
      (l * v * r) d = 0 ↔ v d = 0 := by
    classical
    simpa only [not_not] using not_congr
      (blockLeadingDetProduct_ne_zero_iff_oppositeBorel w U hΔ hε l v r hl hr)
  constructor
  · intro hp
    obtain ⟨v, hv, l, hl, r, hr, hEq⟩ := hCells p
    exact ⟨v, hv, l, hl, r, hr, hEq, (hZero l hl v r hr).mp (hEq ▸ hp)⟩
  · rintro ⟨v, _, l, hl, r, hr, rfl, hv⟩
    exact (hZero l hl v r hr).mpr hv

end

end EValuesFactorization
