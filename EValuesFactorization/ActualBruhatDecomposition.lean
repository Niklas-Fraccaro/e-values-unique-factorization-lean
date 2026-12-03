import EValuesFactorization.ActualBruhatRootFamily
import EValuesFactorization.ActualBruhatRootSigns
import EValuesFactorization.ActualBruhatSimpleStep
import EValuesFactorization.BruhatDoubleCosets
import EValuesFactorization.UpperBorelWeylGeneration

/-! The actual principal block Borel and Weyl representatives give double-coset coverage. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

private theorem additivePoint_zero_and_neg {k G : Type*} [AddGroup k] [Group G]
    (x : k → G) (hx : ∀ s t, x (s + t) = x s * x t) :
    x 0 = 1 ∧ ∀ t, x (-t) = (x t)⁻¹ := by
  have h : x 0 = x 0 * x 0 := by simpa only [zero_add] using hx 0 0
  have h₀ : x 0 = 1 := (mul_left_cancel ((mul_one _).trans h)).symm
  refine ⟨h₀, fun t => ?_⟩
  have he : x (-t) * x t = 1 := by rw [← hx, neg_add_cancel, h₀]
  calc
    x (-t) = x (-t) * (x t * (x t)⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = _ := by rw [← mul_assoc, he, one_mul]

universe u

variable {k H Q : Type u} {ι η σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype σ] [Fintype τ]

local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 3200000 in
/-- The literal upper Borel double cosets indexed by the supplied simple
root families cover the affine group. -/
theorem actualBruhatDoubleCoset_of_rootFamilies
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hTorus : ∀ i j, i ≠ j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (R : ∀ i : b.support, ActualBruhatRootFamily c U hΔ hε hGen S.incl i.val) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
    ∀ p : G, ∃ v ∈ Subgroup.closure (Set.range n), ∃ l ∈ B, ∃ r ∈ B, p = l * v * r := by
  letI : Group G := hopfPointGroup
  let Φ := LieAlgebra.IsKilling.rootSystem C
  let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
  let F := S.incl
  let T := hopfLieMatrixHom U.val hΔ
  let ρ := T.comp F
  let h := principalCartanElement b
  let X (i : b.support) := (R i).negativePoint
  let Y (i : b.support) := (R i).positivePoint
  let Z (i : b.support) := (R i).corootPoint
  let n (i : b.support) := X i 1 * Y i (-1) * X i 1
  let N := Subgroup.closure (Set.range n)
  have hn (i : b.support) (z : C) :
      hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (F z) = F (Φ.coreflection i.val z : C) :=
    (R i).coreflection z
  have hXMem (i : b.support) (t : k) : X i t ∈ B := by
    let x := (R i).negativeDirection
    have hVal : Φ.root (R i).oppositeRoot h = -(2 : k) := by
      rw [(R i).oppositeRoot_eq, LinearMap.neg_apply, show Φ.root i.val h = 2 from principalCartanElement_simpleRoot b i]
    have hLie : ⁅(h : S), x⁆ = (-(2 : k)) • x :=
      (lie_eq_smul_of_mem_rootSpace (R i).negative_mem h).trans (congrArg (fun t : k => t • x) hVal)
    have hMat : ⁅Matrix.diagonal (fun i => (w i : k)), ρ x⁆ = ((-2 : ℤ) : k) • ρ x := by
      rw [← hDiag]
      change ⁅ρ (h : S), ρ x⁆ = _
      rw [← LieHom.map_lie, hLie, LieHom.map_smul, Int.cast_neg, Int.cast_ofNat]
    have hU : BlockUnitriangular w (U.val.map (X i t)) := by
      rw [show U.val.map (X i t) = _ from (R i).negative_matrix t]
      exact blockUnitriangular_exponential_of_negativeWeight w (ρ x) (-2) (by decide) hMat t
    exact hU.1
  have hZMem (i : b.support) (t : kˣ) : Z i t ∈ B := by
    change (U.val.map (Z i t)).BlockTriangular w
    intro r s hs
    exact (R i).coroot_diagonal t r s (fun h => hs.ne (congrArg w h.symm))
  have hXFacts (i : b.support) := additivePoint_zero_and_neg (X i) (R i).negative_add
  have hYFacts (i : b.support) := additivePoint_zero_and_neg (Y i) (R i).positive_add
  have hSquare : ∀ p ∈ Set.range n, p * p ∈ B := by
    rintro _ ⟨i, rfl⟩
    exact bruhatSimple_square_of_exchange B (n i) (X i) (Y i) (Z i) (hZMem i)
      ((hXFacts i).2 1) (by simpa only [neg_neg] using (hYFacts i).2 (-1)) rfl (R i).exchange
  have hWhole : Subgroup.closure ((B : Set G) ∪ Set.range n) = ⊤ :=
    subgroup_closure_borel_simple_eq_top c U hΔ hε hGen F b w hDiag π hπ
      (fun i j h => hTorus i j fun e => h (congrArg w e)) xL xR hxL hxR hSpan n hn
  change ∀ p : G, ∃ v ∈ N, ∃ l ∈ B, ∃ r ∈ B, p = l * v * r
  refine fun p => exists_bruhatDoubleCoset_of_generation B N (Set.range n)
    Subgroup.subset_closure hSquare hWhole ?_ p
  rintro _ ⟨i, rfl⟩ v hv l hl r hr
  have hMove (q : G) (hq : q ∈ B) : ∃ p ∈ B, ∃ t, n i * q = p * n i * X i t :=
    exists_move_simpleWeyl_of_upperBorel c U hΔ hε hGen F Subtype.val_injective b w hDiag hCartanDiagonal hCompl
      π hπ hTorus xL xR hxL hxR hSpan i (R i).oppositeRoot (R i).oppositeRoot_eq
      (R i).negativeDirection (R i).negative_mem (R i).negative_ne_zero (X i) (R i).negative_matrix (n i) (hn i) q hq
  have hSigns := bruhatRootConjugate_mem_upperBorel_of_generatedWeyl c U hΔ hε hGen F b w hDiag n hn
    i.val (R i).oppositeRoot (R i).oppositeRoot_eq (R i).negativeDirection (R i).positiveDirection
    (R i).negative_mem (R i).positive_mem (X i) (Y i) (R i).negative_matrix (R i).positive_matrix v hv
  exact bruhatDoubleCoset_mul_simple B (n i) v (X i) (Y i) (Z i) (hXMem i) (hZMem i)
    (hXFacts i).1 hMove (R i).exchange hSigns hl hr

/-- The actual simple Weyl representatives and their literal upper Borel
double cosets cover the affine group. -/
theorem exists_actualBruhatDoubleCoset
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (LieAlgebra.IsKilling.rootSystem C).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (S.incl (principalCartanElement b : S)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (S.incl z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = S.incl d + z)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hTorus : ∀ i j, i ≠ j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    ∃ n : b.support → G,
      (∀ (i : b.support) (z : C), hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen (n i) (S.incl z) =
        S.incl ((LieAlgebra.IsKilling.rootSystem C).coreflection i.val z : C)) ∧
      ∀ p : G, ∃ v ∈ Subgroup.closure (Set.range n), ∃ l ∈ B, ∃ r ∈ B, p = l * v * r := by
  letI : Group G := hopfPointGroup
  let R (i : b.support) := Classical.choice
    (nonempty_actualBruhatRootFamily c U hΔ hε hGen S C hCartanDiagonal i.val)
  let n (i : b.support) := (R i).negativePoint 1 * (R i).positivePoint (-1) * (R i).negativePoint 1
  exact ⟨n, fun i => (R i).coreflection, actualBruhatDoubleCoset_of_rootFamilies c U hΔ hε hGen
    S C b w hDiag hCartanDiagonal hCompl π hπ hTorus xL xR hxL hxR hSpan R⟩

end

end EValuesFactorization
