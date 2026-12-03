import EValuesFactorization.ActualBruhatRootFamily
import EValuesFactorization.ActualWeylRepresentatives
import EValuesFactorization.BlockBorelPoints
import EValuesFactorization.OppositeBlockConjugation
import EValuesFactorization.OppositeCellSpecialization
import EValuesFactorization.RankOneBoundaryCurve
import EValuesFactorization.WeylRootPointTransport
import EValuesFactorization.WeylRootTransport

/-! Weyl descent gives specializations between the actual opposite cells. -/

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

omit [CharZero k] in
private theorem additivePoint_facts {B : Type*} [Group B] (x : k → B)
    (hx : ∀ s t, x (s + t) = x s * x t) : x 0 = 1 ∧ ∀ t, x (-t) = (x t)⁻¹ := by
  have h : x 0 = x 0 * x 0 := by simpa only [zero_add] using hx 0 0
  have h₀ : x 0 = 1 := (mul_left_cancel ((mul_one _).trans h)).symm
  refine ⟨h₀, fun t => ?_⟩
  have he : x (-t) * x t = 1 := by rw [← hx, neg_add_cancel, h₀]
  calc
    x (-t) = x (-t) * (x t * (x t)⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = _ := by rw [← mul_assoc, he, one_mul]

set_option maxHeartbeats 2700000 in
/-- The literal root curve through an adjacent Weyl point lies generically
in the opposite cell of its predecessor. Its unshifted curve has the exact
simple coroot as its Gauss torus factor. -/
theorem exists_actual_oppositeCell_specialization_with_gauss
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (i : b.support) (R : ActualBruhatRootFamily c U hΔ hε hGen F i.val)
    (v : G) (A : C ≃ₗ[k] C) (s : Equiv.Perm C.root)
    (hA : letI : Group G := hopfPointGroup
      ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen v⁻¹ (F z) = F (A z))
    (hs : ∀ (j : C.root) (z : C), (Φ).root (s j) z = (Φ).root j (A.symm z))
    (hPos : (Φ).root (s i.val) ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    let n := R.negativePoint 1 * R.positivePoint (-1) * R.negativePoint 1
    ∃ γ : H →ₐ[k] k[X], (Polynomial.aeval (0 : k)).comp γ = 1 ∧
      (∀ t : k, t ≠ 0 → ∃ l ∈ B', ∃ r ∈ B, n * ((Polynomial.aeval t).comp γ) * v = l * v * r) ∧
      (∀ t : kˣ, ∃ l r : G,
        BlockUnitriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) (U.val.map l) ∧
        BlockUnitriangular w (U.val.map r) ∧
        n * ((Polynomial.aeval (t : k)).comp γ) = l * R.corootPoint t * r) := by
  letI : Group G := hopfPointGroup
  let wL : ι → ℤᵒᵈ := OrderDual.toDual ∘ w
  let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
  let B' : Subgroup G := blockTriangularPoints (k := k) wL U hΔ hε
  let x := R.negativePoint
  let y := R.positivePoint
  let z := R.corootPoint
  let n := x 1 * y (-1) * x 1
  let W := (Φ).reflection_perm i.val
  let D := (Φ).coreflection i.val
  let ρ := (hopfLieMatrixHom U.val hΔ).comp F
  let J := R.negativeDirection
  let r := R.oppositeRoot
  let E : Set C.root := {r}
  have hAct : ∀ a : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n (F a) = F (D a) :=
    R.coreflection
  have hW : (Φ).root (W r) = (Φ).root i.val := by
    change (Φ).root ((Φ).reflection_perm i.val r) = _
    rw [(Φ).root_reflection_perm, show (Φ).root r = - (Φ).root i.val from R.oppositeRoot_eq,
      map_neg, (Φ).reflection_apply_self, neg_neg]
  have hS : -(Φ).root (s r) = (Φ).root (s i.val) := by
    ext t
    rw [LinearMap.neg_apply, hs, hs, show (Φ).root r = - (Φ).root i.val from R.oppositeRoot_eq,
      LinearMap.neg_apply, neg_neg]
  have hNZ : ∃ a : C, (Φ).root r a ≠ 0 := by
    by_contra h
    push_neg at h
    exact (Φ).ne_zero r (LinearMap.ext h)
  obtain ⟨a, ha⟩ := hNZ
  have hNil : IsNilpotent (ρ J) := by
    apply isNilpotent_of_lie_eq_smul_ne_zero (ρ (a : L)) (ρ J) ((Φ).root r a) ha
    have hLie : ⁅(a : L), J⁆ = (Φ).root r a • J := lie_eq_smul_of_mem_rootSpace R.negative_mem a
    rw [← LieHom.map_lie, hLie, LieHom.map_smul]
  have hVec (t : k) : t • J ∈ ⨆ j : E, rootVectorSpace j.val :=
    le_iSup (fun j : E => rootVectorSpace j.val) ⟨r, Set.mem_singleton r⟩
      ((rootVectorSpace r).smul_mem t R.negative_mem)
  have hNil' (t : k) : IsNilpotent (hopfLieMatrix U.val (F (t • J))) := by
    change IsNilpotent (ρ (t • J))
    rw [LieHom.map_smul]
    exact hNil.smul t
  have hExp (t : k) : U.val.map (x t) = IsNilpotent.exp (hopfLieMatrix U.val (F (t • J))) := by
    change U.val.map (x t) = IsNilpotent.exp (ρ (t • J))
    rw [LieHom.map_smul]
    exact R.negative_matrix t
  have hLower (t : k) : BlockUnitriangular wL (U.val.map (n * x t * n⁻¹)) := by
    have hRoots : ∀ j ∈ E, (Φ).root (W j) ∈ AddSubmonoid.closure ((Φ).root '' b.support) := by
      intro j hj
      rw [Set.mem_singleton_iff.mp hj, hW]
      exact AddSubmonoid.subset_closure ⟨i.val, i.prop, rfl⟩
    have hStrict := principalLowerMatrix_of_positiveWeylImages c U hΔ hε hGen F b w hDiag
      n D hAct W (root_coreflection_apply i.val) E hRoots (t • J) (hVec t)
    exact blockUnitriangular_conjugate_of_exponentialPoint c U hΔ hε hGen n (x t) (F (t • J))
      (hNil' t) (hExp t) wL hStrict
  have hUpper (t : k) : v⁻¹ * x t * v ∈ B := by
    have hRoots : ∀ j ∈ E, -(Φ).root (s j) ∈ AddSubmonoid.closure ((Φ).root '' b.support) := by
      intro j hj
      rwa [Set.mem_singleton_iff.mp hj, hS]
    have hStrict := principalUpperMatrix_of_negativeWeylImages c U hΔ hε hGen F b w hDiag
      v⁻¹ A hA s hs E hRoots (t • J) (hVec t)
    have hPt := blockUnitriangular_conjugate_of_exponentialPoint c U hΔ hε hGen v⁻¹ (x t) (F (t • J))
      (hNil' t) (hExp t) w hStrict
    exact (by simpa only [inv_inv] using hPt : BlockUnitriangular w (U.val.map (v⁻¹ * x t * v))).1
  have hZMem (t : kˣ) : z t ∈ B' := by
    change (U.val.map (z t)).BlockTriangular wL
    intro j l hjl
    exact R.coroot_diagonal t j l (fun he => hjl.ne (congrArg wL he.symm))
  have hSquareEq : n * n = (z (-1))⁻¹ :=
    bruhatSimple_square_eq_coroot_inv n x y z ((additivePoint_facts x R.negative_add).2 1)
      (by simpa only [neg_neg] using (additivePoint_facts y R.positive_add).2 (-1)) rfl R.exchange
  obtain ⟨u, hu, huz⟩ := R.coroot_weight
  let h := -(Φ).coroot i.val
  have hFlip : hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n (F h) = -F h := by
    rw [hAct]
    have hD : D h = -h := by
      change (Φ).coreflection i.val (-(Φ).coroot i.val) = -(-(Φ).coroot i.val)
      rw [map_neg, (Φ).coreflection_apply_self]
    rw [hD]
    exact LieHom.map_neg F (h : L)
  let π := hopfPointMatrix (A := k) U hΔ hε
  have hMul (p q : G) : U.val.map (p * q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul π p q)
  have hZConj (t : kˣ) : n * z t * n⁻¹ = z t⁻¹ := by
    have hEq : n * z t = z t⁻¹ * n := by
      apply AlgHom.ext_of_adjoin_eq_top hGen
      rintro _ ⟨⟨j, l⟩, rfl⟩
      have hMat : U.val.map (n * z t) = U.val.map (z t⁻¹ * n) := by
        rw [hMul n (z t), hMul (z t⁻¹) n, show U.val.map (z t) = integralWeightDiagonal u t from huz t,
          show U.val.map (z t⁻¹) = integralWeightDiagonal u t⁻¹ from huz t⁻¹]
        exact mul_integralWeightDiagonal_of_cartan_flip u (π n).val t
          (pointMatrix_mul_of_actualCartanFlip c U hΔ hε hGen n (F h) u hu hFlip)
      exact congrArg (fun M : Matrix ι ι k => M j l) hMat
    rw [hEq, mul_assoc, mul_inv_cancel, mul_one]
  let Z : kˣ →* G :=
    { toFun := z
      map_one' := by
        apply AlgHom.ext_of_adjoin_eq_top hGen
        rintro _ ⟨⟨j, l⟩, rfl⟩
        have hMat : U.val.map (z 1) = U.val.map (1 : G) := by
          rw [show U.val.map (z 1) = _ from huz 1, integralWeightDiagonal_one]
          exact (congrArg Units.val (map_one π)).symm
        exact congrArg (fun M : Matrix ι ι k => M j l) hMat
      map_mul' := fun p q => by
        apply AlgHom.ext_of_adjoin_eq_top hGen
        rintro _ ⟨⟨j, l⟩, rfl⟩
        have hMat : U.val.map (z (p * q)) = U.val.map (z p * z q) := by
          rw [hMul, show U.val.map (z (p * q)) = _ from huz (p * q),
            show U.val.map (z p) = _ from huz p, show U.val.map (z q) = _ from huz q,
            integralWeightDiagonal_mul]
        exact congrArg (fun M : Matrix ι ι k => M j l) hMat }
  have hX (t : k) : BlockUnitriangular w (U.val.map (x t)) := by
    let c₀ := principalCartanElement b
    have hValue : (Φ).root r c₀ = -(2 : k) := by
      rw [show (Φ).root r = - (Φ).root i.val from R.oppositeRoot_eq, LinearMap.neg_apply,
        show (Φ).root i.val c₀ = 2 from principalCartanElement_simpleRoot b i]
    have hLie : ⁅(c₀ : L), J⁆ = (-(2 : k)) • J :=
      (lie_eq_smul_of_mem_rootSpace R.negative_mem c₀).trans (congrArg (fun t : k => t • J) hValue)
    have hMat : ⁅Matrix.diagonal (fun j => (w j : k)), ρ J⁆ = ((-2 : ℤ) : k) • ρ J := by
      rw [← hDiag]
      change ⁅ρ (c₀ : L), ρ J⁆ = _
      rw [← LieHom.map_lie, hLie, LieHom.map_smul, Int.cast_neg, Int.cast_ofNat]
    rw [show U.val.map (x t) = _ from R.negative_matrix t]
    exact blockUnitriangular_exponential_of_negativeWeight w (ρ J) (-2) (by decide) hMat t
  obtain ⟨γ, hγ⟩ := R.positive_polynomial
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [← hγ]
    exact (additivePoint_facts y R.positive_add).1
  · change ∀ t : k, t ≠ 0 → ∃ l ∈ B', ∃ r ∈ B, n * ((Polynomial.aeval t).comp γ) * v = l * v * r
    intro t ht
    rw [← hγ t]
    exact exists_oppositeCell_factorization_rankOne_curve B' B n v x y z
      (by rw [hSquareEq]; exact B'.inv_mem (hZMem (-1))) (fun t => (hLower t).1)
      (fun t => by rw [hZConj]; exact hZMem t⁻¹) hUpper R.exchange t ht
  · intro t
    refine ⟨n * x (↑t⁻¹) * n⁻¹, x (↑t⁻¹), hLower _, hX _, ?_⟩
    rw [← hγ (t : k)]
    exact rankOneBoundaryCurve_gaussFactorization n x y Z hSquareEq hZConj R.exchange t

/-- Polynomial specialization between two actual opposite Borel cells. -/
theorem exists_actual_oppositeCell_specialization
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (i : b.support) (R : ActualBruhatRootFamily c U hΔ hε hGen F i.val)
    (v : G) (A : C ≃ₗ[k] C) (s : Equiv.Perm C.root)
    (hA : letI : Group G := hopfPointGroup
      ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen v⁻¹ (F z) = F (A z))
    (hs : ∀ (j : C.root) (z : C), (Φ).root (s j) z = (Φ).root j (A.symm z))
    (hPos : (Φ).root (s i.val) ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) U hΔ hε
    let n := R.negativePoint 1 * R.positivePoint (-1) * R.negativePoint 1
    ∃ γ : H →ₐ[k] k[X], (Polynomial.aeval (0 : k)).comp γ = 1 ∧
      ∀ t : k, t ≠ 0 → ∃ l ∈ B', ∃ r ∈ B, n * ((Polynomial.aeval t).comp γ) * v = l * v * r := by
  obtain ⟨γ, h₀, h, _⟩ := exists_actual_oppositeCell_specialization_with_gauss
    c U hΔ hε hGen F b w hDiag i R v A s hA hs hPos
  exact ⟨γ, h₀, h⟩

end

end EValuesFactorization
