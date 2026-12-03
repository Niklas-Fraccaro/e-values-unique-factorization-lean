import EValuesFactorization.ActualUpperSimpleRootFactorization
import EValuesFactorization.ActualWeylRepresentatives
import EValuesFactorization.BlockBorelPoints
import EValuesFactorization.SimpleReflectionPositive
import EValuesFactorization.WeylCartanCentralizer
import EValuesFactorization.WeylRootPointTransport
import EValuesFactorization.WeylRootTransport

/-! The simple-root factor is the only factor that cannot pass the Weyl representative inside the Borel. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

variable {k H Q : Type u} {L ι η σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype σ] [Fintype τ]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 3200000 in
/-- For the actual Borel, moving a Borel point past a simple representative
leaves only the one-parameter factor of the reflected root on its right. -/
theorem exists_move_simpleWeyl_of_upperBorel
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (hF : Injective F) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCartanDiagonal : ∀ z : C, ∃ d : ι → k, hopfLieMatrix U.val (F z) = Matrix.diagonal d)
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hTorus : ∀ i j, i ≠ j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (i : b.support) (r : C.root) (hr : (Φ).root r = -(Φ).root i.val)
    (x : L) (hx : x ∈ rootVectorSpace r) (hx₀ : x ≠ 0)
    (y : k → G) (hy : ∀ t, U.val.map (y t) = IsNilpotent.exp (t • hopfLieMatrix U.val (F x)))
    (n : G) (hn : ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n (F z) =
      F ((Φ).coreflection i.val z : C))
    (q : G) (hq : q ∈ blockTriangularPoints w U hΔ hε) :
    letI : Group G := hopfPointGroup
    ∃ p ∈ blockTriangularPoints w U hΔ hε, ∃ t : k, n * q = p * n * y t := by
  letI : Group G := hopfPointGroup
  letI : NoZeroSMulDivisors ℤ C := NoZeroSMulDivisors.int_of_charZero k C
  letI : NoZeroSMulDivisors ℤ (C →ₗ[k] k) := NoZeroSMulDivisors.int_of_charZero k _
  let B := blockTriangularPoints w U hΔ hε
  let A := (Φ).coreflection i.val
  let s := (Φ).reflection_perm i.val
  have hrNeg : -(Φ).root r ∈ AddSubmonoid.closure ((Φ).root '' b.support) := by
    rw [hr, neg_neg]
    exact AddSubmonoid.subset_closure ⟨i.val, i.prop, rfl⟩
  have hrHeight : (Φ).root r (principalCartanElement b) = -(2 : k) := by
    rw [hr, LinearMap.neg_apply, principalCartanElement_simpleRoot b i]
  obtain ⟨d, u, hFactor⟩ := exists_blockBorel_factorization w U hΔ hε hGen π hπ
    (fun i j h => hTorus i j fun e => h (congrArg w e)) xL xR hxL hxR hSpan q hq
  let D := d.comp (π : H →ₐ[k] Q)
  let U₀ := u.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val))
  have hU₀ : BlockUnitriangular w (U.val.map U₀) :=
    (blockUnitriangular_quotientMatrix (k := k) w U).map u.toRingHom
  obtain ⟨a, t, v, hv, hNil, ha, hU⟩ := exists_actualUpperSimpleRootFactorization U hΔ hε hGen F hF
    b w hDiag hCompl r hrHeight hrNeg x hx hx₀ y hy U₀ hU₀
  let S := {j : C.root | j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)}
  have hSigns (j : C.root) (hj : j ∈ S) :
      -(Φ).root (s j) ∈ AddSubmonoid.closure ((Φ).root '' b.support) := by
    change -(Φ).root ((Φ).reflection_perm i.val j) ∈ _
    rw [(Φ).root_reflection_perm]
    exact simpleReflection_neg_mem_positive b i j (fun h => hj.1 ((Φ).root.injective (h.trans hr.symm))) hj.2
  have hStrict := principalUpperMatrix_of_negativeWeylImages c U hΔ hε hGen F b w hDiag n A hn s
    (root_coreflection_apply i.val) S hSigns v hv
  have hAconj : n * a * n⁻¹ ∈ B := (blockUnitriangular_conjugate_of_exponentialPoint c U hΔ hε hGen
    n a (F v) hNil ha w hStrict).1
  have hDMat : U.val.map D = Matrix.diagonal (fun i => D (U.val i i)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst j
      rfl
    · change d (π (U.val i j)) = 0
      rw [hTorus i j h, map_zero]
  have hDCom (z : C) : Commute (U.val.map D) (hopfLieMatrix U.val (F z)) := by
    obtain ⟨e, he⟩ := hCartanDiagonal z
    change U.val.map D * _ = _ * U.val.map D
    rw [hDMat, he, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  have hDconj : n * D * n⁻¹ ∈ B := by
    change (U.val.map (n * D * n⁻¹)).BlockTriangular w
    intro i j hij
    exact cartanCentralizer_conjugate_blockDiagonal c U hΔ hε hGen F C (principalCartanElement b) w hDiag
      n D A hn hDCom i j (ne_of_gt hij)
  have hqEq : q = D * U₀ := hFactor
  refine ⟨(n * D * n⁻¹) * (n * a * n⁻¹), B.mul_mem hDconj hAconj, t, ?_⟩
  rw [hqEq, hU]
  group

end

end EValuesFactorization
