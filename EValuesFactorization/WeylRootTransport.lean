import EValuesFactorization.EquivariantRootExponential
import EValuesFactorization.PrincipalRootHeights
import EValuesFactorization.RankOneDiagonal
import WideE.BlockExponential

/-! Weyl transport of a root span gives the expected strict matrix blocks. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix Polynomial TensorProduct

variable {k H L ι η : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H

set_option maxHeartbeats 1500000 in
/-- The adjoint action of a Weyl representative takes the span of roots with
positive transported weight into the strict lower blocks. -/
theorem strictLowerMatrix_of_positiveWeylWeights
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (h : C) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F h) = Matrix.diagonal (fun i => (w i : k)))
    (p : H →ₐ[k] k) (A : C ≃ₗ[k] C)
    (hCartan : ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F z) = F (A z))
    (s : Equiv.Perm C.root) (hRoots : ∀ (i : C.root) (z : C), (Φ).root (s i) z = (Φ).root i (A.symm z))
    (S : Set C.root) (hPositive : ∀ i ∈ S, ∃ n : ℕ, 0 < n ∧ (Φ).root (s i) h = 2 * (n : k))
    (x : L) (hx : x ∈ ⨆ i : S, (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule) :
    ∀ i j, ¬w j < w i →
      hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F x)) i j = 0 := by
  classical
  let Adj := hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p
  let T := hopfLieMatrixHom U.val hΔ
  let φ := T.toLinearMap.comp (Adj.toLinearEquiv.toLinearMap.comp F.toLinearMap)
  change ∀ i j, ¬w j < w i → φ x i j = 0
  refine Submodule.iSup_induction
    (motive := fun v => ∀ i j, ¬w j < w i → φ v i j = 0)
    (fun i : S => (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule) hx ?_ ?_ ?_
  · intro r v hv i j hij
    have hPull : Adj (F (A.symm h)) = F h := (hCartan (A.symm h)).trans (by rw [A.apply_symm_apply])
    have hRootV : ⁅(A.symm h : L), v⁆ = (Φ).root r.val (A.symm h) • v :=
      lie_eq_smul_of_mem_rootSpace hv (A.symm h)
    have hWeight : ⁅F h, Adj (F v)⁆ = (Φ).root (s r.val) h • Adj (F v) := by
      calc
        _ = ⁅Adj (F (A.symm h)), Adj (F v)⁆ := by rw [hPull]
        _ = Adj (F ⁅(A.symm h : L), v⁆) := by rw [LieHom.map_lie, Adj.map_lie]
        _ = _ := by
          rw [hRootV, LieHom.map_smul, hRoots]
          exact Adj.toLinearEquiv.map_smul _ _
    obtain ⟨n, hn, hValue⟩ := hPositive r.val r.prop
    have hMat : ⁅Matrix.diagonal (fun i => (w i : k)), φ v⁆ = ((2 * (n : ℤ) : ℤ) : k) • φ v := by
      have hDiag' : T (F h) = Matrix.diagonal (fun i => (w i : k)) := hDiag
      rw [← hDiag']
      change ⁅T (F h), T (Adj (F v))⁆ = _ • T (Adj (F v))
      rw [← LieHom.map_lie, hWeight, LieHom.map_smul, show (Φ).root (s r.val) h = 2 * (n : k) from hValue]
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    by_contra hv₀
    have hd := weightDifference_of_diagonalBracket_entry_ne_zero w (φ v) (2 * (n : ℤ)) hMat i j hv₀
    omega
  · intro i j _
    rw [map_zero, Matrix.zero_apply]
  · intro v u hv hu i j hij
    rw [map_add, Matrix.add_apply, hv i j hij, hu i j hij, add_zero]

/-- Positive-root images have strict lower support in the principal weight order. -/
theorem principalLowerMatrix_of_positiveWeylImages
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (p : H →ₐ[k] k) (A : C ≃ₗ[k] C)
    (hCartan : ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F z) = F (A z))
    (s : Equiv.Perm C.root) (hRoots : ∀ (i : C.root) (z : C), (Φ).root (s i) z = (Φ).root i (A.symm z))
    (S : Set C.root) (hPositive : ∀ i ∈ S, (Φ).root (s i) ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (x : L) (hx : x ∈ ⨆ i : S, (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule) :
    ∀ i j, ¬w j < w i →
      hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F x)) i j = 0 :=
  strictLowerMatrix_of_positiveWeylWeights c U hΔ hε hGen F (principalCartanElement b) w hDiag p A hCartan s hRoots S
    (fun i hi => exists_positivePrincipalHeight b (s i) (hPositive i hi)) x hx

/-- Negative-root images have strict upper support in the principal weight order. -/
theorem principalUpperMatrix_of_negativeWeylImages
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (p : H →ₐ[k] k) (A : C ≃ₗ[k] C)
    (hCartan : ∀ z : C, hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F z) = F (A z))
    (s : Equiv.Perm C.root) (hRoots : ∀ (i : C.root) (z : C), (Φ).root (s i) z = (Φ).root i (A.symm z))
    (S : Set C.root) (hNegative : ∀ i ∈ S, -(Φ).root (s i) ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (x : L) (hx : x ∈ ⨆ i : S, (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule) :
    ∀ i j, ¬w i < w j →
      hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen p (F x)) i j = 0 := by
  let T := hopfLieMatrixHom U.val hΔ
  let h := principalCartanElement b
  have hNegDiag : (T.comp F) (-(h : L)) = Matrix.diagonal (fun i => ((-(w i) : ℤ) : k)) := by
    rw [LieHom.map_neg, show (T.comp F) (h : L) = _ from hDiag]
    ext i j
    simp only [Matrix.neg_apply, Matrix.diagonal_apply, Int.cast_neg]
    split_ifs <;> simp
  have hWeights : ∀ i ∈ S, ∃ n : ℕ, 0 < n ∧ (Φ).root (s i) (-h) = 2 * (n : k) := by
    intro i hi
    obtain ⟨n, hn, hEq⟩ := exists_negativePrincipalHeight b (s i) (hNegative i hi)
    exact ⟨n, hn, by rw [map_neg, show (Φ).root (s i) h = _ from hEq, neg_neg]⟩
  have hStrict := strictLowerMatrix_of_positiveWeylWeights c U hΔ hε hGen F (-h) (fun i => -w i)
    hNegDiag p A hCartan s hRoots S hWeights x hx
  intro i j hij
  exact hStrict i j (fun ht => hij (neg_lt_neg_iff.mp ht))

end

end EValuesFactorization
