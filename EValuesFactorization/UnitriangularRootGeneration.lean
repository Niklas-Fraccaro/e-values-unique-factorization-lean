import EValuesFactorization.BlockUnitriangularCoordinates
import EValuesFactorization.BlockUnitriangularLie
import EValuesFactorization.SpanningCurveGeneration
import WideE.HopfPolynomialTangent
import WideE.LieMatrixCentralizer

/-! The strict weighted directions generate the actual closed unipotent subgroup. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial TensorProduct

universe u

variable {k H Q : Type u} {ι β σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Q] [HopfAlgebra k Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype σ] [Fintype τ]
  (w : ι → β) (M : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
  (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M.val ij.1 ij.2) = ⊤)

local notation "I" => blockUnitriangularIdeal w M.val
local notation "U" => H ⧸ I
local notation "hI" => blockUnitriangularIdeal_isHopf w M hΔ hε
local notation "g" => HopfLieVector k H k

include hGen in
set_option maxHeartbeats 1500000 in
/-- The given upper tangent directions already span the Lie algebra of their
closed subgroup, and their polynomial root families generate all its points. -/
theorem exists_polynomialRootGenerators_of_spanning_blocks
    (π : H →ₐc[k] Q)
    (hDiag : ∀ i j, w i ≠ w j → π (M.val i j) = 0)
    (xL : σ → g) (xR : τ → g)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix M.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix M.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r) :
    letI : HopfAlgebra k U := (hI).quotientHopf
    letI : Group (U →ₐ[k] k) := hopfPointGroup (k := k) (H := U) (A := k)
    ∃ γ : τ → (U →ₐ[k] k[X]),
      ∀ S : Subgroup (U →ₐ[k] k), (∀ i t, (Polynomial.aeval t).comp (γ i) ∈ S) → S = ⊤ := by
  classical
  letI : HopfAlgebra k U := (hI).quotientHopf
  letI : Group (U →ₐ[k] k) := hopfPointGroup (k := k) (H := U) (A := k)
  let q : H →ₐc[k] U := (hI).quotientBialgHom
  let t := hopfLiePullback (A := k) (q : H →ₐ[k] U) (BialgHomClass.counitAlgHom_comp q)
  have htInj : Injective t := hopfLiePullback_injective (A := k) (q : H →ₐ[k] U)
    (BialgHomClass.counitAlgHom_comp q) Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType k U := Algebra.FiniteType.of_surjective inferInstance
    (q : H →ₐ[k] U) Ideal.Quotient.mk_surjective
  obtain ⟨e, he⟩ := exists_equivFin_of_weights w
  obtain ⟨_, ⟨c⟩⟩ := blockUnitriangularQuotient_polynomial w M hΔ hε hGen e he
  letI : IsDomain U := Equiv.isDomain c.symm.toRingEquiv
  choose y hy using fun r => exists_blockUnitriangularLieLift w M hΔ hε (xR r) (hxR r)
  have hyEq (r : τ) : t (y r) = xR r := hy r
  have hStrict (z : HopfLieVector k U k) (i j : ι) (hij : ¬w i < w j) :
      hopfCotangentMatrix M.val (t z) i j = 0 := by
    have hq : q (M.val i j) = (1 : Matrix ι ι U) i j :=
      (blockUnitriangular_iff_eq_one_on_nonstrict w _).mp
        (blockUnitriangular_quotientMatrix (k := k) w M) i j hij
    change (t z) (hopfCotangentProjection k H (M.val i j)) = 0
    rw [show t z (hopfCotangentProjection k H (M.val i j)) =
      z (hopfCotangentProjection k U (q (M.val i j))) from hopfLiePullback_projection _ _ _ _,
      hq, Matrix.one_apply]
    split_ifs <;> simp only [hopfCotangentProjection_one, map_zero]
  have hSpanU : Surjective fun u : τ → k => ∑ i, u i • y i := by
    intro z
    obtain ⟨⟨v, l, r⟩, hv⟩ := hSpan (t z)
    refine ⟨r, htInj ?_⟩
    simp only [map_sum, map_smul, hyEq]
    apply hopfCotangentMatrix_injective M.val hGen
    apply Matrix.ext
    intro i j
    by_cases hij : w i < w j
    · rw [← hv]
      have hD₀ : hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) v
          (hopfCotangentProjection k H (M.val i j)) = 0 := by
        rw [hopfLiePullback_projection, show (π : H →ₐ[k] Q) (M.val i j) = 0 from hDiag i j hij.ne,
          map_zero, map_zero]
      have hL₀ : (∑ r, l r • xL r) (hopfCotangentProjection k H (M.val i j)) = 0 := by
        rw [LinearMap.sum_apply]
        apply Finset.sum_eq_zero
        intro i₀ _
        change l i₀ • hopfCotangentMatrix M.val (xL i₀) i j = 0
        rw [hxL i₀ i j (not_lt_of_ge hij.le), smul_zero]
      simp only [hopfCotangentMatrix, Matrix.of_apply, LinearMap.add_apply, hL₀, hD₀, add_zero, zero_add]
    · rw [hStrict z i j hij]
      simp only [hopfCotangentMatrix, Matrix.of_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      apply Finset.sum_eq_zero
      intro i₀ _
      change r i₀ • hopfCotangentMatrix M.val (xR i₀) i j = 0
      rw [hxR i₀ i j hij, smul_zero]
  choose v hv hv₀ hvD using fun r => exists_hopfPolynomialPoint_of_strictBlocks w M hΔ hε hGen (xR r) (hxR r)
  let γ (r : τ) := blockUnitriangularPointLift w M.val (v r) (hv r)
  have hZero (r : τ) : (Polynomial.aeval (0 : k)).comp (γ r) = Bialgebra.counitAlgHom k U := by
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change ((Polynomial.aeval (0 : k)).comp (v r)) a = Bialgebra.counitAlgHom k U (q a)
    rw [hv₀]
    exact (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp q) a).symm
  have hDer (r : τ) (b : U) : Polynomial.aeval (0 : k) ((γ r b).derivative) =
      y r (hopfCotangentProjection k U b) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Polynomial.aeval (0 : k) ((v r a).derivative) =
      y r (hopfCotangentProjection k U (q a))
    calc
      _ = xR r (hopfCotangentProjection k H a) := hvD r a
      _ = t (y r) (hopfCotangentProjection k H a) := congrArg
        (fun z : g => z (hopfCotangentProjection k H a)) (hyEq r).symm
      _ = _ := hopfLiePullback_projection _ _ _ _
  exact ⟨γ, subgroup_eq_top_of_spanning_polynomial_tangents γ y hZero hDer hSpanU⟩

end

end EValuesFactorization
