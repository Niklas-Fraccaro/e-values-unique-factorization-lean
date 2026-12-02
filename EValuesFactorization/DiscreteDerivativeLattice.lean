import EValuesFactorization.DerivativeLatticeSpan
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The derivative generation bound for a finite free lattice over a local ring. -/

noncomputable section

namespace EValuesFactorization

open IsLocalRing

variable {R M ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Fintype ι]

private def latticeReduction (b : Basis ι R M) :
    M →ₛₗ[residue R] (ι → ResidueField R) where
  toFun x i := residue R (b.repr x i)
  map_add' x y := by
    funext i
    simp
  map_smul' a x := by
    funext i
    simp [Finsupp.smul_apply, smul_eq_mul]

private theorem latticeReduction_surjective (b : Basis ι R M) :
    Function.Surjective (latticeReduction b) := by
  intro y
  choose x hx using fun i => residue_surjective (y i)
  refine ⟨∑ i, x i • b i, ?_⟩
  funext i
  change residue R (b.repr (∑ j, x j • b j) i) = y i
  rw [b.repr_sum_self]
  exact hx i

private theorem latticeReduction_ker (b : Basis ι R M) :
    LinearMap.ker (latticeReduction b) = maximalIdeal R • (⊤ : Submodule R M) := by
  apply le_antisymm
  · intro x hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    exact (residue_eq_zero_iff _).mp (congrFun (LinearMap.mem_ker.mp hx) i)
  · apply Submodule.smul_le.mpr
    intro a ha x _
    apply LinearMap.mem_ker.mpr
    rw [map_smulₛₗ, (residue_eq_zero_iff _).mpr ha, zero_smul]

/-- In a finite free lattice with a derivative preserving its maximal-ideal
multiple, an exhaustive derivative span reaches the entire lattice by rank
minus one additions of derivatives. -/
theorem iteratedDerivativeSpan_eq_top_of_localBasis [Nonempty ι]
    (b : Basis ι R M) (D : M →+ M) (S : Submodule R M)
    (hStable : ∀ x ∈ maximalIdeal R • (⊤ : Submodule R M),
      D x ∈ maximalIdeal R • (⊤ : Submodule R M))
    (hExhaustive : ∀ x : M, ∃ n, x ∈ iteratedDerivativeSpan D S n) :
    iteratedDerivativeSpan D S (Fintype.card ι - 1) = ⊤ := by
  letI : Module.Finite R M := Module.Finite.of_basis b
  let q := latticeReduction b
  have hq := latticeReduction_surjective b
  have hKer := latticeReduction_ker b
  let Dbar (y : ι → ResidueField R) := q (D (Function.surjInv hq y))
  have hComm (x : M) : q (D x) = Dbar (q x) := by
    let z := Function.surjInv hq (q x)
    have hz : q z = q x := Function.surjInv_eq hq _
    have hxz : x - z ∈ LinearMap.ker q :=
      LinearMap.mem_ker.mpr (by rw [map_sub, hz, sub_self])
    have hDxz : D (x - z) ∈ LinearMap.ker q := by
      rw [hKer] at hxz ⊢
      exact hStable _ hxz
    have hEq := LinearMap.mem_ker.mp hDxz
    rw [map_sub, map_sub, sub_eq_zero] at hEq
    exact hEq
  have hZero : Dbar 0 = 0 := by
    simpa only [map_zero] using (hComm 0).symm
  letI : RingHomSurjective (residue R) := ⟨residue_surjective⟩
  have hStart : S.map q ≠ ⊥ := by
    intro hBot
    have hAll (n : ℕ) : iteratedDerivativeSpan Dbar (S.map q) n = ⊥ := by
      induction n with
      | zero => exact hBot
      | succ n ih =>
        rw [iteratedDerivativeSpan, derivativeSpanStep, ih, bot_sup_eq]
        apply Submodule.span_eq_bot.mpr
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y = 0 := by simpa only [Submodule.mem_bot] using hy
        simpa only [hy'] using hZero
    obtain ⟨x, hx⟩ := hq (1 : ι → ResidueField R)
    obtain ⟨n, hn⟩ := hExhaustive x
    have hMem : (1 : ι → ResidueField R) ∈ iteratedDerivativeSpan Dbar (S.map q) n := by
      rw [← map_iteratedDerivativeSpan q D Dbar hComm]
      exact ⟨x, hn, hx⟩
    rw [hAll, Submodule.mem_bot] at hMem
    exact one_ne_zero hMem
  have hJac : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  simpa only [Module.finrank_fintype_fun_eq_card] using
    iteratedDerivativeSpan_eq_top_of_residue q hq (maximalIdeal R) hJac hKer.le
      D Dbar hComm S hStart hExhaustive

end EValuesFactorization
