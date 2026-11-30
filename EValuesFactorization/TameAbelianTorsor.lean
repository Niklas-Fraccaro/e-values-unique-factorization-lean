import EValuesFactorization.SplitHopfTorsorCanonical
import EValuesFactorization.FiniteProductTorsorChart
import EValuesFactorization.KummerTorsorProduct

/-! A tame section for an affine torsor with a split cyclic presentation of its group. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization.TateDisk

open NNReal Polynomial WideE

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

set_option synthInstance.maxHeartbeats 90000 in
/-- A split product of cyclic groups is trivialized by the common tame
power cover. The cyclic factor torsors are constructed from the given torsor. -/
theorem exists_section_under_powerCover_of_split_cyclic_group
    (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    {ι H S : Type*} [Fintype ι] [CommRing S] [CommRing H] [Algebra K L₀[X]]
    [Algebra K S] [Algebra L₀[X] S] [IsScalarTower K L₀[X] S] [HopfAlgebra K H]
    (T : AffineHopfTorsor K L₀[X] S H) (n : ι → ℕ)
    (j : ∀ i, MuCoordinateAlgebra K (n i) →ₐc[K] H)
    (p₀ : ∀ i, H →ₐc[K] MuCoordinateAlgebra K (n i))
    (hSplit : ∀ i, Function.LeftInverse (p₀ i) (j i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (j i : MuCoordinateAlgebra K (n i) →ₐ[K] H))))
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m) :
    ∃ s : S →+* L₁[X], s.comp (algebraMap L₀[X] S) =
      Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) := by
  let C := fun i => ↥(splitHopfFactorAlgebra T (j i) (p₀ i))
  let Tᵢ : ∀ i, AffineHopfTorsor K L₀[X] (C i) (MuCoordinateAlgebra K (n i)) :=
    fun i => splitHopfFactorTorsor T (j i) (p₀ i) (hSplit i)
  let inc : ∀ i, C i →ₐ[L₀[X]] S :=
    fun i => (splitHopfFactorAlgebra T (j i) (p₀ i)).val
  obtain ⟨e, _⟩ := affineTorsor_finiteProduct_tensor_equiv T Tᵢ inc
    (fun i => (j i : MuCoordinateAlgebra K (n i) →ₐ[K] H)) hGroup
    (fun i x => splitHopfFactorTorsor_compatible T (j i) (p₀ i) (hSplit i) x)
  exact exists_muTorsorProduct_section_under_powerCover L₀ L₁ C Tᵢ e hm htame hn

end EValuesFactorization.TateDisk
