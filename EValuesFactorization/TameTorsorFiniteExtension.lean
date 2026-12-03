import EValuesFactorization.TameLaurentFiniteExtension
import EValuesFactorization.TameAbelianTorsor

/-! A split diagonalizable torsor acquires an analytic section over a finite
extension of the original complete coefficient field. -/

noncomputable section

open Polynomial
open scoped NNReal TensorProduct

namespace EValuesFactorization.TateDisk

open WideE

universe u

variable {k : Type*} {K : Type u} [Field k] [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {p : ℕ} [Fact p.Prime]
  {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  (A₀ : Type*) [CommRing A₀] [Algebra (TateDisk K (r ^ m)) A₀]
  [IsLocalization.Away (coordinate (K := K) (r ^ m)) A₀] [Algebra k A₀[X]]

set_option maxHeartbeats 850000 in
/-- The same chosen coefficient field provides sections of all cyclic factors. -/
theorem exists_muTorsorProduct_section_over_rootField
    {S ι : Type*} [CommRing S] [Algebra A₀[X] S] [Fintype ι]
    (C : ι → Type*) [∀ i, CommRing (C i)] [∀ i, Algebra k (C i)] [∀ i, Algebra A₀[X] (C i)]
    [∀ i, IsScalarTower k A₀[X] (C i)] {n : ι → ℕ}
    (T : ∀ i, AffineHopfTorsor k A₀[X] (C i) (MuCoordinateAlgebra k (n i)))
    (e : (⨂[A₀[X]] i, C i) ≃ₐ[A₀[X]] S)
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m)
    (takeRoots : (c : ι → K) → TameScalarRootField K p c m) :
    ∃ c : ι → K,
      let R := takeRoots c
      let L := R.Coeff
      letI : NontriviallyNormedField L := R.normedField
      letI : NormedAlgebra K L := R.normedAlgebra
      letI : IsUltrametricDist L := R.ultrametric
      let A₁ := Localization.Away (coordinate (K := L) r)
      ∃ s : S →+* A₁[X], s.comp (algebraMap A₀[X] S) =
        Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) := by
  letI := isDomain_laurent (K := K) (r := r ^ m) A₀
  letI := uniqueFactorizationMonoid_laurentLog (K := K) (r := r ^ m) A₀
  have hCyclic (i : ι) : ∃ a : A₀[X]ˣ,
      Nonempty (AdjoinRoot (kummerPolynomial (n i) (a : A₀[X])) ≃ₐ[A₀[X]] C i) := by
    obtain ⟨eqv, h⟩ := exists_muCoordinate_equiv_adjoinRoot k (Nat.pos_of_dvd_of_pos (hn i) hm)
    exact affineTorsor_exists_cyclic_unit_equation (T i) _ _
      (muCoordinate_grouplike k (n i)) eqv h
  choose u hEqv using hCyclic
  choose c k h hSmall hu using fun i => exists_laurentLogUnit_factorization (K := K) (r ^ m) A₀ (u i)
  let c₀ (i : ι) : K := (c i : K)
  refine ⟨c₀, ?_⟩
  let R := takeRoots c₀
  let L := R.Coeff
  letI : NontriviallyNormedField L := R.normedField
  letI : NormedAlgebra K L := R.normedAlgebra
  letI : IsUltrametricDist L := R.ultrametric
  letI : CompleteSpace L := R.complete
  letI : NormedAlgebra ℚ_[p] L := R.padicAlgebra
  let A₁ := Localization.Away (coordinate (K := L) r)
  let f := Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm)
  change ∃ s : S →+* A₁[X], s.comp (algebraMap A₀[X] S) = f
  apply exists_section_of_finite_tensor_product C e
  intro i
  obtain ⟨b, hb⟩ := R.roots i
  obtain ⟨v, _, hv⟩ := exists_laurentLogRoot_of_scalarRoot (K := K) (L := L) r m A₀ A₁ hm htame (k i)
    (hSmall i) (hu i) hb
  obtain ⟨j, hj⟩ := hn i
  have hRoot : (v ^ j) ^ n i = f (u i) := by
    rw [← pow_mul, mul_comm j, ← hj]
    exact hv
  obtain ⟨eqv⟩ := hEqv i
  let P := kummerPolynomial (n i) (u i : A₀[X])
  have hEval : P.eval₂ f (v ^ j) = 0 := by
    simp only [P, kummerPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hRoot, sub_self]
  let g := AdjoinRoot.lift f (v ^ j) hEval
  refine ⟨g.comp eqv.symm.toAlgHom.toRingHom, ?_⟩
  have hComp : eqv.symm.toAlgHom.toRingHom.comp (algebraMap A₀[X] (C i)) =
      algebraMap A₀[X] (AdjoinRoot P) := RingHom.ext eqv.symm.commutes
  rw [RingHom.comp_assoc, hComp]
  exact AdjoinRoot.lift_comp_of hEval

set_option maxHeartbeats 850000 in
/-- The analytic lift under the common tame power cover exists in a chosen
coefficient field for a product of the specified μ factors. -/
theorem exists_splitCyclicTorsor_section_over_rootField
    {S H ι : Type*} [CommRing S] [CommRing H] [Fintype ι] [Algebra k S]
    [Algebra A₀[X] S] [IsScalarTower k A₀[X] S] [HopfAlgebra k H]
    (T : AffineHopfTorsor k A₀[X] S H) (n : ι → ℕ)
    (j : ∀ i, MuCoordinateAlgebra k (n i) →ₐc[k] H)
    (p₀ : ∀ i, H →ₐc[k] MuCoordinateAlgebra k (n i))
    (hSplit : ∀ i, Function.LeftInverse (p₀ i) (j i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H))))
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m)
    (takeRoots : (c : ι → K) → TameScalarRootField K p c m) :
    ∃ c : ι → K,
      let R := takeRoots c
      let L := R.Coeff
      letI : NontriviallyNormedField L := R.normedField
      letI : NormedAlgebra K L := R.normedAlgebra
      letI : IsUltrametricDist L := R.ultrametric
      let A₁ := Localization.Away (coordinate (K := L) r)
      ∃ s : S →+* A₁[X], s.comp (algebraMap A₀[X] S) =
        Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) := by
  let C := fun i : ι => ↥(splitHopfFactorAlgebra (k := k) T (j i) (p₀ i))
  let Tᵢ : ∀ i, AffineHopfTorsor k A₀[X] (C i) (MuCoordinateAlgebra k (n i)) :=
    fun i => splitHopfFactorTorsor T (j i) (p₀ i) (hSplit i)
  let inc : ∀ i, C i →ₐ[A₀[X]] S := fun i => (splitHopfFactorAlgebra T (j i) (p₀ i)).val
  obtain ⟨e, _⟩ := affineTorsor_finiteProduct_tensor_equiv T Tᵢ inc
    (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H)) hGroup
    (fun i x => splitHopfFactorTorsor_compatible T (j i) (p₀ i) (hSplit i) x)
  exact exists_muTorsorProduct_section_over_rootField (k := k) (K := K) (p := p) (r := r)
    (m := m) A₀ C Tᵢ e hm htame hn takeRoots

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- Use the finite splitting field to solve all cyclic factors at once. -/
theorem exists_muTorsorProduct_section_over_finiteExtension
    {S ι : Type*} [CommRing S] [Algebra A₀[X] S] [Fintype ι]
    (C : ι → Type*) [∀ i, CommRing (C i)] [∀ i, Algebra k (C i)] [∀ i, Algebra A₀[X] (C i)]
    [∀ i, IsScalarTower k A₀[X] (C i)] {n : ι → ℕ}
    (T : ∀ i, AffineHopfTorsor k A₀[X] (C i) (MuCoordinateAlgebra k (n i)))
    (e : (⨂[A₀[X]] i, C i) ≃ₐ[A₀[X]] S)
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m) :
    ∃ c : ι → K,
      let L := FinitePowerRootExtension K c m
      letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
      letI : NormedAlgebra K L := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
      letI : IsUltrametricDist L := finitePadicExtension_isUltrametricDist (K := K) (L := L) p
      let A₁ := Localization.Away (coordinate (K := L) r)
      ∃ s : S →+* A₁[X], s.comp (algebraMap A₀[X] S) =
        Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) :=
  exists_muTorsorProduct_section_over_rootField A₀ C T e hm htame hn
    (fun c : ι → K => finiteTameScalarRootField c hm)

/-- Use the finite splitting field for the analytic lift of a split
diagonalizable torsor. -/
theorem exists_splitCyclicTorsor_section_over_finiteExtension
    {S H ι : Type*} [CommRing S] [CommRing H] [Fintype ι] [Algebra k S]
    [Algebra A₀[X] S] [IsScalarTower k A₀[X] S] [HopfAlgebra k H]
    (T : AffineHopfTorsor k A₀[X] S H) (n : ι → ℕ)
    (j : ∀ i, MuCoordinateAlgebra k (n i) →ₐc[k] H)
    (p₀ : ∀ i, H →ₐc[k] MuCoordinateAlgebra k (n i))
    (hSplit : ∀ i, Function.LeftInverse (p₀ i) (j i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H))))
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m) :
    ∃ c : ι → K,
      let L := FinitePowerRootExtension K c m
      letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
      letI : NormedAlgebra K L := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
      letI : IsUltrametricDist L := finitePadicExtension_isUltrametricDist (K := K) (L := L) p
      let A₁ := Localization.Away (coordinate (K := L) r)
      ∃ s : S →+* A₁[X], s.comp (algebraMap A₀[X] S) =
        Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) :=
  exists_splitCyclicTorsor_section_over_rootField A₀ T n j p₀ hSplit hGroup hm htame hn
    (fun c : ι → K => finiteTameScalarRootField c hm)

end EValuesFactorization.TateDisk
