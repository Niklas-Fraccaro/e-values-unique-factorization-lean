import EValuesFactorization.TameTorsorFiniteExtension
import EValuesFactorization.TameCoverFiniteExtensionDifferential

/-! Analytic sections of the differential cover at a good finite place. -/

noncomputable section

open scoped LaurentSeries NNReal Polynomial TensorProduct

namespace EValuesFactorization.TateDisk

open WideE StrictEUnit

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {p : ℕ} [Fact p.Prime]
  {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 850000 in
/-- The given lower analytic point lifts horizontally through the split
diagonalizable cover after tame pullback in the chosen root field. -/
theorem exists_tameDifferentialCoverPoint_over_rootField
    {k : Type*} [Field k] [Algebra k K]
    (A₀ : Type*) [CommRing A₀] [Algebra (TateDisk K (r ^ m)) A₀]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) A₀] [Algebra k A₀[X]]
    {R S H ι : Type*} [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor k R S H) (n : ι → ℕ)
    (j : ∀ i, MuCoordinateAlgebra k (n i) →ₐc[k] H)
    (p₀ : ∀ i, H →ₐc[k] MuCoordinateAlgebra k (n i))
    (hSplit : ∀ i, Function.LeftInverse (p₀ i) (j i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H))))
    (b : R →ₐ[k] A₀[X]) {q : ℕ} (hq : 0 < q) (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hb : ∀ a, formalAmbientDerivation q hq.ne' (laurentLogTaylor (K := K) (r ^ m) A₀ (b a)) =
      laurentLogTaylor (K := K) (r ^ m) A₀ (b (δ a)))
    (takeRoots : (c : ι → K) → TameScalarRootField K p c m) :
    ∃ c : ι → K,
      let E := takeRoots c
      let L := E.Coeff
      letI : NontriviallyNormedField L := E.normedField
      letI : NormedAlgebra K L := E.normedAlgebra
      letI : IsUltrametricDist L := E.ultrametric
      letI : CompleteSpace L := E.complete
      letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
      let A₁ := Localization.Away (coordinate (K := L) r)
      ∃ (s : S →+* A₁[X]) (e : S →+* RatFunc L⸨X⸩),
        s.comp (algebraMap R S) =
          (Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm)).comp
            b.toRingHom ∧
        e = (laurentLogTaylor (K := L) r A₁).comp s ∧
        ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (e a) = e (D a) := by
  letI : Algebra R A₀[X] := b.toRingHom.toAlgebra
  letI : IsScalarTower k R A₀[X] := IsScalarTower.of_algHom b
  let V := A₀[X] ⊗[R] S
  let i : S →ₐ[R] V := Algebra.TensorProduct.includeRight
  obtain ⟨c, h⟩ := exists_splitCyclicTorsor_section_over_rootField
    (K := K) (p := p) (r := r) (m := m) A₀
    (T.baseChange (A := A₀[X])) n j p₀ hSplit hGroup hm htame hn takeRoots
  refine ⟨c, ?_⟩
  let E := takeRoots c
  let L := E.Coeff
  letI : NontriviallyNormedField L := E.normedField
  letI : NormedAlgebra K L := E.normedAlgebra
  letI : IsUltrametricDist L := E.ultrametric
  letI : CompleteSpace L := E.complete
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  let A₁ := Localization.Away (coordinate (K := L) r)
  let β := Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm)
  obtain ⟨a, ha⟩ := h
  let s := a.comp i.toRingHom
  have hs : s.comp (algebraMap R S) = β.comp b.toRingHom := by
    apply RingHom.ext
    intro x
    change a (i (algebraMap R S x)) = β (b x)
    rw [i.commutes, IsScalarTower.algebraMap_apply R A₀[X] V]
    exact RingHom.congr_fun ha (b x)
  exact ⟨s, (laurentLogTaylor (K := L) r A₁).comp s, hs, rfl,
    tameSection_laurentLogTaylor_horizontal (K := K) (L := L) (r := r) (m := m)
      A₀ A₁ δ D hD b.toRingHom s hq hm hs hb⟩

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- Over a finite p-adic field the horizontal section can be realized in the
finite splitting field of the finitely many unit constants. -/
theorem exists_tameDifferentialCoverPoint_over_finiteExtension
    {k : Type*} [Field k] [Algebra k K]
    (A₀ : Type*) [CommRing A₀] [Algebra (TateDisk K (r ^ m)) A₀]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) A₀] [Algebra k A₀[X]]
    {R S H ι : Type*} [CommRing R] [CommRing S] [CommRing H] [Fintype ι]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [HopfAlgebra k H]
    [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor k R S H) (n : ι → ℕ)
    (j : ∀ i, MuCoordinateAlgebra k (n i) →ₐc[k] H)
    (p₀ : ∀ i, H →ₐc[k] MuCoordinateAlgebra k (n i))
    (hSplit : ∀ i, Function.LeftInverse (p₀ i) (j i))
    (hGroup : Function.Bijective (finiteTensorLift
      (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H))))
    (b : R →ₐ[k] A₀[X]) {q : ℕ} (hq : 0 < q) (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m)
    (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hb : ∀ a, formalAmbientDerivation q hq.ne' (laurentLogTaylor (K := K) (r ^ m) A₀ (b a)) =
      laurentLogTaylor (K := K) (r ^ m) A₀ (b (δ a))) :
    ∃ c : ι → K,
      let L := FinitePowerRootExtension K c m
      letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
      letI : NormedAlgebra K L := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
      letI : IsUltrametricDist L := finitePadicExtension_isUltrametricDist (K := K) (L := L) p
      letI : CompleteSpace L := finitePadicExtension_complete (K := K) (L := L) p
      let A₁ := Localization.Away (coordinate (K := L) r)
      ∃ (s : S →+* A₁[X]) (e : S →+* RatFunc L⸨X⸩),
        s.comp (algebraMap R S) =
          (Polynomial.mapRingHom (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm)).comp
            b.toRingHom ∧
        e = (laurentLogTaylor (K := L) r A₁).comp s ∧
        ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (e a) = e (D a) :=
  exists_tameDifferentialCoverPoint_over_rootField A₀ T n j p₀ hSplit hGroup b hq hm htame hn δ D hD hb
    (fun c : ι → K => finiteTameScalarRootField c hm)

end EValuesFactorization.TateDisk
