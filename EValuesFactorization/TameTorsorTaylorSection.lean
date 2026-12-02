import EValuesFactorization.CoverRealization
import EValuesFactorization.DifferentialCover
import EValuesFactorization.ProductMuHopfModel
import EValuesFactorization.TateLaurentTaylor

/-! The analytic tame section and the associated formal Laurent–log point. -/

noncomputable section

open scoped LaurentSeries

namespace EValuesFactorization

section Differential

variable {k R S E : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing E]
  [Algebra k R] [Algebra k S] [Algebra k E] [Algebra R S]

/-- A map extending a differential base point is differential once the
source derivation extends the base derivation through an unramified algebra. -/
theorem commutes_derivation_of_unramified_extension [Algebra.FormallyUnramified R S]
    (δ : Derivation k R R) (D : Derivation k S S) (d : Derivation k E E)
    (b : R →+* E) (f : S →+* E) (hf : f.comp (algebraMap R S) = b)
    (hD : ∀ r, D (algebraMap R S r) = algebraMap R S (δ r))
    (hb : ∀ r, d (b r) = b (δ r)) : ∀ s, d (f s) = f (D s) := by
  apply differential_compatibility_of_unramified (R := R) f D d
  intro r
  have hRestrict (x : R) : f (algebraMap R S x) = b x := RingHom.congr_fun hf x
  rw [hD, hRestrict, hRestrict]
  exact hb r

end Differential

section EtaleDerivation

universe u

variable {R S : Type u} {E : Type*} [CommRing R] [CommRing S] [CommRing E]
  [Algebra R S] [Algebra.FormallyEtale R S]

/-- The unique extended derivation makes any extension of the differential
base point differential. -/
theorem existsUnique_derivation_for_differential_etale_extension
    (δ : Derivation ℤ R R) (d : Derivation ℤ E E)
    (b : R →+* E) (f : S →+* E) (hf : f.comp (algebraMap R S) = b)
    (hb : ∀ r, d (b r) = b (δ r)) :
    ∃! D : Derivation ℤ S S,
      (∀ r, D (algebraMap R S r) = algebraMap R S (δ r)) ∧
      (∀ s, d (f s) = f (D s)) := by
  obtain ⟨D, hD, hUnique⟩ := existsUnique_derivation_of_formallyEtale (S := S) δ
  exact ⟨D, ⟨hD, commutes_derivation_of_unramified_extension δ D d b f hf hD hb⟩,
    fun D' hD' => hUnique D' hD'.1⟩

end EtaleDerivation

namespace TateDisk

open NNReal Polynomial WideE

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

set_option synthInstance.maxHeartbeats 90000 in
/-- The analytic section of a tame product-μ torsor induces a Laurent–log
formal point extending the same ramified base point. -/
theorem exists_taylorSection_under_powerCover_of_product_mu
    (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    {ι H S : Type*} [Fintype ι] [CommRing S] [CommRing H] [Algebra K L₀[X]]
    [Algebra K S] [Algebra L₀[X] S] [IsScalarTower K L₀[X] S] [HopfAlgebra K H]
    (T : AffineHopfTorsor K L₀[X] S H) (n : ι → ℕ)
    (e : H ≃ₐc[K] MuProductCoordinateAlgebra K n)
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m) :
    ∃ (s : S →+* L₁[X]) (f : S →+* RatFunc K⸨X⸩),
      s.comp (algebraMap L₀[X] S) =
        Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) ∧
      f = (laurentLogTaylor r L₁).comp s ∧
      f.comp (algebraMap L₀[X] S) =
        (formalRatFuncExpand K m hm).comp (laurentLogTaylor (r ^ m) L₀) := by
  obtain ⟨s, hs⟩ := exists_section_under_powerCover_of_product_mu
    (K := K) (r := r) (p := p) L₀ L₁ T n e hm htame hn
  refine ⟨s, (laurentLogTaylor r L₁).comp s, hs, rfl, ?_⟩
  apply RingHom.ext
  intro a
  have ha : s (algebraMap L₀[X] S a) = Polynomial.map (laurentExpand (K := K) r m L₀ L₁ hm) a :=
    RingHom.congr_fun hs a
  change laurentLogTaylor r L₁ (s (algebraMap L₀[X] S a)) =
    formalRatFuncExpand K m hm (laurentLogTaylor (r ^ m) L₀ a)
  rw [ha]
  exact laurentLogTaylor_expand r m L₀ L₁ hm a

end TateDisk

end EValuesFactorization
