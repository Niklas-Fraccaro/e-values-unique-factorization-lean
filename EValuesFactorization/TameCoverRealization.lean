import EValuesFactorization.FormalCoverDifferential
import EValuesFactorization.FiniteAbelianHopfModel

/-! Analytic lifts extend the same lower differential point as the formal cover. -/

noncomputable section

open scoped LaurentSeries TensorProduct NNReal Polynomial

namespace EValuesFactorization.TateDisk

open StrictEUnit WideE

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [CharZero K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

local notation "L" => RatFunc K⸨X⸩

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

/-- Lifting a lower analytic point through the tame abelian cover yields an
analytic point on the original cover. Its formal germ is automatically
horizontal when the lower point is horizontal and the cover is unramified. -/
theorem exists_tameDifferentialCoverPoint
    (A₀ A₁ : Type*) [CommRing A₀] [CommRing A₁]
    [Algebra (TateDisk K (r ^ m)) A₀] [Algebra (TateDisk K r) A₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) A₀]
    [IsLocalization.Away (coordinate (K := K) r) A₁]
    [Algebra K A₀[X]]
    {R S : Type*} {H : Type u} [CommRing R] [CommRing S] [CommRing H]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [HopfAlgebra K H]
    [Module.Finite K H] [Algebra.FormallyUnramified R S]
    (T : AffineHopfTorsor K R S H)
    (hAbelian : ∀ a b : H →ₐ[K] K, hopfPointMul a b = hopfPointMul b a)
    (b : R →ₐ[K] A₀[X]) {q : ℕ} (hq : 0 < q) (hm : 0 < m) (htame : ¬ p ∣ m)
    (hDegree : Module.finrank K H ∣ m)
    (δ : Derivation K R R) (D : Derivation K S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hb : ∀ a, formalAmbientDerivation q hq.ne' (laurentLogTaylor (K := K) (r ^ m) A₀ (b a)) =
      laurentLogTaylor (K := K) (r ^ m) A₀ (b (δ a))) :
    ∃ (s : S →+* A₁[X]) (e : S →+* L),
      s.comp (algebraMap R S) = (Polynomial.mapRingHom (laurentExpand (K := K) r m A₀ A₁ hm)).comp
        b.toRingHom ∧
      e = (laurentLogTaylor (K := K) r A₁).comp s ∧
      ∀ a, formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne' (e a) = e (D a) := by
  letI : Algebra R A₀[X] := b.toRingHom.toAlgebra
  letI : IsScalarTower K R A₀[X] := IsScalarTower.of_algHom b
  let V := A₀[X] ⊗[R] S
  let i : S →ₐ[R] V := Algebra.TensorProduct.includeRight
  let β := Polynomial.mapRingHom (laurentExpand (K := K) r m A₀ A₁ hm)
  obtain ⟨a, ha⟩ := exists_section_under_powerCover_of_finiteAbelianGroup (K := K) (r := r) (p := p)
    (m := m) A₀ A₁
    (T.baseChange (A := A₀[X])) hAbelian hm htame hDegree
  let s := a.comp i.toRingHom
  have hs : s.comp (algebraMap R S) = β.comp b.toRingHom := by
    apply RingHom.ext
    intro x
    change a (i (algebraMap R S x)) = β (b x)
    rw [i.commutes, IsScalarTower.algebraMap_apply R A₀[X] V]
    exact RingHom.congr_fun ha (b x)
  let e := (laurentLogTaylor (K := K) r A₁).comp s
  let E := formalRatFuncExpand K m hm
  have he : e.comp (algebraMap R S) = E.comp ((laurentLogTaylor (K := K) (r ^ m) A₀).comp b.toRingHom) := by
    apply RingHom.ext
    intro x
    change laurentLogTaylor (K := K) r A₁ (s (algebraMap R S x)) = E (laurentLogTaylor (K := K) (r ^ m) A₀ (b x))
    exact (congrArg (laurentLogTaylor (K := K) r A₁) (RingHom.congr_fun hs x)).trans
      (laurentLogTaylor_expand r m A₀ A₁ hm (b x))
  refine ⟨s, e, hs, rfl, ?_⟩
  apply commutes_derivation_of_unramified_extension δ D
    (formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne') _ e he hD
  intro x
  change formalAmbientDerivation (q * m) (Nat.mul_pos hq hm).ne'
    (E (laurentLogTaylor (K := K) (r ^ m) A₀ (b x))) =
    E (laurentLogTaylor (K := K) (r ^ m) A₀ (b (δ x)))
  rw [formalRatFuncExpand_differential q m hq hm, hb]

end EValuesFactorization.TateDisk
