import EValuesFactorization.NormalAdjoinRootCharts
import EValuesFactorization.ValuationCenters
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.GoingUp

/-! Total ramification in the monic chart of a radical of a uniformizer. -/

namespace EValuesFactorization

noncomputable section

open Polynomial

set_option maxHeartbeats 850000 in
/-- The monic chart of a radical of a uniformizer is itself a DVR. Its new
uniformizer is the root, and the valuation of the original uniformizer is the degree. -/
theorem dvr_adjoinRoot_uniformizer_radical
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (π : R) (hπ : Irreducible π)
    (n : ℕ) (hn : 0 < n) [Fact (Irreducible ((X ^ n - C π).map (algebraMap R K)))] :
    let f := X ^ n - C π
    letI : IsDomain (AdjoinRoot f) := Function.Injective.isDomain (adjoinRootGenericMap (K := K) f)
      (adjoinRootGenericMap_injective f (monic_X_pow_sub_C _ hn.ne'))
    ∃ hDVR : IsDiscreteValuationRing (AdjoinRoot f),
      Irreducible (AdjoinRoot.root f) ∧
      letI := hDVR
      IsDiscreteValuationRing.addVal (AdjoinRoot f) (algebraMap R (AdjoinRoot f) π) = n := by
  let f := X ^ n - C π
  let B := AdjoinRoot f
  let θ := AdjoinRoot.root f
  let P := Ideal.span {θ}
  have hf : f.Monic := monic_X_pow_sub_C _ hn.ne'
  let j := adjoinRootGenericMap (K := K) f
  have hj : Function.Injective j := adjoinRootGenericMap_injective f hf
  letI : IsDomain B := Function.Injective.isDomain j hj
  letI : Module.Finite R B := hf.finite_adjoinRoot
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  letI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hθ : θ ^ n = algebraMap R B π := by
    have h := (AdjoinRoot.aeval_eq (f := f) f).trans (AdjoinRoot.mk_self)
    simpa only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h
  have hπ' : algebraMap R B π ≠ 0 := by
    intro h
    have hh := j.commutes π
    rw [h, map_zero, IsScalarTower.algebraMap_apply R K (AdjoinRoot (f.map (algebraMap R K)))] at hh
    exact hπ.ne_zero ((IsFractionRing.injective R K) ((algebraMap K (AdjoinRoot (f.map (algebraMap R K)))).injective
      (by simpa only [map_zero] using hh.symm)))
  have hθ0 : θ ≠ 0 := by
    intro h
    apply hπ'
    rw [← hθ, h, zero_pow hn.ne']
  have hP (q : Ideal B) (hq : q.IsMaximal) : q = P := by
    letI : q.IsMaximal := hq
    have hc : q.comap (algebraMap R B) = Ideal.span {π} :=
      (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q)).trans
        ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
    have hπq : algebraMap R B π ∈ q := by
      change π ∈ q.comap (algebraMap R B)
      rw [hc]
      exact Ideal.subset_span (by simp)
    have hθq := hq.isPrime.mem_of_pow_mem n (hθ ▸ hπq)
    have hPq : P ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hθq)
    refine le_antisymm ?_ hPq
    intro b hb
    revert hb
    refine AdjoinRoot.induction_on f b fun p hp => ?_
    let w := θ * AdjoinRoot.mk f p.divX
    have hw : w ∈ P := P.mul_mem_right _ (Ideal.subset_span (by simp))
    have hDecomp : AdjoinRoot.mk f p = w + algebraMap R B (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [map_add, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      rfl
    have hp₀ : p.coeff 0 ∈ Ideal.span {π} := by
      rw [← hc]
      change algebraMap R B (p.coeff 0) ∈ q
      rw [hDecomp] at hp
      exact (q.add_mem_iff_right (hPq hw)).mp hp
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hp₀
    rw [hDecomp, hz, map_mul, ← hθ]
    have hθP : θ ∈ P := Ideal.subset_span (by simp)
    exact P.add_mem hw (P.mul_mem_right (algebraMap R B z) (P.pow_mem_of_mem hθP n hn))
  obtain ⟨q, hq, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  have hMax : P.IsMaximal := hP q hq ▸ hq
  letI : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨P, hMax, hP⟩
  have hM : IsLocalRing.maximalIdeal B = P := (IsLocalRing.eq_maximalIdeal hMax).symm
  have hNotField : ¬ IsField B := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr fun he =>
    hθ0 (Ideal.mem_bot.mp (he ▸ hM.symm ▸ (Ideal.subset_span (by simp) : θ ∈ P)))
  have hPrincipal : (IsLocalRing.maximalIdeal B).IsPrincipal := ⟨θ, hM⟩
  letI hDVR : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B hNotField).out 4 0).mp hPrincipal
  have hIrred := (IsDiscreteValuationRing.irreducible_iff_uniformizer θ).mpr hM
  exact ⟨hDVR, hIrred, hθ ▸ hIrred.addVal_pow n⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The monic chart is the unique prolongation of the original DVR to the
radical extension. Its valuation of the original uniformizer is the degree. -/
theorem valuationProlongation_adjoinRoot_uniformizer_radical
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (π : R) (hπ : Irreducible π)
    (n : ℕ) (hn : 0 < n) [Fact (Irreducible ((X ^ n - C π).map (algebraMap R K)))] :
    let f := X ^ n - C π
    let B := AdjoinRoot f
    let L := AdjoinRoot (f.map (algebraMap R K))
    let j : B →ₐ[R] L := adjoinRootGenericMap f
    letI : Algebra B L := j.toRingHom.toAlgebra
    letI : IsDomain B := Function.Injective.isDomain j
      (adjoinRootGenericMap_injective f (monic_X_pow_sub_C _ hn.ne'))
    letI : IsFractionRing B L := isFractionRing_adjoinRootGenericMap f (monic_X_pow_sub_C _ hn.ne')
    ∃ (hDVR : IsDiscreteValuationRing B), letI := hDVR
      IsDiscreteValuationRing.addVal B (algebraMap R B π) = n ∧
        ∀ W : ValuationSubring L,
          W.comap (algebraMap K L) = valuationSubringOfFractionRing R K ↔
            W = valuationSubringOfFractionRing B L := by
  let f := X ^ n - C π
  let B := AdjoinRoot f
  let L := AdjoinRoot (f.map (algebraMap R K))
  have hf : f.Monic := monic_X_pow_sub_C _ hn.ne'
  let j : B →ₐ[R] L := adjoinRootGenericMap f
  letI : Algebra B L := j.toRingHom.toAlgebra
  letI : IsDomain B := Function.Injective.isDomain j (adjoinRootGenericMap_injective f hf)
  letI : IsFractionRing B L := isFractionRing_adjoinRootGenericMap f hf
  letI : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  letI : Module.Finite R B := hf.finite_adjoinRoot
  letI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  obtain ⟨hB, _, hVal⟩ := dvr_adjoinRoot_uniformizer_radical (K := K) π hπ n hn
  letI : IsDiscreteValuationRing B := hB
  exact ⟨hB, hVal, valuationProlongation_iff_of_integral⟩

end

end EValuesFactorization
