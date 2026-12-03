import EValuesFactorization.SelectedBorelInfinityPhaseData
import EValuesFactorization.InfinityPhaseFrobeniusSeedCount
import EValuesFactorization.InfinityPhaseFrobeniusIndependence
import EValuesFactorization.FiniteFormalPhaseLattice
import EValuesFactorization.InfinityPhaseScalarAction
import EValuesFactorization.WeylPolynomialNormalOrder
import RationalRamificationWeights

/-! A full set of actual scalar infinity solutions for one selected Fourier operator. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped BigOperators LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

local notation "B" => Polynomial (LaurentSeries K)

local instance (priority := 2500) selectedFourierInfinityGroundModule : Module K B := Algebra.toModule

/-- The exact reciprocal polynomial tuple before normal ordering. -/
def borelReciprocalPolynomialTuple (r : ℕ) (p : Fin (r + 1) → K[X]) :
    Fin (r + 1) → K[X] :=
  let b := ordinaryReflectionTuple r p
  fun j => reciprocalSourcePolynomial r (reciprocalCommonDegree r b) b j.val

omit [IsAlgClosed K] in
private theorem scalarTuple_reciprocalFourier (r : ℕ) (p : Fin (r + 1) → K[X]) :
    let b := ordinaryReflectionTuple r p
    let A := reciprocalSourceArray r (reciprocalCommonDegree r b) b
    WeylAlgebra.fourier K (WeylAlgebra.scalarTuple r (borelReciprocalPolynomialTuple r p)) =
      WeylAlgebra.scalarTuple _ (stage53_fourierCoeff A) := by
  let b := ordinaryReflectionTuple r p
  let d := reciprocalCommonDegree r b
  let ν := reciprocalSourceDegree r d b
  let A := reciprocalSourceArray r d b
  change WeylAlgebra.fourier K (WeylAlgebra.scalarTuple r (borelReciprocalPolynomialTuple r p)) =
    WeylAlgebra.scalarTuple ν (stage53_fourierCoeff A)
  have hTuple (i : Fin (r + 1)) :
      borelReciprocalPolynomialTuple r p i = ∑ j : Fin (ν + 1), C (A i j) * X ^ j.val := by
    let f := borelReciprocalPolynomialTuple r p i
    change f = ∑ j : Fin (ν + 1), C (f.coeff j.val) * X ^ j.val
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => C (f.coeff j) * X ^ j)]
    exact f.as_sum_range_C_mul_X_pow.trans <|
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (reciprocalSourceDegree_bound r d b i)))
        (fun j _ hj => by
          rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge (fun h => hj (Finset.mem_range.mpr (by omega)))),
            C_0, zero_mul])
  rw [funext hTuple]
  exact WeylAlgebra.fourier_scalarTuple_eq_stage53 A

omit [CharZero K] [IsAlgClosed K] in
private theorem ordinaryReflectionTuple_natDegree_le (r : ℕ) (p : Fin (r + 1) → K[X])
    (j : Fin (r + 1)) :
    (ordinaryReflectionTuple r p j).natDegree ≤ (p j).natDegree := by
  unfold ordinaryReflectionTuple
  exact natDegree_mul_le.trans <| by
    rw [natDegree_C, add_zero]
    exact natDegree_comp_le.trans (by rw [natDegree_neg, natDegree_X, mul_one])

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The independent scalar solutions use every phase block of the actual
selected Fourier tuple and one common integral ramification. -/
theorem exists_selectedFourierInfinity_scalarSolutions (r : ℕ) (p : Fin (r + 1) → K[X])
    (hTop : p (Fin.last r) ≠ 0) (hReg : ReciprocalRegularSingularBounds r p)
    (hPhaseData : ∀ a : K, BorelReciprocalPhaseFaceData r p a) :
    let b := ordinaryReflectionTuple r p
    let d := reciprocalCommonDegree r b
    let ν := reciprocalSourceDegree r d b
    let F := stage53_fourierCoeff (reciprocalSourceArray r d b)
    ∃ (q : ℕ) (_hq : 0 < q) (m : ℕ)
      (wt : (Fin m →₀ ℤ) →+ K) (phase : Fin ν → (Fin m →₀ ℤ)) (v : Fin ν → B),
      Function.Injective wt ∧
      (∀ j, formalInfinityScalarAction q wt ν F (AddMonoidAlgebra.single (phase j) (v j)) = 0) ∧
      ∀ c : Fin ν → K,
        (∑ j, c j • (AddMonoidAlgebra.single (phase j) (v j) : LaurentLattice (Fin m) B)) = 0 →
        ∀ j, c j = 0 := by
  classical
  let b := ordinaryReflectionTuple r p
  let d := reciprocalCommonDegree r b
  let ν := reciprocalSourceDegree r d b
  let F := stage53_fourierCoeff (reciprocalSourceArray r d b)
  let P := borelReciprocalPolynomialTuple r p
  let R := (P (Fin.last r)).roots.toFinset
  let b₀ (a : K) := borelReciprocalPhaseTuple r p a
  let p₁ (a : K) := ordinaryReflectionTuple r (b₀ a)
  let μ (a : K) := (p₁ a (Fin.last r)).natTrailingDegree
  let S (a : K) := inverseFourierPhaseEulerSymbols r (μ a) ν (p₁ a)
  let I := Σ a : R, frobeniusRootSeedIndex (S a.val 0)
  let rho (i : I) := frobeniusRootSeedExponent (S i.1.val 0) i.2
  let k (i : I) := frobeniusRootSeedOrder (S i.1.val 0) i.2
  let slope (i : I) := -i.1.val
  obtain ⟨hbTop, hbReg⟩ := (ordinaryReflectionTuple_last_and_valuation_iff r p).mpr ⟨hTop, hReg⟩
  have hPTop : P (Fin.last r) ≠ 0 := by
    have h := (hPhaseData (0 : K)).1
    change (P (Fin.last r)).comp (X + Polynomial.C 0) ≠ 0 at h
    simpa only [C_0, add_zero, comp_X] using h
  have hDeg (a : K) (j : Fin (r + 1)) : (p₁ a j).natDegree ≤ ν :=
    (ordinaryReflectionTuple_natDegree_le r (b₀ a) j).trans <|
      natDegree_comp_le.trans <| by
        rw [natDegree_X_add_C, mul_one]
        exact reciprocalSourceDegree_bound r d b j
  have hPReg (a : K) : ReciprocalRegularSingularBounds r (p₁ a) :=
    ((ordinaryReflectionTuple_last_and_valuation_iff r (b₀ a)).mpr
      ⟨(hPhaseData a).1, (hPhaseData a).2.1⟩).2
  have hCount : Fintype.card I = ν := by
    change Fintype.card (Σ a : R, frobeniusRootSeedIndex (S a.val 0)) = _
    rw [Fintype.card_sigma]
    change (∑ a ∈ R.attach, Fintype.card (frobeniusRootSeedIndex (S a.val 0))) = _
    rw [Finset.sum_attach R (fun a => Fintype.card (frobeniusRootSeedIndex (S a 0)))]
    have h := sum_card_fourierPhaseFrobeniusSeeds r ν P hPTop
      (fun a _ => hDeg a) (fun a _ => (hPhaseData a).2.1)
    change (∑ a ∈ R, Fintype.card (frobeniusRootSeedIndex (S a 0))) = _ at h
    rw [h]
    change (reciprocalSourcePolynomial r d b r).natDegree = ν
    exact (reciprocalSourcePolynomial_top_natDegree r b hbTop).trans
      (reciprocalSourceDegree_of_valuations r b hbTop hbReg).symm
  have hRat (i : I) : ∃ a : ℚ, (a : K) = rho i := by
    let a := i.1.val
    apply inverseFourierPhaseFrobeniusSeed_rational r ν (p₁ a) (hDeg a) (hPReg a) _ i.2
    intro x hx
    have hm : μ a = (b₀ a (Fin.last r)).natTrailingDegree :=
      ordinaryReflectionTuple_natTrailingDegree r (b₀ a) (Fin.last r)
    change (inverseFourierPhaseIndicial r (μ a) (fun j => (p₁ a j).coeff (μ a + j.val - r))).eval x = 0 at hx
    rw [hm, show p₁ a = ordinaryReflectionTuple r (b₀ a) from rfl,
      inverseFourierPhaseIndicial_ordinaryReflection, eval_mul, eval_C] at hx
    exact (hPhaseData a).2.2.2 x ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  choose rhoQ hRho using hRat
  obtain ⟨q, hq, s, hsQ, _⟩ := rational_weights_common_denominator_field (k := K) rhoQ
  have hs (i : I) : (s i : K) / (q : K) = rho i := (hsQ i).trans (hRho i)
  obtain ⟨m, wt, phase, hwt, hWeight⟩ := exists_injective_formalPhaseWeight slope
  have hIndex : Function.Injective (fun i : I => (phase i, s i, k i)) := by
    intro i j h
    have h1 : i.1 = j.1 := Subtype.ext <| neg_injective <| by
      change slope i = slope j
      exact (hWeight i).symm.trans ((congrArg wt (congrArg Prod.fst h)).trans (hWeight j))
    have h2 : rho i = rho j := by
      rw [← hs i, ← hs j]
      exact congrArg (fun t : ℤ => (t : K) / (q : K)) (congrArg (fun x => x.2.1) h)
    have h3 : k i = k j := congrArg (fun x => x.2.2) h
    rcases i with ⟨a, i⟩
    rcases j with ⟨a', j⟩
    change a = a' at h1
    subst a'
    exact congrArg (Sigma.mk a) (frobeniusRootSeedIndex_ext (S a.val 0) h2 h3)
  let v (i : I) := phaseRamifiedAmplitude q hq (s i)
    (inverseFourierPhaseFrobeniusAmplitude r (μ i.1.val) ν (p₁ i.1.val) i.2)
  let e : I ≃ Fin ν := (Fintype.equivFin I).trans (finCongr hCount)
  refine ⟨q, hq, m, wt, phase ∘ e.symm, v ∘ e.symm, hwt, ?_, ?_⟩
  · intro j
    let i := e.symm j
    let a := i.1.val
    let f := inverseFourierPhaseFrobeniusAmplitude r (μ a) ν (p₁ a) i.2
    let E := phaseRamifiedAmplitudeEmbedding (K := K) q hq (s i) (phase i)
    change formalInfinityScalarAction q wt ν F (E f) = 0
    rw [formalInfinityScalarAction_phaseRamifiedAmplitude, hs i, hWeight i, ← scalarTuple_reciprocalFourier r p]
    change E (phaseWeylAction (rho i)
      (WeylAlgebra.shiftDerivative K (-a) (WeylAlgebra.fourier K (WeylAlgebra.scalarTuple r P))) f) = 0
    rw [WeylAlgebra.scalarTuple_fourierPhase, phaseWeylAction_inverseFourier_scalarTuple]
    change E (inverseFourierPhaseLogAction r (p₁ a) (rho i) f) = 0
    rw [inverseFourierPhaseFrobeniusAmplitude_equation r ν (p₁ a) (hDeg a) (hPReg a) i.2, map_zero]
  · intro c hc j
    let t (i : I) := c (e i)
    have h := (Equiv.sum_comp e (fun j => c j •
      (AddMonoidAlgebra.single (phase (e.symm j)) (v (e.symm j)) : LaurentLattice (Fin m) B))).trans hc
    simp only [Equiv.symm_apply_apply] at h
    have hZero := phaseRamifiedFrobenius_relation_eq_zero q hq phase s k
      (fun i => S i.1.val) rho hIndex t h
    simpa only [t, Equiv.apply_symm_apply] using hZero (e.symm j)

end EValuesFactorization
