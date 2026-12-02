import EValuesFactorization.TateDiskUnits
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

/-! Bounded quotient and remainder operators for distinguished polynomials
on a closed Tate disk. -/

noncomputable section

namespace EValuesFactorization

open Polynomial NNReal IsUltrametricDist

variable {K : Type*} [NormedField K]

private theorem gaussNNNorm_X_pow (r : ℝ≥0) (n : ℕ) :
    gaussNNNorm r (X ^ n : K[X]) = r ^ n := by
  rw [Polynomial.X_pow_eq_monomial, gaussNNNorm,
    Polynomial.support_monomial _ (one_ne_zero : (1 : K) ≠ 0)]
  simp

private theorem gaussNNNorm_sub_le_max [IsUltrametricDist K] (r : ℝ≥0) (p q : K[X]) :
    gaussNNNorm r (p - q) ≤ max (gaussNNNorm r p) (gaussNNNorm r q) := by
  simpa only [sub_eq_add_neg, gaussNNNorm_neg] using gaussNNNorm_add_le_max r p (-q)

/-- Weighted Gauss division by a monic polynomial whose leading coefficient
attains its Gauss norm gives bounded quotient and remainder. -/
theorem gaussNNNorm_div_mod_by_monic [IsUltrametricDist K] {r : ℝ≥0} (hr : 0 < r)
    {q : K[X]} (hq : q.Monic) (hqNorm : gaussNNNorm r q = r ^ q.natDegree) :
    ∀ p : K[X], gaussNNNorm r (p /ₘ q) * r ^ q.natDegree ≤ gaussNNNorm r p ∧
      gaussNNNorm r (p %ₘ q) ≤ gaussNNNorm r p
  | p => by
    classical
    by_cases hp : q.degree ≤ p.degree ∧ p ≠ 0
    · let z := C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)
      let a := p - q * z
      have _wf : a.degree < p.degree := Polynomial.div_wf_lemma hp hq
      have ih := gaussNNNorm_div_mod_by_monic hr hq hqNorm a
      have hNat : q.natDegree ≤ p.natDegree := Polynomial.natDegree_le_natDegree hp.1
      have hz : gaussNNNorm r z * r ^ q.natDegree ≤ gaussNNNorm r p := by
        rw [show z = C p.leadingCoeff * X ^ (p.natDegree - q.natDegree) from rfl,
          gaussNNNorm_mul hr, gaussNNNorm_C, gaussNNNorm_X_pow, mul_assoc, ← pow_add,
          Nat.sub_add_cancel hNat]
        exact gaussNNNorm_coeff_le r p p.natDegree
      have hStep : gaussNNNorm r a ≤ gaussNNNorm r p := by
        apply (gaussNNNorm_sub_le_max r p (q * z)).trans
        apply max_le le_rfl
        rw [gaussNNNorm_mul hr, hqNorm, mul_comm]
        exact hz
      have hAux : Polynomial.divModByMonicAux p hq =
          (z + (Polynomial.divModByMonicAux a hq).1, (Polynomial.divModByMonicAux a hq).2) := by
        rw [Polynomial.divModByMonicAux, dif_pos hp]
      have hDiv : p /ₘ q = z + (a /ₘ q) := by
        simp only [Polynomial.divByMonic, dif_pos hq, hAux]
      have hRem : p %ₘ q = a %ₘ q := by
        simp only [Polynomial.modByMonic, dif_pos hq, hAux]
      refine ⟨?_, hRem.symm ▸ ih.2.trans hStep⟩
      rw [hDiv]
      apply (mul_le_mul' (gaussNNNorm_add_le_max r z (a /ₘ q)) le_rfl).trans
      rw [max_mul_of_nonneg _ _ (zero_le _)]
      exact max_le hz (ih.1.trans hStep)
    · have hAux : Polynomial.divModByMonicAux p hq = (0, p) := by
        rw [Polynomial.divModByMonicAux]
        simp only [hp, dite_false]
      change gaussNNNorm r (p /ₘ q) * r ^ q.natDegree ≤ gaussNNNorm r p ∧
        gaussNNNorm r (p %ₘ q) ≤ gaussNNNorm r p
      simp [Polynomial.divByMonic, Polynomial.modByMonic, hq, hAux]
termination_by p => p

namespace TateDisk

open UniformSpace.Completion

variable [IsUltrametricDist K] {r : ℝ≥0} [Fact (0 < r)]

/-- A polynomial viewed as a function on the fixed-radius completed disk. -/
def ofPolynomial : K[X] →ₐ[K] TateDisk K r where
  toRingHom := (coeRingHom : GaussPolynomial K r →+* TateDisk K r)
  commutes' _ := rfl

@[simp] theorem nnnorm_ofPolynomial (p : K[X]) :
    ‖ofPolynomial (r := r) p‖₊ = gaussNNNorm r p :=
  NNReal.eq (norm_coe (show GaussPolynomial K r from p))

private def polynomialQuotient (q : K[X]) (hq : q.Monic) :
    GaussPolynomial K r →+ GaussPolynomial K r where
  toFun p := (p : K[X]) /ₘ q
  map_zero' := Polynomial.zero_divByMonic q
  map_add' p₁ p₂ := by
    change ((p₁ + p₂ : K[X]) /ₘ q) = p₁ /ₘ q + p₂ /ₘ q
    refine (Polynomial.div_modByMonic_unique _ (p₁ %ₘ q + p₂ %ₘ q) hq ⟨?_, ?_⟩).1
    · rw [mul_add, add_add_add_comm]
      rw [Polynomial.modByMonic_add_div _ hq, Polynomial.modByMonic_add_div _ hq]
    · exact (Polynomial.degree_add_le _ _).trans_lt <|
        max_lt (Polynomial.degree_modByMonic_lt _ hq) (Polynomial.degree_modByMonic_lt _ hq)

private def polynomialRemainder (q : K[X]) : GaussPolynomial K r →+ GaussPolynomial K r :=
  (Polynomial.modByMonicHom q).toAddMonoidHom

private theorem polynomialQuotient_lipschitz {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) :
    LipschitzWith (r ^ q.natDegree)⁻¹ (polynomialQuotient (r := r) q hq) := by
  apply LipschitzWith.of_dist_le_mul
  intro p₁ p₂
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  let p : K[X] := p₁ - p₂
  change (gaussNNNorm r (p /ₘ q) : ℝ) ≤
    (↑((r ^ q.natDegree)⁻¹ : ℝ≥0) : ℝ) * (gaussNNNorm r p : ℝ)
  have h := (gaussNNNorm_div_mod_by_monic Fact.out hq hqNorm p).1
  have hPos : 0 < r ^ q.natDegree := pow_pos Fact.out _
  have h' : gaussNNNorm r (p /ₘ q) ≤ (r ^ q.natDegree)⁻¹ * gaussNNNorm r p := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hPos]
    exact h
  exact_mod_cast h'

private theorem polynomialRemainder_lipschitz {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) :
    LipschitzWith 1 (polynomialRemainder (r := r) q) := by
  apply LipschitzWith.of_dist_le_mul
  intro p₁ p₂
  rw [dist_eq_norm, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul]
  let p : K[X] := p₁ - p₂
  change (gaussNNNorm r (p %ₘ q) : ℝ) ≤ (gaussNNNorm r p : ℝ)
  exact_mod_cast (gaussNNNorm_div_mod_by_monic Fact.out hq hqNorm p).2

/-- The quotient operator of a distinguished polynomial on the completed disk. -/
def quotientByDistinguished {q : K[X]} (hq : q.Monic) : TateDisk K r → TateDisk K r :=
  UniformSpace.Completion.map (polynomialQuotient (r := r) q hq)

/-- The remainder operator of a distinguished polynomial on the completed disk. -/
def remainderByDistinguished (q : K[X]) : TateDisk K r → TateDisk K r :=
  UniformSpace.Completion.map (polynomialRemainder (r := r) q)

theorem quotientByDistinguished_lipschitz {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) :
    LipschitzWith (r ^ q.natDegree)⁻¹ (quotientByDistinguished (r := r) hq) :=
  (polynomialQuotient_lipschitz hq hqNorm).completion_map

theorem remainderByDistinguished_lipschitz {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) :
    LipschitzWith 1 (remainderByDistinguished (r := r) q) :=
  (polynomialRemainder_lipschitz hq hqNorm).completion_map

/-- The quotient and remainder on a completed disk satisfy the division identity. -/
theorem remainderByDistinguished_add_mul_quotient {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) (x : TateDisk K r) :
    remainderByDistinguished q x +
      ofPolynomial q * quotientByDistinguished hq x = x := by
  have hQ := (quotientByDistinguished_lipschitz (r := r) hq hqNorm).continuous
  have hR := (remainderByDistinguished_lipschitz (r := r) hq hqNorm).continuous
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (hR.add (continuous_const.mul hQ)) continuous_id
  | ih p =>
      change remainderByDistinguished q (↑p : TateDisk K r) +
        (↑(show GaussPolynomial K r from q) : TateDisk K r) * quotientByDistinguished hq (↑p) =
          (↑p : TateDisk K r)
      rw [remainderByDistinguished,
        map_coe (polynomialRemainder_lipschitz hq hqNorm).uniformContinuous,
        quotientByDistinguished, map_coe (polynomialQuotient_lipschitz hq hqNorm).uniformContinuous,
        ← coe_mul, ← coe_add]
      exact congrArg ((↑) : GaussPolynomial K r → TateDisk K r)
        (Polynomial.modByMonic_add_div (p : K[X]) hq)

section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

/-- The remainder on the completed disk is a polynomial of strictly lower degree. -/
theorem remainderByDistinguished_isPolynomial {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) (x : TateDisk K r) :
    ∃ p : K[X], p.degree < q.degree ∧ ofPolynomial p = remainderByDistinguished q x := by
  let low := (Polynomial.degreeLT K q.natDegree).map
    (ofPolynomial (K := K) (r := r)).toLinearMap
  haveI : FiniteDimensional K (Polynomial.degreeLT K q.natDegree) :=
    FiniteDimensional.of_injective (Polynomial.degreeLTEquiv K q.natDegree).toLinearMap
      (Polynomial.degreeLTEquiv K q.natDegree).injective
  suffices hx : remainderByDistinguished q x ∈ low by
    obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp hx
    exact ⟨p, (Polynomial.degree_eq_natDegree hq.ne_zero).symm ▸ Polynomial.mem_degreeLT.mp hp, he⟩
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact (Submodule.closed_of_finiteDimensional low).preimage
        (remainderByDistinguished_lipschitz (r := r) hq hqNorm).continuous
  | ih p =>
      rw [remainderByDistinguished, map_coe (polynomialRemainder_lipschitz hq hqNorm).uniformContinuous]
      refine Submodule.mem_map.mpr ⟨(p : K[X]) %ₘ q, Polynomial.mem_degreeLT.mpr ?_, rfl⟩
      rw [← Polynomial.degree_eq_natDegree hq.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hq

private theorem exists_fixed_division_of_small_perturbation {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) {g : TateDisk K r}
    (hg : ‖g‖₊ < r ^ q.natDegree) (x : TateDisk K r) :
    ∃ (y : TateDisk K r) (p : K[X]), p.degree < q.degree ∧
      ofPolynomial p + (ofPolynomial q + g) * y = x ∧
      quotientByDistinguished hq (x - y * g) = y := by
  let F (y : TateDisk K r) : TateDisk K r := quotientByDistinguished hq (x - y * g)
  have hPow : 0 < r ^ q.natDegree := pow_pos Fact.out _
  have hContract : ContractingWith ((r ^ q.natDegree)⁻¹ * ‖g‖₊) F := by
    constructor
    · rw [mul_comm, ← div_eq_mul_inv, div_lt_one hPow]
      exact hg
    · apply LipschitzWith.of_dist_le_mul
      intro y z
      have hDist : dist (x - y * g) (x - z * g) = ‖g‖ * dist y z := by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← sub_mul,
          TateDisk.norm_mul, norm_sub_rev, mul_comm]
      have h := (quotientByDistinguished_lipschitz hq hqNorm).dist_le_mul (x - y * g) (x - z * g)
      simpa only [F, hDist, NNReal.coe_mul, coe_nnnorm, mul_assoc] using h
  let y := hContract.fixedPoint F
  have hy : quotientByDistinguished hq (x - y * g) = y := hContract.fixedPoint_isFixedPt
  obtain ⟨p, hp, hpRep⟩ := remainderByDistinguished_isPolynomial hq hqNorm (x - y * g)
  have h := remainderByDistinguished_add_mul_quotient hq hqNorm (x - y * g)
  rw [hy, ← hpRep] at h
  refine ⟨y, p, hp, ?_, hy⟩
  rw [add_mul, ← add_assoc, h, mul_comm g y, sub_add_cancel]

/-- Division with a polynomial remainder survives a strictly smaller Gauss perturbation
of the distinguished monic divisor. -/
theorem exists_division_of_small_perturbation {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) {g : TateDisk K r}
    (hg : ‖g‖₊ < r ^ q.natDegree) (x : TateDisk K r) :
    ∃ (y : TateDisk K r) (p : K[X]), p.degree < q.degree ∧
      ofPolynomial p + (ofPolynomial q + g) * y = x := by
  obtain ⟨y, p, hp, h, _⟩ := exists_fixed_division_of_small_perturbation hq hqNorm hg x
  exact ⟨y, p, hp, h⟩

private theorem quotientByDistinguished_self {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) :
    quotientByDistinguished hq (ofPolynomial q : TateDisk K r) = 1 := by
  change UniformSpace.Completion.map (polynomialQuotient (r := r) q hq)
    (↑(show GaussPolynomial K r from q)) = 1
  rw [map_coe (polynomialQuotient_lipschitz hq hqNorm).uniformContinuous]
  have h : q /ₘ q = 1 := by
    simpa only [mul_one] using (Polynomial.mul_divByMonic_cancel_left (1 : K[X]) hq)
  exact congrArg ((↑) : GaussPolynomial K r → TateDisk K r) h

omit [CompleteSpace K] in
private theorem exists_monicPolynomial_close_to_polynomial {p : K[X]} (hp : p ≠ 0) :
    ∃ (c : K) (q : K[X]), c ≠ 0 ∧ q.Monic ∧ q.natDegree ≤ p.natDegree ∧
      gaussNNNorm r q = r ^ q.natDegree ∧
      gaussNNNorm r (p - C c * q) < gaussNNNorm r p ∧
      ‖c‖₊ * r ^ q.natDegree = gaussNNNorm r p := by
  have hGauss : 0 < gaussNNNorm r p :=
    pos_iff_ne_zero.mpr fun h => hp (eq_zero_of_gaussNNNorm_eq_zero Fact.out h)
  obtain ⟨d, hd, hdMax⟩ := greatest_maximal_gauss_coefficient (r := r) Fact.out hp
  let c := p.coeff d
  change ‖c‖₊ * r ^ d = gaussNNNorm r p at hd
  have hc : c ≠ 0 := by
    intro h
    rw [h, nnnorm_zero, zero_mul] at hd
    exact (ne_of_gt hGauss) hd.symm
  let P := truncatePolynomial p d
  have hCoeff : P.coeff d = c := by simp [P, c]
  have hDegree : P.natDegree = d := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp [P, Nat.not_le_of_gt hi]
    · exact Polynomial.le_natDegree_of_ne_zero (hCoeff.symm ▸ hc)
  let q := C c⁻¹ * P
  have hqDegree : q.natDegree = d := by
    rw [show q = C c⁻¹ * P from rfl, Polynomial.natDegree_C_mul (inv_ne_zero hc), hDegree]
  have hq : q.Monic := by
    show q.leadingCoeff = 1
    rw [show q = C c⁻¹ * P from rfl, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, hDegree, hCoeff, inv_mul_cancel₀ hc]
  have hScale : C c * q = P := by
    rw [show q = C c⁻¹ * P from rfl, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hPrefixNorm : gaussNNNorm r P = gaussNNNorm r p := by
    apply le_antisymm (gaussNNNorm_truncatePolynomial_le _ _ _)
    rw [← hd, ← hCoeff]
    exact gaussNNNorm_coeff_le _ _ _
  have hNorm : gaussNNNorm r q = r ^ q.natDegree := by
    rw [show q = C c⁻¹ * P from rfl, gaussNNNorm_mul Fact.out, gaussNNNorm_C, nnnorm_inv,
      hPrefixNorm, ← hd, ← mul_assoc, inv_mul_cancel₀ (nnnorm_ne_zero_iff.mpr hc), one_mul]
    exact congrArg (r ^ ·) hqDegree.symm
  refine ⟨c, q, hc, hq, ?_, hNorm, ?_, ?_⟩
  · rw [hqDegree]
    exact Polynomial.le_natDegree_of_ne_zero hc
  · rw [hScale]
    exact gaussNNNorm_sub_truncatePolynomial_lt hGauss hdMax
  · simpa only [hqDegree] using hd

omit [CompleteSpace K] in
private theorem exists_distinguished_approximation_near {x : TateDisk K r} {p : K[X]}
    (hClose : ‖x - ofPolynomial p‖₊ < ‖x‖₊) :
    ∃ (c : K) (q : K[X]) (g : TateDisk K r), c ≠ 0 ∧ q.Monic ∧ q.natDegree ≤ p.natDegree ∧
      gaussNNNorm r q = r ^ q.natDegree ∧ ‖g‖₊ < r ^ q.natDegree ∧
      x = algebraMap K (TateDisk K r) c * (ofPolynomial q + g) := by
  have hNorm : ‖ofPolynomial (r := r) p‖₊ = ‖x‖₊ := by
    by_contra hNe
    have hDiff : ‖x‖ ≠ ‖-ofPolynomial (r := r) p‖ := by
      intro h
      apply hNe
      exact NNReal.eq (by simpa only [norm_neg] using h.symm)
    have hMax := norm_add_eq_max_of_norm_ne_norm hDiff
    rw [← sub_eq_add_neg, norm_neg] at hMax
    have hCloseReal : ‖x - ofPolynomial p‖ < ‖x‖ := by exact_mod_cast hClose
    rw [hMax] at hCloseReal
    exact (not_lt_of_ge (le_max_left _ _)) hCloseReal
  have hGauss : gaussNNNorm r p = ‖x‖₊ := (nnnorm_ofPolynomial p).symm.trans hNorm
  have hp : p ≠ 0 := by
    intro h
    simp only [h, map_zero, sub_zero, lt_self_iff_false] at hClose
  obtain ⟨c, q, hc, hq, hDeg, hqNorm, hTail, hcNorm⟩ :=
    exists_monicPolynomial_close_to_polynomial (r := r) hp
  let g := algebraMap K (TateDisk K r) c⁻¹ * x - ofPolynomial q
  have hFactor : algebraMap K (TateDisk K r) c * (ofPolynomial q + g) = x := by
    have hSum : ofPolynomial q + g = algebraMap K (TateDisk K r) c⁻¹ * x := by
      dsimp [g]
      abel
    rw [hSum, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  refine ⟨c, q, g, hc, hq, hDeg, hqNorm, ?_, hFactor.symm⟩
  have hOfC : ofPolynomial (K := K) (r := r) (C c) = algebraMap K (TateDisk K r) c :=
    (ofPolynomial (K := K) (r := r)).commutes c
  have hScaled : algebraMap K (TateDisk K r) c * g =
      (x - ofPolynomial p) + ofPolynomial (p - C c * q) := by
    rw [map_sub, map_mul, hOfC]
    calc
      algebraMap K (TateDisk K r) c * g = x - algebraMap K (TateDisk K r) c * ofPolynomial q := by
        rw [← hFactor, mul_add, add_sub_cancel_left]
      _ = (x - ofPolynomial p) + (ofPolynomial p -
          algebraMap K (TateDisk K r) c * ofPolynomial q) := by abel
  have hBound : ‖algebraMap K (TateDisk K r) c * g‖₊ < ‖x‖₊ := by
    rw [hScaled]
    apply (nnnorm_add_le_max _ _).trans_lt
    apply max_lt hClose
    simpa only [nnnorm_ofPolynomial, ← hGauss] using hTail
  have hMul : ‖algebraMap K (TateDisk K r) c * g‖₊ = ‖c‖₊ * ‖g‖₊ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm, coe_nnnorm, TateDisk.norm_mul]
    rw [← hOfC]
    exact congrArg (fun a : ℝ≥0 => (a : ℝ) * ‖g‖) ((nnnorm_ofPolynomial (C c)).trans (gaussNNNorm_C r c))
  rw [hMul, ← hGauss, ← hcNorm] at hBound
  exact lt_of_mul_lt_mul_left' hBound

omit [CompleteSpace K] in
/-- Every nonzero disk function has a distinguished polynomial approximation after
scaling by a nonzero constant. -/
theorem exists_distinguished_approximation {x : TateDisk K r} (hx : x ≠ 0) :
    ∃ (c : K) (q : K[X]) (g : TateDisk K r), c ≠ 0 ∧ q.Monic ∧
      gaussNNNorm r q = r ^ q.natDegree ∧ ‖g‖₊ < r ^ q.natDegree ∧
      x = algebraMap K (TateDisk K r) c * (ofPolynomial q + g) := by
  have hDense : DenseRange ((↑) : GaussPolynomial K r → TateDisk K r) := denseRange_coe
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp hDense x ‖x‖ (norm_pos_iff.mpr hx)
  have hClose : ‖x - ofPolynomial (p : K[X])‖₊ < ‖x‖₊ := by
    exact_mod_cast (show ‖x - (p : TateDisk K r)‖ < ‖x‖ by simpa only [dist_eq_norm] using hp)
  obtain ⟨c, q, g, hc, hq, _, hqNorm, hg, hFactor⟩ := exists_distinguished_approximation_near hClose
  exact ⟨c, q, g, hc, hq, hqNorm, hg, hFactor⟩

/-- Every nonzero disk function is a unit times the image of a distinguished
monic polynomial. -/
theorem exists_weierstrass_preparation {x : TateDisk K r} (hx : x ≠ 0) :
    ∃ (u : (TateDisk K r)ˣ) (P : K[X]), P.Monic ∧
      gaussNNNorm r P = r ^ P.natDegree ∧ x = (u : TateDisk K r) * ofPolynomial P := by
  obtain ⟨c, q, g, hc, hq, hqNorm, hg, hxq⟩ := exists_distinguished_approximation hx
  let a := ofPolynomial (K := K) (r := r) q
  let w := a + g
  obtain ⟨y, p, hp, hdiv, hy⟩ :=
    exists_fixed_division_of_small_perturbation hq hqNorm hg a
  let k := (r ^ q.natDegree)⁻¹ * ‖g‖₊
  have hk : k < 1 := by
    change (r ^ q.natDegree)⁻¹ * ‖g‖₊ < 1
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one (pow_pos Fact.out _)]
    exact hg
  have hyDiff : ‖y - 1‖₊ ≤ k * ‖y‖₊ := by
    have h := (quotientByDistinguished_lipschitz hq hqNorm).dist_le_mul (a - y * g) a
    rw [hy, quotientByDistinguished_self hq hqNorm, dist_eq_norm, dist_eq_norm,
      sub_sub_cancel_left, norm_neg, TateDisk.norm_mul] at h
    exact_mod_cast (show ‖y - 1‖ ≤ (k : ℝ) * ‖y‖ by
      simpa only [k, NNReal.coe_mul, coe_nnnorm, mul_assoc, mul_comm ‖g‖ ‖y‖] using h)
  have hyLe : ‖y‖₊ ≤ 1 := by
    by_contra! h
    have hMax : ‖y‖₊ ≤ max ‖y - 1‖₊ 1 := by
      simpa only [sub_add_cancel, nnnorm_one] using nnnorm_add_le_max (y - 1) (1 : TateDisk K r)
    have hd := hyDiff.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans h) hk)
    exact (not_lt_of_ge hMax) (max_lt hd h)
  have hySmall : ‖y - 1‖₊ < 1 :=
    hyDiff.trans_lt ((mul_le_mul_left' hyLe k).trans_lt (by simpa only [mul_one] using hk))
  have hyUnit : IsUnit y := by
    have h : ‖1 - y‖ < 1 := by rw [norm_sub_rev]; exact_mod_cast hySmall
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  obtain ⟨v, rfl⟩ := hyUnit
  let P := q - p
  have hP : P.Monic := hq.sub_of_left hp
  have hDegree : P.natDegree = q.natDegree :=
    natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hp)
  have hPoly : (ofPolynomial P : TateDisk K r) = w * (v : TateDisk K r) := by
    change ofPolynomial (q - p) = (ofPolynomial q + g) * (v : TateDisk K r)
    rw [map_sub, sub_eq_iff_eq_add]
    exact (hdiv.symm).trans (add_comm _ _)
  have hwNorm : ‖w‖₊ = r ^ q.natDegree := by
    have haNorm : ‖a‖₊ = r ^ q.natDegree := (nnnorm_ofPolynomial q).trans hqNorm
    have hne : ‖a‖ ≠ ‖g‖ := fun h =>
      (ne_of_gt (haNorm.symm ▸ hg))
        (NNReal.eq (show (‖a‖₊ : ℝ) = (‖g‖₊ : ℝ) from h))
    have h := norm_add_eq_max_of_norm_ne_norm hne
    change ‖w‖ = max ‖a‖ ‖g‖ at h
    have h' : ‖g‖ ≤ ‖a‖ := by exact_mod_cast (haNorm.symm ▸ hg.le)
    rw [max_eq_left h'] at h
    exact (NNReal.eq (show (‖w‖₊ : ℝ) = (‖a‖₊ : ℝ) from h)).trans haNorm
  have hvNorm : ‖(v : TateDisk K r)‖₊ = 1 := by
    have hne : ‖(1 : TateDisk K r)‖ ≠ ‖(v : TateDisk K r) - 1‖ := by
      rw [norm_one]
      exact ne_of_gt (by exact_mod_cast hySmall)
    have h := norm_add_eq_max_of_norm_ne_norm hne
    rw [add_comm, sub_add_cancel, norm_one, max_eq_left (by exact_mod_cast hySmall.le)] at h
    exact NNReal.eq h
  have hNorm : gaussNNNorm r P = r ^ P.natDegree := by
    have hMul : ‖w * (v : TateDisk K r)‖₊ = ‖w‖₊ * ‖(v : TateDisk K r)‖₊ := by
      apply NNReal.eq
      rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm, coe_nnnorm, TateDisk.norm_mul]
    rw [← nnnorm_ofPolynomial P, hPoly, hMul, hvNorm, mul_one, hwNorm, hDegree]
  let s : (TateDisk K r)ˣ := Units.map (algebraMap K (TateDisk K r)).toMonoidHom (Units.mk0 c hc)
  refine ⟨s * v⁻¹, P, hP, hNorm, ?_⟩
  calc
    x = (s : TateDisk K r) * w := hxq
    _ = (s : TateDisk K r) * (w * ((v : TateDisk K r) * (↑v⁻¹ : TateDisk K r))) := by
      rw [Units.mul_inv, mul_one]
    _ = _ := by rw [hPoly, Units.val_mul]; ring

omit [CompleteSpace K] in
private theorem remainderByDistinguished_ofPolynomial {q : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree) (p : K[X]) :
    remainderByDistinguished q (ofPolynomial p : TateDisk K r) = ofPolynomial (p %ₘ q) := by
  change UniformSpace.Completion.map (polynomialRemainder (r := r) q)
    (↑(show GaussPolynomial K r from p)) = ↑(show GaussPolynomial K r from p %ₘ q)
  exact map_coe (polynomialRemainder_lipschitz hq hqNorm).uniformContinuous p

/-- Polynomial divisibility by a distinguished monic divisor is reflected by
the analytic disk embedding. -/
theorem dvd_of_ofPolynomial_dvd_of_distinguished {q p : K[X]} (hq : q.Monic)
    (hqNorm : gaussNNNorm r q = r ^ q.natDegree)
    (h : (ofPolynomial q : TateDisk K r) ∣ ofPolynomial p) : q ∣ p := by
  have hZero (a : TateDisk K r) :
      remainderByDistinguished q ((ofPolynomial q : TateDisk K r) * a) = 0 := by
    induction a using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((remainderByDistinguished_lipschitz hq hqNorm).continuous.comp
        (continuous_const.mul continuous_id)) continuous_const
    | ih f =>
      change remainderByDistinguished q (ofPolynomial q * ofPolynomial (f : K[X])) = 0
      rw [← map_mul, remainderByDistinguished_ofPolynomial hq hqNorm,
        (modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_right q (f : K[X])), map_zero]
  obtain ⟨a, ha⟩ := h
  have hRem := hZero a
  rw [← ha, remainderByDistinguished_ofPolynomial hq hqNorm] at hRem
  apply (modByMonic_eq_zero_iff_dvd hq).mp
  apply eq_zero_of_gaussNNNorm_eq_zero (Fact.out : 0 < r)
  rw [← nnnorm_ofPolynomial (r := r) (p %ₘ q), hRem, nnnorm_zero]

/-- The one-variable disk algebra over a complete nontrivially normed
ultrametric field is a principal ideal ring. -/
theorem isPrincipalIdealRing : IsPrincipalIdealRing (TateDisk K r) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · exact ⟨⟨0, hI.trans (Submodule.span_zero_singleton _).symm⟩⟩
  have hNonzero : ∃ x ∈ I, x ≠ (0 : TateDisk K r) := by
    apply Classical.byContradiction
    intro h
    apply hI
    refine eq_bot_iff.mpr fun x hx => ?_
    have hx₀ : x = 0 := Classical.byContradiction fun hne => h ⟨x, hx, hne⟩
    change x ∈ (⊥ : Submodule (TateDisk K r) (TateDisk K r))
    rw [Submodule.mem_bot]
    exact hx₀
  let SmallDivisor (d : ℕ) : Prop :=
    ∃ (q : K[X]) (g : TateDisk K r), q.Monic ∧ q.natDegree = d ∧
      gaussNNNorm r q = r ^ q.natDegree ∧ ‖g‖₊ < r ^ q.natDegree ∧ ofPolynomial q + g ∈ I
  have mem_of_factor {x : TateDisk K r} (hx : x ∈ I) {c : K} (hc : c ≠ 0)
      {f : TateDisk K r} (hFactor : x = algebraMap K (TateDisk K r) c * f) : f ∈ I := by
    have h := I.mul_mem_left (algebraMap K (TateDisk K r) c⁻¹) hx
    rwa [hFactor, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h
  have hExists : ∃ d, SmallDivisor d := by
    obtain ⟨x, hx, hx₀⟩ := hNonzero
    obtain ⟨c, q, g, hc, hq, hqNorm, hg, hFactor⟩ := exists_distinguished_approximation hx₀
    exact ⟨q.natDegree, q, g, hq, rfl, hqNorm, hg, mem_of_factor hx hc hFactor⟩
  obtain ⟨q, g, hq, hDegree, hqNorm, hg, hMem⟩ := Nat.find_spec hExists
  refine ⟨⟨ofPolynomial q + g, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hMem)⟩⟩
  intro x hx
  obtain ⟨y, p, hLow, hDivision⟩ := exists_division_of_small_perturbation hq hqNorm hg x
  have hRemainder : ofPolynomial p ∈ I := by
    have h := I.sub_mem hx (I.mul_mem_right y hMem)
    rwa [← hDivision, add_sub_cancel_right] at h
  have hp : p = 0 := by
    by_contra hp₀
    let P : TateDisk K r := ofPolynomial p
    have hClose : ‖P - P‖₊ < ‖P‖₊ := by
      change ‖P - P‖₊ < ‖ofPolynomial (r := r) p‖₊
      rw [sub_self, nnnorm_zero, nnnorm_ofPolynomial, pos_iff_ne_zero]
      exact fun h => hp₀ (eq_zero_of_gaussNNNorm_eq_zero Fact.out h)
    obtain ⟨c, q', g', hc, hq', hDeg', hqNorm', hg', hFactor⟩ :=
      exists_distinguished_approximation_near (r := r) (p := p) hClose
    have hSmaller : q'.natDegree < Nat.find hExists := by
      rw [Polynomial.degree_eq_natDegree hp₀, Polynomial.degree_eq_natDegree hq.ne_zero,
        hDegree, Nat.cast_lt] at hLow
      exact hDeg'.trans_lt hLow
    exact Nat.find_min hExists hSmaller
      ⟨q', g', hq', rfl, hqNorm', hg', mem_of_factor hRemainder hc hFactor⟩
  change x ∈ Ideal.span {ofPolynomial q + g}
  rw [Ideal.mem_span_singleton']
  exact ⟨y, by simpa only [hp, map_zero, zero_add, mul_comm y] using hDivision⟩

/-- Inverting the disk coordinate preserves the principal ideal property. -/
theorem isPrincipalIdealRing_laurent (L : Type*) [CommRing L] [Algebra (TateDisk K r) L]
    [IsLocalization.Away (coordinate (K := K) r) L] : IsPrincipalIdealRing L := by
  letI := isPrincipalIdealRing (K := K) (r := r)
  constructor
  intro J
  let f := algebraMap (TateDisk K r) L
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (Ideal.comap f J)).principal
  refine ⟨⟨f a, ?_⟩⟩
  calc
    J = Ideal.map f (Ideal.comap f J) :=
      (IsLocalization.map_comap (Submonoid.powers (coordinate (K := K) r)) L J).symm
    _ = Ideal.span {f a} := by
      change J.comap f = Ideal.span {a} at ha
      rw [ha, Ideal.map_span, Set.image_singleton]

theorem isDomain_laurent (L : Type*) [CommRing L] [Algebra (TateDisk K r) L]
    [IsLocalization.Away (coordinate (K := K) r) L] : IsDomain L := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (TateDisk K r) (S := L)
    (M := Submonoid.powers (coordinate (K := K) r))
  intro x hx
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (coordinate_prime (K := K) r).ne_zero)

/-- The Tate–Laurent algebra with a polynomial logarithm variable is factorial. -/
theorem uniqueFactorizationMonoid_laurentLog (L : Type*) [CommRing L]
    [Algebra (TateDisk K r) L] [IsLocalization.Away (coordinate (K := K) r) L] :
    letI := isDomain_laurent (K := K) (r := r) L
    UniqueFactorizationMonoid L[X] := by
  letI := isDomain_laurent (K := K) (r := r) L
  letI := isPrincipalIdealRing_laurent (K := K) (r := r) L
  infer_instance

end

end TateDisk

end EValuesFactorization
