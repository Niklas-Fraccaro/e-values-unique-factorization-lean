import EValuesFactorization.FormalPhaseDifferential
import EValuesFactorization.FractionFieldDerivation
import Mathlib.Data.Finsupp.Lex
import Mathlib.Tactic.LinearCombination

/-! The leading phase of a horizontal fraction reduces to a coefficient-field
equation whose weight is the difference of the two leading phase weights. -/

noncomputable section

namespace EValuesFactorization

variable {k B α : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [LinearOrder α]

local notation "Λ" => (α →₀ ℤ)
local notation "P" => LaurentLattice α B

private theorem phaseDerivation_support_subset (D : Derivation k B B) (w : Λ →+ k) (p : P) :
    (phaseDerivation D w p).support ⊆ p.support := by
  intro a ha
  by_contra hn
  have h : p a = 0 := Finsupp.not_mem_support_iff.mp hn
  have ha₀ : (phaseDerivation D w p) a ≠ 0 := Finsupp.mem_support_iff.mp ha
  apply ha₀
  rw [phaseDerivation_apply, h, map_zero, smul_zero, add_zero]

private theorem phaseSupport_has_max {p : P} (hp : p ≠ 0) :
    ∃ a ∈ p.support, ∀ x ∈ p.support, toLex x ≤ toLex a := by
  have h : p.support.Nonempty := by
    change (Finsupp.support p).Nonempty
    exact Finsupp.support_nonempty_iff.mpr hp
  exact Finset.exists_max_image p.support toLex h

set_option maxHeartbeats 1300000 in
private theorem phaseProduct_apply_add_of_support_le {p q : P} {a b : Λ}
    (hp : ∀ x ∈ p.support, toLex x ≤ toLex a) (hq : ∀ y ∈ q.support, toLex y ≤ toLex b) :
    (p * q) (a + b) = p a * q b := by
  classical
  simp_rw [AddMonoidAlgebra.mul_apply, Finsupp.sum]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos rfl]
  · intro y hy hn
    have hlt : toLex y < toLex b := (hq y hy).lt_of_ne (fun h => hn h)
    rw [if_neg]
    intro h
    exact (add_lt_add_left hlt (toLex a)).ne (congrArg toLex h)
  · intro hn
    rw [if_pos rfl, Finsupp.not_mem_support_iff.mp hn, mul_zero]
  · intro x hx hn
    apply Finset.sum_eq_zero
    intro y hy
    have hlt : toLex x < toLex a := (hp x hx).lt_of_ne (fun h => hn h)
    rw [if_neg]
    intro h
    exact (add_lt_add_of_lt_of_le hlt (hq y hy)).ne (congrArg toLex h)
  · intro hn
    apply Finset.sum_eq_zero
    intro y hy
    rw [Finsupp.not_mem_support_iff.mp hn, zero_mul, ite_self]

set_option maxHeartbeats 1300000 in
private theorem phaseLeadingCoefficients_of_horizontalRatio
    (D : Derivation k B B) (w : Λ →+ k) (hw : Function.Injective w)
    (hSpectrum : ∀ (c : k) (x y : B), x ≠ 0 → y ≠ 0 →
      D x * y - x * D y = algebraMap k B c * (x * y) →
      c = 0 ∧ ∃ z : k, x = algebraMap k B z * y)
    {p q : P} (h : phaseDerivation D w p * q = p * phaseDerivation D w q)
    {a b : Λ} (ha : a ∈ p.support) (hb : b ∈ q.support)
    (hap : ∀ x ∈ p.support, toLex x ≤ toLex a)
    (hbq : ∀ y ∈ q.support, toLex y ≤ toLex b) :
    a = b ∧ ∃ z : k, p a = algebraMap k B z * q b := by
  have hCoeff := congrArg (fun r : P => r (a + b)) h
  change (phaseDerivation D w p * q) (a + b) = (p * phaseDerivation D w q) (a + b) at hCoeff
  rw [phaseProduct_apply_add_of_support_le
      (fun x hx => hap x (phaseDerivation_support_subset D w p hx)) hbq,
    phaseProduct_apply_add_of_support_le
      hap (fun y hy => hbq y (phaseDerivation_support_subset D w q hy)),
    phaseDerivation_apply, phaseDerivation_apply] at hCoeff
  simp only [Algebra.smul_def] at hCoeff
  have hf : D (p a) * q b - p a * D (q b) = algebraMap k B (w b - w a) * (p a * q b) := by
    rw [map_sub]
    linear_combination hCoeff
  obtain ⟨he, z, hz⟩ :=
    hSpectrum (w b - w a) (p a) (q b) (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) hf
  exact ⟨hw (sub_eq_zero.mp he).symm, z, hz⟩

set_option maxHeartbeats 1400000 in
/-- A horizontal quotient of finite phases is scalar as soon as the
coefficient field has no new constants or nonzero linear exponentials. -/
theorem phaseNumerator_eq_scalarMul_of_horizontalRatio
    (D : Derivation k B B) (w : Λ →+ k) (hw : Function.Injective w)
    (hSpectrum : ∀ (c : k) (x y : B), x ≠ 0 → y ≠ 0 →
      D x * y - x * D y = algebraMap k B c * (x * y) →
      c = 0 ∧ ∃ z : k, x = algebraMap k B z * y)
    (p q : P) (hq : q ≠ 0) (h : phaseDerivation D w p * q = p * phaseDerivation D w q) :
    ∃ z : k, p = z • q := by
  classical
  by_cases hp : p = 0
  · exact ⟨0, hp.trans (zero_smul _ _).symm⟩
  obtain ⟨a, ha, hap⟩ := phaseSupport_has_max hp
  obtain ⟨b, hb, hbq⟩ := phaseSupport_has_max hq
  obtain ⟨hab, z, hz⟩ := phaseLeadingCoefficients_of_horizontalRatio D w hw hSpectrum h ha hb hap hbq
  refine ⟨z, ?_⟩
  let t := p - z • q
  have hZero : t b = 0 := by
    change p b - z • q b = 0
    rw [hab] at hz
    exact sub_eq_zero.mpr (hz.trans (Algebra.smul_def z (q b)).symm)
  have hT : phaseDerivation D w t * q = t * phaseDerivation D w q := by
    change phaseDerivation D w (p - z • q) * q = (p - z • q) * phaseDerivation D w q
    rw [map_sub, Derivation.map_smul, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, h]
    congr 1
    rw [mul_comm q]
  by_contra hn
  obtain ⟨a', ha', hta'⟩ :=
    phaseSupport_has_max (sub_ne_zero.mpr hn : t ≠ 0)
  have hTop := (phaseLeadingCoefficients_of_horizontalRatio D w hw hSpectrum hT ha' hb hta' hbq).1
  apply Finsupp.mem_support_iff.mp ha'
  rw [hTop]
  exact hZero

set_option maxHeartbeats 1300000 in
/-- The phase function field has no new constants when the coefficient
field satisfies the same no-exponential equation. -/
theorem exists_scalar_of_phaseFractionDerivation_eq_zero [IsDomain P]
    {F : Type*} [Field F] [Algebra P F] [IsFractionRing P F]
    [Algebra k F] [IsScalarTower k P F]
    (D : Derivation k B B) (w : Λ →+ k) (hw : Function.Injective w)
    (hSpectrum : ∀ (c : k) (x y : B), x ≠ 0 → y ≠ 0 →
      D x * y - x * D y = algebraMap k B c * (x * y) →
      c = 0 ∧ ∃ z : k, x = algebraMap k B z * y)
    (f : F) (hf : derivationFractionField (phaseDerivation D w) f = 0) :
    ∃ c : k, f = algebraMap k F c := by
  let d := phaseDerivation D w
  let dF := derivationFractionField (F := F) d
  let j := algebraMap P F
  obtain ⟨p, q, hq, hdiv⟩ := IsFractionRing.div_surjective (A := P) f
  have hq₀ : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hjq : j q ≠ 0 := by
    intro h
    exact hq₀ (IsFractionRing.injective P F (h.trans (map_zero j).symm))
  have hMul : f * j q = j p := (eq_div_iff hjq).mp hdiv.symm
  have hDer : f * j (d q) = j (d p) := by
    have h := congrArg dF hMul
    change dF (f * j q) = dF (j p) at h
    rw [dF.leibniz, show dF f = 0 from hf, derivationFractionField_algebraMap,
      derivationFractionField_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h
    exact h
  have h := calc
    j (d p * q) = (f * j (d q)) * j q := by rw [map_mul, hDer]
    _ = (f * j q) * j (d q) := by ring
    _ = j (p * d q) := by rw [hMul, map_mul]
  obtain ⟨c, hc⟩ := phaseNumerator_eq_scalarMul_of_horizontalRatio D w hw hSpectrum p q hq₀
    (IsFractionRing.injective P F h)
  refine ⟨c, ?_⟩
  apply (mul_right_cancel₀ hjq)
  rw [hMul, hc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k P F]

end EValuesFactorization
