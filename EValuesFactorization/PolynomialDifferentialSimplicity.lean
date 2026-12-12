import EValuesFactorization.DerivationEtaleExtension
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Differential simplicity of localizations of polynomial algebras in characteristic zero. -/

namespace EValuesFactorization

noncomputable section

open MvPolynomial

private theorem coeff_pderiv_succ {k ι : Type} [Field k] (i : ι) (m : ι →₀ ℕ)
    (p : MvPolynomial ι k) :
    coeff m (pderiv i p) = (m i + 1 : ℕ) * coeff (m + Finsupp.single i 1) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases hn : n i = 0
    · have hne : n ≠ m + Finsupp.single i 1 := by
        intro h
        have hi := congrArg (fun s : ι →₀ ℕ => s i) h
        simp [hn] at hi
      simp [hn, hne]
    · have he := Finsupp.sub_add_single_one_cancel (i := i) hn
      by_cases h : n = m + Finsupp.single i 1
      · have hm : n - Finsupp.single i 1 = m := by rw [h, add_tsub_cancel_right]
        simp [h, hm, mul_comm]
      · have hm : n - Finsupp.single i 1 ≠ m := fun e => h (he.symm.trans (congrArg (· + _) e))
        simp [h, hm]

private theorem exponentSum_succ {ι : Type} [Fintype ι] (m : ι →₀ ℕ) (i : ι) :
    (m + Finsupp.single i 1).sum (fun _ n => n) = m.sum (fun _ n => n) + 1 := by
  classical
  simp [Finsupp.sum_fintype, Finset.sum_add_distrib, Finsupp.single_apply]

private theorem totalDegree_pderiv_add_one_le {k ι : Type} [Field k] [CharZero k] [Fintype ι]
    (p : MvPolynomial ι k) (i : ι) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (pderiv i p).support
    (MvPolynomial.support_nonempty.mpr h) (fun n : ι →₀ ℕ => n.sum fun _ d => d)
  have hc : coeff (m + Finsupp.single i 1) p ≠ 0 := by
    intro hc
    exact (mem_support_iff.mp hm) (by rw [coeff_pderiv_succ, hc, mul_zero])
  have hle : (m + Finsupp.single i 1).sum (fun _ n => n) ≤ p.totalDegree :=
    Finset.le_sup (f := fun n : ι →₀ ℕ => n.sum fun _ d => d) (mem_support_iff.mpr hc)
  rwa [exponentSum_succ, ← he] at hle

private theorem polynomialIdeal_eq_bot_or_top
    {k ι : Type} [Field k] [CharZero k] [Fintype ι] (I : Ideal (MvPolynomial ι k))
    (hStable : ∀ i p, p ∈ I → pderiv i p ∈ I) : I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases h : I = ⊥
  · exact Or.inl h
  right
  obtain ⟨p, hp, h0⟩ := (Submodule.ne_bot_iff I).mp h
  let valid (n : ℕ) := ∃ q ∈ I, q ≠ 0 ∧ q.totalDegree = n
  have hex : ∃ n, valid n := ⟨p.totalDegree, p, hp, h0, rfl⟩
  obtain ⟨q, hq, hq0, hdeg⟩ := Nat.find_spec hex
  have hmin (i : ι) : pderiv i q = 0 := by
    by_contra hn
    have hle := Nat.find_min' hex ⟨pderiv i q, hStable i q hq, hn, rfl⟩
    have hlt := totalDegree_pderiv_add_one_le q i hn
    omega
  have hC : q = C (coeff 0 q) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    have hx : ∃ i, m i ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact hm (Finsupp.ext fun i => hn i)
    obtain ⟨i, hi⟩ := hx
    let m' := m - Finsupp.single i 1
    have hm' : m' + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi
    have hz := coeff_pderiv_succ i m' q
    rw [hmin, coeff_zero, hm'] at hz
    have hcast : ((m' i + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' i)
    have hcoeff : coeff m q = 0 := (mul_eq_zero.mp hz.symm).resolve_left hcast
    simp [hcoeff, coeff_C, hm, Ne.symm hm]
  have hne : coeff 0 q ≠ 0 := by
    intro hz
    exact hq0 (by rw [hC, hz, map_zero])
  apply Ideal.eq_top_of_isUnit_mem I hq
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hne).map C

/-- A nonzero ideal in any localization of a multivariate polynomial ring in
characteristic zero is the whole ring if it is stable under derivations. -/
theorem ideal_eq_bot_or_top_of_derivations_of_polynomialLocalization
    {k ι R : Type} [Field k] [CharZero k] [Fintype ι] [CommRing R] [Algebra k R]
    [Algebra (MvPolynomial ι k) R] [IsScalarTower k (MvPolynomial ι k) R]
    (S : Submonoid (MvPolynomial ι k)) [IsLocalization S R] (I : Ideal R)
    (hStable : ∀ (δ : Derivation k R R) {x : R}, x ∈ I → δ x ∈ I) : I = ⊥ ∨ I = ⊤ := by
  let P := MvPolynomial ι k
  let f := algebraMap P R
  let J := I.comap f
  letI : Algebra.FormallyEtale P R := Algebra.FormallyEtale.of_isLocalization S
  have hJ (i : ι) (p : P) (hp : p ∈ J) : pderiv i p ∈ J := by
    let d : Derivation k P R := (Algebra.linearMap P R).compDer (pderiv i)
    let δ : Derivation k R R := extendDerivationOfFormallyEtale (S := R) d
    show f (pderiv i p) ∈ I
    rw [show f (pderiv i p) = δ (f p) from (extendDerivationOfFormallyEtale_algebraMap d p).symm]
    exact hStable δ hp
  rcases polynomialIdeal_eq_bot_or_top J hJ with h0 | h1
  · left
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨a, s, rfl⟩ := IsLocalization.mk'_surjective S x
    have ha : a ∈ J := by
      change f a ∈ I
      rw [← IsLocalization.mk'_spec R a s, mul_comm]
      exact I.mul_mem_left _ hx
    have hz : a = 0 := by simpa [h0] using ha
    simp [hz]
  · right
    apply I.eq_top_iff_one.mpr
    have ho : (1 : P) ∈ J := by rw [h1]; trivial
    simpa [J] using ho

end

end EValuesFactorization
