import EValuesFactorization.GeometricIntegrality
import WideE.GaloisInflation
import Mathlib.Tactic.Group

/-! A translate centered in the open opposite Borel cell is dense. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

variable {k H A C : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]

local notation "G" => (H →ₐ[k] k)

/-- In the actual principal open, a translated opposite Borel orbit
separates all regular functions. -/
theorem eq_zero_of_vanishing_on_open_borelOrbit (b : H) (hb : b ≠ 0)
    (l : H →ₐ[k] A) (v : G) (r : H →ₐ[k] C) :
    letI : Group G := hopfPointGroup
    ∀ Bneg Bpos : Subgroup G,
      (∀ u ∈ Bneg, ∃ p : A →ₐ[k] k, p.comp l = u) →
      (∀ u ∈ Bpos, ∃ p : C →ₐ[k] k, p.comp r = u) →
      (∀ p : G, p b ≠ 0 → ∃ q ∈ Bneg, ∃ u ∈ Bpos, p = q * u) →
      (∃ q ∈ Bneg, ∃ u ∈ Bpos, v = q * u) →
      ∀ a : H, (∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k, (p.comp l * v * q.comp r : G) a = 0) →
        a = 0 := by
  letI : Group G := hopfPointGroup
  change ∀ Bneg Bpos : Subgroup G,
      (∀ u ∈ Bneg, ∃ p : A →ₐ[k] k, p.comp l = u) →
      (∀ u ∈ Bpos, ∃ p : C →ₐ[k] k, p.comp r = u) →
      (∀ p : G, p b ≠ 0 → ∃ q ∈ Bneg, ∃ u ∈ Bpos, p = q * u) →
      (∃ q ∈ Bneg, ∃ u ∈ Bpos, v = q * u) →
      ∀ a : H, (∀ p : A →ₐ[k] k, ∀ q : C →ₐ[k] k, (p.comp l * v * q.comp r : G) a = 0) →
        a = 0
  intro Bneg Bpos hL hR hOpen hV a ha
  by_contra ha₀
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (mul_ne_zero hb ha₀)
  rw [map_mul] at hp
  obtain ⟨x, hx, y, hy, hp'⟩ := hOpen p (mul_ne_zero_iff.mp hp).1
  obtain ⟨x₀, hx₀, y₀, hy₀, hv⟩ := hV
  obtain ⟨pL, hpl⟩ := hL (x * x₀⁻¹) (Bneg.mul_mem hx (Bneg.inv_mem hx₀))
  obtain ⟨pR, hpr⟩ := hR (y₀⁻¹ * y) (Bpos.mul_mem (Bpos.inv_mem hy₀) hy)
  have hEq : pL.comp l * v * pR.comp r = p := by
    rw [hpl, hpr, hv, hp']
    group
  exact (mul_ne_zero_iff.mp hp).2 (hEq ▸ ha pL pR)

end

end EValuesFactorization
