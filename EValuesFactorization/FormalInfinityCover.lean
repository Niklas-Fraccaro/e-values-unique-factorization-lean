import EValuesFactorization.FormalCoverSection
import EValuesFactorization.FractionalBound
import EValuesFactorization.LaurentSplitBaseChange
import EValuesFactorization.LocalizedFactorial
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Kummer roots in the formal Laurent–log algebra with finitely supported phases. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped LaurentSeries Polynomial

universe u

variable {k : Type u} [Field k] {ι : Type*}

local notation "B" => (k⸨X⸩)[X]
local notation "L" => LaurentLattice ι B

/-- Ramify the Laurent coordinate, leave the logarithm fixed, and multiply
all phase exponents by the degree of the cover. -/
def formalPhasePowerCover (m : ℕ) (hm : 0 < m) :
    LaurentLattice ι B →+* LaurentLattice ι B :=
  (laurentPowerSubstitution m).toRingHom.comp
    (addMonoidAlgebraCoeffHom (ι →₀ ℤ) (Polynomial.mapRingHom (TateDisk.formalLaurentExpand k m hm)))

theorem formalPhasePowerCover_single (m : ℕ) (hm : 0 < m) (a : ι →₀ ℤ) (c : B) :
    formalPhasePowerCover m hm (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (m • a) (c.map (TateDisk.formalLaurentExpand k m hm)) := by
  unfold formalPhasePowerCover
  rw [RingHom.comp_apply, addMonoidAlgebraCoeffHom_single]
  exact Finsupp.mapDomain_single

private theorem exists_laurentLattice_unit_monomial
    {R : Type*} [CommRing R] [IsDomain R] (a : (LaurentLattice ι R)ˣ) :
    ∃ (d : ι →₀ ℤ) (c : R), IsUnit c ∧ a.val = AddMonoidAlgebra.single d c := by
  classical
  obtain ⟨d, hd⟩ := Finsupp.support_nonempty_iff.mpr a.ne_zero
  have hdiff := (laurentSupportDifferences_le_iff a.val ⊥).mp
    (laurentSupportDifferences_eq_bot_of_isUnit a.isUnit).le
  have hSingle : a.val = AddMonoidAlgebra.single d (a.val d) := by
    apply Finsupp.ext
    intro x
    by_cases hx : x = d
    · subst x
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm (show x ≠ d from hx))]
      by_contra hn
      apply hx
      exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hdiff x (Finsupp.mem_support_iff.mpr hn) d hd))
  let e := (AddMonoidAlgebra.lift R (ι →₀ ℤ) R 1).toRingHom
  have he : e a.val = a.val d := by
    nth_rw 1 [hSingle]
    change (AddMonoidAlgebra.lift R (ι →₀ ℤ) R 1) (AddMonoidAlgebra.single d (a.val d)) = a.val d
    rw [AddMonoidAlgebra.lift_single]
    simp
  exact ⟨d, a.val d, he ▸ (a.isUnit.map e), hSingle⟩

/-- Every unit in the formal algebra with phases acquires a root after
simultaneous ramification of the Laurent coordinate and the phase lattice. -/
theorem exists_formalPhaseRoot_under_powerCover [CharZero k] [IsAlgClosed k]
    (m : ℕ) (hm : 0 < m) (u : (LaurentLattice ι B)ˣ) :
    ∃ b : LaurentLattice ι B, b ^ m = formalPhasePowerCover m hm u.val := by
  obtain ⟨a, c, hc, hU⟩ := exists_laurentLattice_unit_monomial u
  obtain ⟨x, hx, hC⟩ := Polynomial.isUnit_iff.mp hc
  obtain ⟨y, hy⟩ := exists_formalLaurentRoot_under_powerCover m hm x hx.ne_zero
  refine ⟨AddMonoidAlgebra.single a (Polynomial.C y), ?_⟩
  rw [hU, formalPhasePowerCover_single, AddMonoidAlgebra.single_pow, ← hC, Polynomial.map_C,
    ← map_pow, hy]

/-- The formal algebra obtained by adjoining the logarithm and phase
variables is factorial. -/
theorem formalPhaseAlgebra_uniqueFactorizationMonoid :
    UniqueFactorizationMonoid (LaurentLattice ι B) :=
  uniqueFactorizationMonoid_of_isLocalization (R := MvPolynomial ι B) (S := LaurentLattice ι B)
    (laurentMonomialDenominators ι B)

/-- The formal phase and Laurent power cover splits a finite abelian
torsor over the given Laurent–log phase algebra. -/
theorem exists_formalPhaseSection_under_powerCover [CharZero k] [IsAlgClosed k]
    {H : Type u} {S : Type*} [CommRing H] [CommRing S] [Algebra k L] [Algebra k S]
    [Algebra L S] [IsScalarTower k L S] [HopfAlgebra k H] [Module.Finite k H]
    (T : AffineHopfTorsor k L S H)
    (hAbelian : ∀ a b : H →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    {m : ℕ} (hm : 0 < m) (hDegree : Module.finrank k H ∣ m) :
    ∃ s : S →+* L, s.comp (algebraMap L S) = formalPhasePowerCover m hm := by
  letI : UniqueFactorizationMonoid L := formalPhaseAlgebra_uniqueFactorizationMonoid
  refine exists_section_of_finiteAbelianGroup_of_unitRoots («B» := L) (A := L)
    T hAbelian hDegree (formalPhasePowerCover m hm) ?_
  intro n hn a
  obtain ⟨b, hb⟩ := exists_formalPhaseRoot_under_powerCover m hm a
  obtain ⟨e, he⟩ := hn
  refine ⟨b ^ e, ?_⟩
  rw [← pow_mul, mul_comm e n, ← he, hb]

end EValuesFactorization
