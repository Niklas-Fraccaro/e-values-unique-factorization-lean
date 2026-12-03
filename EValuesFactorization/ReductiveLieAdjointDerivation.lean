import EValuesFactorization.KillingMatrixNormalizerInner
import Mathlib.Algebra.Lie.Quotient

/-! Infinitesimal conjugation descends through a stable Lie quotient and
restricts to its actual semisimple derived ideal. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

variable {k L R ι : Type*} [Field k]
  [LieRing L] [LieAlgebra k L] [LieRing R] [LieAlgebra k R]

section Matrix

variable [Fintype ι] [DecidableEq ι]

/-- A nilpotent matrix that infinitesimally normalizes a faithful Lie
representation induces a nilpotent derivation of the represented Lie
algebra. -/
theorem exists_nilpotent_lieDerivation_of_matrix_normalizer
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (hρ : Injective ρ)
    (N : Matrix ι ι k) (hN : IsNilpotent N)
    (hNorm : ∀ y : L, ⁅N, ρ y⁆ ∈ Set.range ρ) :
    ∃ D : LieDerivation k L L, IsNilpotent D.toLinearMap ∧
      ∀ y : L, ρ (D y) = ⁅N, ρ y⁆ := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective ρ.toLinearMap (LinearMap.ker_eq_bot.mpr hρ)
  let d : L →ₗ[k] L := r.comp ((LieAlgebra.ad k (Matrix ι ι k) N).comp ρ.toLinearMap)
  have hd (y : L) : ρ (d y) = ⁅N, ρ y⁆ := by
    change ρ (r ⁅N, ρ y⁆) = _
    obtain ⟨z, hz⟩ := hNorm y
    rw [← hz]
    exact congrArg ρ (DFunLike.congr_fun hr z)
  let D : LieDerivation k L L :=
    { toLinearMap := d
      leibniz' := fun y z => by
        apply hρ
        rw [hd, LieHom.map_sub, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, hd, hd,
          leibniz_lie, ← lie_skew (ρ z), sub_neg_eq_add, add_comm] }
  refine ⟨D, ?_, hd⟩
  let M := (leftAdjointDerivation k N).toLinearMap
  obtain ⟨n, hn⟩ := isNilpotent_leftAdjointDerivation_of_isNilpotent (k := k) N hN
  have hInter : M.comp ρ.toLinearMap = ρ.toLinearMap.comp d := by
    apply LinearMap.ext
    intro y
    change leftAdjointDerivation k N (ρ y) = ρ (d y)
    rw [leftAdjointDerivation_apply, hd]
  have hPower := Module.End.commute_pow_left_of_commute hInter n
  refine ⟨n, LinearMap.ext fun y => hρ ?_⟩
  have hAt := DFunLike.congr_fun hPower y
  change (M ^ n) (ρ y) = ρ ((d ^ n) y) at hAt
  rw [show M ^ n = 0 from hn, LinearMap.zero_apply] at hAt
  exact hAt.symm.trans (map_zero ρ.toLinearMap).symm

end Matrix

/-- Descend a Lie derivation through a surjective Lie map whose kernel is
stable under it. The descended derivation preserves nilpotence. -/
theorem exists_lieDerivation_factor_of_stable_kernel
    (q : L →ₗ⁅k⁆ R) (hq : Surjective q) (D : LieDerivation k L L)
    (hD : IsNilpotent D.toLinearMap) (hKer : ∀ x : L, q x = 0 → q (D x) = 0) :
    ∃ δ : LieDerivation k R R, IsNilpotent δ.toLinearMap ∧ ∀ x : L, δ (q x) = q (D x) := by
  let e := q.toLinearMap.quotKerEquivOfSurjective hq
  let w := q.toLinearMap.comp D.toLinearMap
  have hK : q.ker.toSubmodule ≤ LinearMap.ker w := by
    intro x hx
    exact LinearMap.mem_ker.mpr (hKer x (LieHom.mem_ker.mp hx))
  let g := (q.ker.toSubmodule.liftQ w hK).comp e.symm.toLinearMap
  have hg (x : L) : g (q x) = q (D x) := by
    change q.ker.toSubmodule.liftQ w hK (e.symm (e (Submodule.Quotient.mk x))) = _
    rw [e.symm_apply_apply]
    rfl
  let δ : LieDerivation k R R :=
    { toLinearMap := g
      leibniz' := fun y z => by
        obtain ⟨a, rfl⟩ := hq y
        obtain ⟨b, rfl⟩ := hq z
        rw [← q.map_lie, hg, hg, hg, LieDerivation.apply_lie_eq_sub, LieHom.map_sub,
          LieHom.map_lie, LieHom.map_lie] }
  refine ⟨δ, ?_, hg⟩
  obtain ⟨n, hn⟩ := hD
  have hInter : g.comp q.toLinearMap = q.toLinearMap.comp D.toLinearMap := LinearMap.ext hg
  have hPow := Module.End.commute_pow_left_of_commute hInter n
  refine ⟨n, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hq y
  have hAt := DFunLike.congr_fun hPow x
  change (g ^ n) (q x) = q ((D.toLinearMap ^ n) x) at hAt
  rw [hn, LinearMap.zero_apply] at hAt
  exact hAt.trans (LieHom.map_zero q)

/-- Lie derivations preserve the first derived ideal. -/
theorem lieDerivation_mem_derivedSeries (D : LieDerivation k L L)
    (y : L) (hy : y ∈ derivedSeries k L 1) : D y ∈ derivedSeries k L 1 := by
  let I := derivedSeries k L 1
  have hI : I.toSubmodule = Submodule.span k {⁅a, b⁆ | (a : L) (b : L)} := by
    change (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ : LieIdeal k L).toSubmodule = _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1
    ext z
    simp only [Set.mem_setOf_eq, LieSubmodule.mem_top, exists_const, true_and]
  have hbr (a b : L) : ⁅a, b⁆ ∈ I := LieSubmodule.lie_mem_lie
    (LieSubmodule.mem_top a : a ∈ (⊤ : LieIdeal k L))
    (LieSubmodule.mem_top b : b ∈ (⊤ : LieIdeal k L))
  have hy' : y ∈ Submodule.span k {⁅a, b⁆ | (a : L) (b : L)} :=
    hI ▸ (show y ∈ I.toSubmodule from hy)
  refine Submodule.span_induction (p := fun z _ => D z ∈ I) ?_ ?_ ?_ ?_ hy'
  · rintro _ ⟨a, b, rfl⟩
    rw [D.apply_lie_eq_sub]
    exact I.sub_mem (hbr a (D b)) (hbr b (D a))
  · simpa only [map_zero] using I.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact I.add_mem ha hb
  · intro t a _ ha
    rw [map_smul]
    exact I.smul_mem t ha

/-- Restriction of a Lie derivation to the actual first derived ideal. -/
def lieDerivationDerivedRestriction (D : LieDerivation k L L) :
    LieDerivation k (derivedSeries k L 1) (derivedSeries k L 1) where
  toLinearMap := (D.toLinearMap.comp (derivedSeries k L 1).incl.toLinearMap).codRestrict
    (derivedSeries k L 1).toSubmodule fun x => lieDerivation_mem_derivedSeries D x.val x.property
  leibniz' x y := Subtype.ext (D.apply_lie_eq_sub x.val y.val)

theorem lieDerivationDerivedRestriction_nilpotent (D : LieDerivation k L L)
    (hD : IsNilpotent D.toLinearMap) :
    IsNilpotent (lieDerivationDerivedRestriction D).toLinearMap := by
  let I := derivedSeries k L 1
  let d := (lieDerivationDerivedRestriction D).toLinearMap
  let m := I.incl.toLinearMap
  have hInter : D.toLinearMap.comp m = m.comp d := rfl
  obtain ⟨n, hn⟩ := hD
  have hp := Module.End.commute_pow_left_of_commute hInter n
  refine ⟨n, LinearMap.ext fun y => Subtype.ext ?_⟩
  have h := DFunLike.congr_fun hp y
  change ((D.toLinearMap ^ n) y.val) = ((d ^ n) y).val at h
  rw [hn, LinearMap.zero_apply] at h
  exact h.symm

/-- A Killing ideal complementary to the center of the reductive Lie
algebra is its literal first derived ideal. -/
theorem reductiveDerived_eq_killingComplement [CharZero k] [IsAlgClosed k] [FiniteDimensional k L]
    (S : LieIdeal k L) [IsKilling k S] (hS : IsCompl S (center k L)) :
    derivedSeries k L 1 = S := by
  apply le_antisymm
  · change ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ ≤ S
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro a _ b _
    have ha : a ∈ S ⊔ center k L := hS.sup_eq_top ▸ LieSubmodule.mem_top a
    obtain ⟨x, hx, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ a).mp ha
    have hZ : ⁅z, b⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L z).mp hz b, neg_zero]
    rw [add_lie, hZ, add_zero, ← lie_skew]
    exact S.neg_mem (S.lie_mem hx)
  · letI : FiniteDimensional k S := FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
    intro a ha
    apply LieIdeal.derivedSeries_map_le (f := S.incl) 1
    exact LieIdeal.mem_map (f := S.incl) (show (⟨a, ha⟩ : S) ∈ derivedSeries k S 1 by
      rw [derivedSeries_eq_top_of_semisimple]
      exact LieSubmodule.mem_top _)

end

end EValuesFactorization
