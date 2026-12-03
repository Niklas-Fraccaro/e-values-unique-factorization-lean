import EValuesFactorization.PrincipalRootHeights
import EValuesFactorization.SimpleReflectionPositive
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A Weyl permutation interchanging the signs reflects the principal Cartan element. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule WideE

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "V" => (C →ₗ[k] k)

private theorem mem_positiveRootCone_of_map_simple (b : (Φ).Base) (F : V ≃ₗ[k] V)
    (hF : ∀ i : b.support, F ((Φ).root i.val) ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (v : V) (hv : v ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    F v ∈ AddSubmonoid.closure ((Φ).root '' b.support) := by
  let cone := AddSubmonoid.closure ((Φ).root '' b.support)
  have hLe : cone ≤ cone.comap F.toLinearMap.toAddMonoidHom := by
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hF ⟨i, hi⟩
  exact hLe hv

private theorem positiveRootCone_zero_or_simple_or_sum (b : (Φ).Base)
    (v : V) (hv : v ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    v = 0 ∨ (∃ i : b.support, v = (Φ).root i.val) ∨
      ∃ x ∈ AddSubmonoid.closure ((Φ).root '' b.support),
        ∃ y ∈ AddSubmonoid.closure ((Φ).root '' b.support), x ≠ 0 ∧ y ≠ 0 ∧ v = x + y := by
  let cone := AddSubmonoid.closure ((Φ).root '' b.support)
  refine AddSubmonoid.closure_induction (motive := fun v _ =>
    v = 0 ∨ (∃ i : b.support, v = (Φ).root i.val) ∨ ∃ x ∈ cone, ∃ y ∈ cone, x ≠ 0 ∧ y ≠ 0 ∧ v = x + y)
    ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, rfl⟩
    exact Or.inr (Or.inl ⟨⟨i, hi⟩, rfl⟩)
  · exact Or.inl rfl
  · intro x y hx hy hx' hy'
    by_cases hX : x = 0
    · simpa only [hX, zero_add] using hy'
    by_cases hY : y = 0
    · simpa only [hY, add_zero] using hx'
    exact Or.inr (Or.inr ⟨x, hx, y, hy, hX, hY, rfl⟩)

set_option maxHeartbeats 2100000 in
/-- The Cartan action of an opposite Weyl representative negates the
principal Cartan element. -/
theorem cartanAction_principal_eq_neg_of_oppositeWeyl
    (b : (Φ).Base) (w : Equiv.Perm C.root) (A : C ≃ₗ[k] C)
    (hRoots : ∀ (i : C.root) (z : C), (Φ).root (w i) z = (Φ).root i (A.symm z))
    (hPos : ∀ i : C.root, (Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support) →
      -(Φ).root (w i) ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    A (principalCartanElement b) = -principalCartanElement b := by
  let cone := AddSubmonoid.closure ((Φ).root '' b.support)
  let E := A.symm.dualMap.trans (LinearEquiv.neg k : V ≃ₗ[k] V)
  have hE (i : C.root) : E ((Φ).root i) = -(Φ).root (w i) := by
    apply LinearMap.ext
    intro z
    change -((Φ).root i (A.symm z)) = -((Φ).root (w i) z)
    rw [hRoots]
  have hInv (i : C.root) : E.symm ((Φ).root i) = -(Φ).root (w.symm i) := by
    apply LinearMap.ext
    intro z
    change -((Φ).root i (A z)) = -((Φ).root (w.symm i) z)
    have he := hRoots (w.symm i) (A z)
    rw [w.apply_symm_apply, A.symm_apply_apply] at he
    rw [he]
  have hSimpleMem (i : b.support) : (Φ).root i.val ∈ cone :=
    AddSubmonoid.subset_closure ⟨i.val, i.prop, rfl⟩
  have hPosE (i : b.support) : E ((Φ).root i.val) ∈ cone := by
    rw [hE]
    exact hPos i.val (hSimpleMem i)
  have hPosInv (i : b.support) : E.symm ((Φ).root i.val) ∈ cone := by
    rw [hInv]
    rcases b.root_mem_or_neg_mem (w.symm i.val) with hp | hn
    · have h := hPos (w.symm i.val) hp
      rw [w.apply_symm_apply] at h
      exact ((Φ).ne_zero i.val (eq_zero_of_mem_positive_of_neg_mem b (hSimpleMem i) h)).elim
    · exact hn
  have hSimple (i : b.support) : ∃ j : b.support, E ((Φ).root i.val) = (Φ).root j.val := by
    rcases positiveRootCone_zero_or_simple_or_sum b _ (hPosE i) with h | h | ⟨v, hv, u, hu, hv₀, hu₀, he⟩
    · exact ((Φ).ne_zero i.val (E.injective (h.trans (map_zero E).symm))).elim
    · exact h
    have hSum : E.symm v + E.symm u = (Φ).root i.val := by
      rw [← map_add, ← he, E.symm_apply_apply]
    rcases eq_zero_or_eq_zero_of_add_eq_simpleRoot b i
        (mem_positiveRootCone_of_map_simple b E.symm hPosInv v hv)
        (mem_positiveRootCone_of_map_simple b E.symm hPosInv u hu) hSum with hz | hz
    · exact (hv₀ (E.symm.injective (hz.trans (map_zero E.symm).symm))).elim
    · exact (hu₀ (E.symm.injective (hz.trans (map_zero E.symm).symm))).elim
  let h := principalCartanElement b
  have hA : A.symm h = -h := by
    apply Module.eval_apply_injective k
    apply b.toWeightBasis.ext
    intro i
    have hBasis : b.toWeightBasis i = (Φ).root i.val := by
      unfold RootPairing.Base.toWeightBasis
      exact Basis.mk_apply _ _ i
    rw [hBasis]
    change (Φ).root i.val (A.symm h) = (Φ).root i.val (-h)
    obtain ⟨j, hj⟩ := hSimple i
    rw [hE] at hj
    have hEval := DFunLike.congr_fun hj h
    change -((Φ).root (w i.val) h) = (Φ).root j.val h at hEval
    rw [show (Φ).root j.val h = 2 from principalCartanElement_simpleRoot b j] at hEval
    rw [← hRoots, map_neg, show (Φ).root i.val h = 2 from principalCartanElement_simpleRoot b i]
    exact neg_eq_iff_eq_neg.mp hEval
  have hEq := congrArg A hA
  rw [A.apply_symm_apply, map_neg] at hEq
  exact neg_eq_iff_eq_neg.mp hEq.symm

end

end EValuesFactorization
