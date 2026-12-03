import EValuesFactorization.PrincipalRootHeights
import WideE.KostantWeightAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A lowest-weight linear coordinate singles out one negative simple root. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE

variable {k L R : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [IsKilling k L] [FiniteDimensional k L] [Ring R] [Algebra k R]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C

/-- The underlying linear subspace of a nonzero Cartan root space. -/
def rootVectorSpace (i : C.root) : Submodule k L :=
  (rootSpace C (((Φ).root i : C →ₗ[k] k) : C → k)).toSubmodule

set_option maxHeartbeats 2200000 in
/-- In a faithful associative representation one may select a single
height-one negative root direction while killing the other negative roots
and the deeper negative weight filtration. -/
theorem exists_negativeSimpleRootCoordinate
    (ρ : L →ₗ⁅k⁆ R) (hρ : Injective ρ) (b : (Φ).Base) (r : C.root)
    (hr : (Φ).root r (principalCartanElement b) = -(2 : k))
    (x : L) (hx : x ∈ rootVectorSpace r) (hx₀ : x ≠ 0) :
    ∃ ℓ : R →ₗ[k] k,
      ℓ (ρ x) = 1 ∧
      (∀ X ∈ kostantWeightFiltration (k := k) (ρ (principalCartanElement b : L)) 2, ℓ X = 0) ∧
      ∀ j : C.root, j ≠ r → -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support) →
        ∀ y ∈ rootVectorSpace j, ℓ (ρ y) = 0 := by
  classical
  let h := principalCartanElement b
  let D := ρ (h : L)
  let B₂ := kostantWeightFiltration (k := k) D 2
  let V := negativeEvenWeightSpace (k := k) D 1
  let J := {j : C.root // j ≠ r ∧ (Φ).root j h = -(2 : k)}
  let W := ⨆ j : J, rootVectorSpace j.val
  let S := B₂ ⊔ W.map ρ.toLinearMap
  have hWeight (j : C.root) (n : ℕ) (hj : (Φ).root j h = -(2 * (n : k)))
      (y : L) (hy : y ∈ rootVectorSpace j) : ρ y ∈ negativeEvenWeightSpace (k := k) D n := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅ρ (h : L), ρ y⁆ = ((-(2 : ℤ) * (n : ℤ) : ℤ) : k) • ρ y
    have hLie : ⁅(h : L), y⁆ = (Φ).root j h • y := lie_eq_smul_of_mem_rootSpace hy h
    rw [← LieHom.map_lie, hLie, LieHom.map_smul, hj]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, neg_mul]
  have hxV : ρ x ∈ V := hWeight r 1 (by simpa only [Nat.cast_one, mul_one] using hr) x hx
  have hWV : W.map ρ.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    apply iSup_le
    intro j y hy
    exact hWeight j.val 1 (by simpa only [Nat.cast_one, mul_one] using j.prop.2) y hy
  have hIndep : iSupIndep (rootVectorSpace (C := C)) := by
    have hI : iSupIndep (fun χ : C → k => (genWeightSpace L χ).toSubmodule) :=
      LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace k C L)
    refine hI.comp (f := fun j : C.root => (((Φ).root j : C →ₗ[k] k) : C → k)) ?_
    intro i j hij
    exact (Φ).root.injective (LinearMap.ext fun z => congrFun hij z)
  have hDisj : Disjoint (rootVectorSpace r) W := by
    apply ((iSupIndep_def.mp hIndep) r).mono_right
    apply iSup_le
    intro j
    exact le_iSup₂ (f := fun i (_ : i ≠ r) => rootVectorSpace i) j.val j.prop.1
  have hxS : ρ x ∉ S := by
    intro hm
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hm
    have hyV : y ∈ V := by
      rw [show y = ρ x - z by rw [← he, add_sub_cancel_right]]
      exact V.sub_mem hxV (hWV hz)
    have hVB : Disjoint V B₂ := negativeEvenWeightSpace_disjoint_filtration_succ D 1
    have hy₀ : y = 0 := Submodule.disjoint_def.mp hVB y hyV hy
    rw [hy₀, zero_add] at he
    obtain ⟨u, hu, huz⟩ := Submodule.mem_map.mp hz
    have he' : u = x := hρ (huz.trans he)
    exact hx₀ (Submodule.disjoint_def.mp hDisj x hx (he' ▸ hu))
  obtain ⟨f, hf, hS⟩ := S.exists_dual_map_eq_bot_of_nmem hxS inferInstance
  let ℓ := (f (ρ x))⁻¹ • f
  have hVan (y : R) (hy : y ∈ S) : ℓ y = 0 := by
    have hMem : f y ∈ S.map f := Submodule.mem_map_of_mem hy
    have hy₀ : f y = 0 := Submodule.mem_bot k |>.mp (hS ▸ hMem)
    change (f (ρ x))⁻¹ • f y = 0
    rw [hy₀, smul_zero]
  have hB₂S : B₂ ≤ S := le_sup_left
  have hWS : W.map ρ.toLinearMap ≤ S := le_sup_right
  refine ⟨ℓ, ?_, fun y hy => hVan y (hB₂S hy), fun j hj hNeg y hy => ?_⟩
  · change (f (ρ x))⁻¹ • f (ρ x) = 1
    rw [smul_eq_mul, inv_mul_cancel₀ hf]
  · obtain ⟨n, hn, hValue⟩ := exists_negativePrincipalHeight b j hNeg
    apply hVan
    by_cases hn₁ : n = 1
    · let a : J := ⟨j, hj, by simpa only [hn₁, Nat.cast_one, mul_one] using hValue⟩
      have hW : y ∈ W := le_iSup (fun j : J => rootVectorSpace j.val) a hy
      exact hWS (Submodule.mem_map_of_mem hW)
    · have h₂ : 2 ≤ n := by omega
      exact hB₂S (negativeEvenWeightSpace_le_filtration D h₂ (hWeight j n hValue y hy))

set_option maxHeartbeats 1300000 in
/-- The kernel of the selected coordinate on the negative root span is the
span of all negative root spaces except the selected root. -/
theorem mem_negativeRootSpan_omitting_of_coordinate_zero
    (ρ : L →ₗ⁅k⁆ R) (ℓ : R →ₗ[k] k) (b : (Φ).Base) (r : C.root)
    (x : L) (hx : x ∈ rootVectorSpace r) (hx₀ : x ≠ 0) (hℓ : ℓ (ρ x) = 1)
    (hVan : ∀ j : C.root, j ≠ r → -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support) →
      ∀ u ∈ rootVectorSpace j, ℓ (ρ u) = 0)
    (y : L) (hy : y ∈ ⨆ j : {j : C.root // -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      rootVectorSpace j.val)
    (hZero : ℓ (ρ y) = 0) :
    y ∈ ⨆ j : {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      rootVectorSpace j.val := by
  classical
  let cone := AddSubmonoid.closure ((Φ).root '' b.support)
  let J := {j : C.root // j ≠ r ∧ -(Φ).root j ∈ cone}
  let W := ⨆ j : J, rootVectorSpace j.val
  have hSplit : (⨆ j : {j : C.root // -(Φ).root j ∈ cone}, rootVectorSpace j.val) ≤ rootVectorSpace r ⊔ W := by
    apply iSup_le
    intro j
    by_cases hj : j.val = r
    · rw [hj]
      exact le_sup_left
    · exact (le_iSup (fun j : J => rootVectorSpace j.val) ⟨j.val, hj, j.prop⟩).trans le_sup_right
  let ψ : L →ₗ[k] k := ℓ.comp ρ.toLinearMap
  have hKer : W ≤ LinearMap.ker ψ := by
    apply iSup_le
    intro j u hu
    exact LinearMap.mem_ker.mpr (hVan j.val j.prop.1 j.prop.2 u hu)
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp (hSplit hy)
  let a₀ : rootVectorSpace r := ⟨x, hx⟩
  have hA₀ : a₀ ≠ 0 := fun h => hx₀ (congrArg Subtype.val h)
  have hDim : Module.finrank k (rootVectorSpace r) = 1 :=
    finrank_rootSpace_eq_one r.val (Finset.mem_filter.mp r.prop).2
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) a₀ hA₀).mp hDim ⟨u, hu⟩
  have hU : a • x = u := congrArg Subtype.val ha
  have hV : ℓ (ρ v) = 0 := LinearMap.mem_ker.mp (hKer hv)
  have ha₀ : a = 0 := by
    calc
      a = ℓ (ρ (a • x + v)) := by rw [LieHom.map_add, LieHom.map_smul, map_add, map_smul, hℓ, hV,
        smul_eq_mul, mul_one, add_zero]
      _ = 0 := by rw [hU, he, hZero]
  have hu₀ : u = 0 := by rw [← hU, ha₀, zero_smul]
  rw [hu₀, zero_add] at he
  exact he ▸ hv

end

end EValuesFactorization
