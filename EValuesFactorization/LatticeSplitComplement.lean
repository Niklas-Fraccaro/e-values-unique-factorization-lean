import EValuesFactorization.LatticeSmooth

/-! Splitting the rank increase from the finite-index part of a lattice inclusion. -/

noncomputable section

open scoped BigOperators

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 650000 in
/-- A finite lattice enlargement factors through a split addition of independent
directions, followed by an inclusion with torsion quotient. -/
theorem exists_splitIntermediateExponents {H J : AddSubgroup k} (h : H ≤ J) (hJ : J.FG) :
    ∃ (D : AddSubgroup k) (hHD : H ≤ D) (_ : D ≤ J) (σ : Type) (_ : Fintype σ)
      (e : H × (σ →₀ ℤ) ≃+ D),
      (∀ x : H, e (x, 0) = AddSubgroup.inclusion hHD x) ∧
        ∀ x : J, ∃ n : ℕ, 0 < n ∧ n • (x : k) ∈ D := by
  classical
  letI : NoZeroSMulDivisors ℤ k := NoZeroSMulDivisors.int_of_charZero k k
  obtain ⟨n, m, bH, bJ, j, d, hd, hdiag⟩ := exists_exponentStage_smith_basis h hJ
  let σ := {i : Fin m // i ∉ Set.range j}
  let fH : H →ₗ[ℤ] J := (AddSubgroup.inclusion h).toIntLinearMap
  let fF : (σ →₀ ℤ) →ₗ[ℤ] J := Finsupp.linearCombination ℤ (fun i : σ => bJ i.val)
  let f : H × (σ →₀ ℤ) →ₗ[ℤ] J := fH.coprod fF
  have hH (i : Fin m) (t : Fin n) :
      bJ.coord i (fH (bH t)) = if j t = i then d t else 0 := by
    rw [show fH (bH t) = d t • bJ (j t) from hdiag t, map_zsmul, Basis.coord_apply,
      bJ.repr_self, Finsupp.single_apply]
    split <;> simp
  have hF (i : Fin m) (t : σ) (c : ℤ) :
      bJ.coord i (fF (Finsupp.single t c)) = if t.val = i then c else 0 := by
    change bJ.coord i (Finsupp.linearCombination ℤ (fun l : σ => bJ l.val)
      (Finsupp.single t c)) = _
    rw [Finsupp.linearCombination_single, map_zsmul, Basis.coord_apply, bJ.repr_self,
      Finsupp.single_apply]
    split <;> simp
  have hH_diag (i : Fin n) (x : H) :
      bJ.coord (j i) (fH x) = d i * bH.coord i x := by
    have he : (bJ.coord (j i)).comp fH = d i • bH.coord i := by
      apply bH.ext
      intro t
      change bJ.coord (j i) (fH (bH t)) = d i * bH.coord i (bH t)
      rw [hH, Basis.coord_apply, bH.repr_self, Finsupp.single_apply]
      by_cases ht : t = i
      · subst t
        simp
      · simp [ht, j.injective.ne ht]
    exact LinearMap.congr_fun he x
  have hH_free (i : σ) (x : H) : bJ.coord i.val (fH x) = 0 := by
    have he : (bJ.coord i.val).comp fH = 0 := by
      apply bH.ext
      intro t
      change bJ.coord i.val (fH (bH t)) = 0
      rw [hH, if_neg fun ht => i.property ⟨t, ht⟩]
    exact LinearMap.congr_fun he x
  have hF_diag (i : Fin n) (v : σ →₀ ℤ) : bJ.coord (j i) (fF v) = 0 := by
    have he : (bJ.coord (j i)).comp fF = 0 := by
      apply Finsupp.lhom_ext
      intro t c
      change bJ.coord (j i) (fF (Finsupp.single t c)) = 0
      rw [hF, if_neg fun ht => t.property ⟨i, ht.symm⟩]
    exact LinearMap.congr_fun he v
  have hF_free (i : σ) (v : σ →₀ ℤ) : bJ.coord i.val (fF v) = v i := by
    have he : (bJ.coord i.val).comp fF = Finsupp.lapply i := by
      apply Finsupp.lhom_ext
      intro t c
      change bJ.coord i.val (fF (Finsupp.single t c)) = Finsupp.single t c i
      rw [hF, Finsupp.single_apply]
      by_cases ht : t = i
      · subst t
        simp
      · have ht' : t.val ≠ i.val := fun hval => ht (Subtype.ext hval)
        rw [if_neg ht', if_neg ht]
    exact LinearMap.congr_fun he v
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, v⟩ hzero
    change fH x + fF v = 0 at hzero
    apply Prod.ext
    · apply bH.repr.injective
      ext i
      have he := congrArg (bJ.coord (j i)) hzero
      rw [map_add, map_zero, hH_diag, hF_diag, add_zero] at he
      change bH.coord i x = bH.repr 0 i
      rw [bH.repr.map_zero, Finsupp.zero_apply]
      exact (mul_eq_zero.mp he).resolve_left (hd i)
    · ext i
      have he := congrArg (bJ.coord i.val) hzero
      rw [map_add, map_zero, hH_free, hF_free, zero_add] at he
      exact he
  let ρ : H × (σ →₀ ℤ) →+ k := J.subtype.comp f.toAddMonoidHom
  let D := ρ.range
  let e : H × (σ →₀ ℤ) ≃+ D := AddMonoidHom.ofInjective (f := ρ) (Subtype.val_injective.comp hf)
  have he (x : H × (σ →₀ ℤ)) : ((e x : D) : k) = ρ x := rfl
  have hx (x : H) : ρ (x, 0) = (x : k) := by
    change ((fH x + fF 0 : J) : k) = (x : k)
    rw [map_zero, add_zero]
    rfl
  have hHD : H ≤ D := fun x hx' => ⟨(⟨x, hx'⟩, 0), hx _⟩
  have hDJ : D ≤ J := by
    rintro _ ⟨y, rfl⟩
    exact (f y).property
  refine ⟨D, hHD, hDJ, σ, inferInstance, e, ?_, ?_⟩
  · intro x
    exact Subtype.ext ((he _).trans (hx x))
  · intro x
    apply exists_pos_nsmul_mem_of_mem_span D
    let V := Submodule.span ℚ (D : Set k)
    have hJbasis (i : Fin m) : (bJ i : k) ∈ V := by
      by_cases hi : i ∈ Set.range j
      · obtain ⟨t, rfl⟩ := hi
        have hn : (d t : ℚ) ≠ 0 := by exact_mod_cast hd t
        apply (V.smul_mem_iff hn).mp
        apply Submodule.subset_span
        rw [Int.cast_smul_eq_zsmul]
        have heq : (bH t : k) = d t • (bJ (j t) : k) :=
          congrArg (fun y : J => (y : k)) (hdiag t)
        exact heq ▸ hHD (bH t).property
      · let l : σ := ⟨i, hi⟩
        apply Submodule.subset_span
        refine ⟨(0, Finsupp.single l 1), ?_⟩
        change ((fH 0 + fF (Finsupp.single l 1) : J) : k) = (bJ i : k)
        rw [map_zero, zero_add]
        change ((Finsupp.linearCombination ℤ (fun t : σ => bJ t.val)
          (Finsupp.single l 1) : J) : k) = (bJ i : k)
        rw [Finsupp.linearCombination_single, one_smul]
    have hsum : (∑ i, bJ.repr x i • (bJ i : k)) = (x : k) := by
      simpa only [map_sum, map_zsmul] using congrArg J.subtype (bJ.sum_repr x)
    change (x : k) ∈ V
    rw [← hsum]
    apply V.sum_mem
    intro i _
    simpa only [Int.cast_smul_eq_zsmul] using V.smul_mem (bJ.repr x i : ℚ) (hJbasis i)

end EValuesFactorization
