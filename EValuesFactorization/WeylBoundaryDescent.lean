import EValuesFactorization.SimpleReflectionPositive

/-! Inversion counts record descent in the opposite Bruhat boundary. -/

namespace EValuesFactorization

noncomputable section

variable {k ι M N : Type*} [Field k] [CharZero k] [Fintype ι]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [NoZeroSMulDivisors ℤ M] [NoZeroSMulDivisors ℤ N]
  {P : RootSystem ι k M N} (b : P.Base)

local notation "C" => AddSubmonoid.closure (P.root '' b.support)

omit [CharZero k] [NoZeroSMulDivisors ℤ M] [NoZeroSMulDivisors ℤ N] in
/-- The positive roots sent to negative roots by the given permutation. -/
noncomputable def rootInversions (w : Equiv.Perm ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => P.root j ∈ C ∧ -P.root (w j) ∈ C

omit [CharZero k] [NoZeroSMulDivisors ℤ M] [NoZeroSMulDivisors ℤ N] in
theorem mem_rootInversions (w : Equiv.Perm ι) (j : ι) :
    j ∈ rootInversions b w ↔ P.root j ∈ C ∧ -P.root (w j) ∈ C := by
  classical
  simp [rootInversions]

omit [Fintype ι] [CharZero k] [NoZeroSMulDivisors ℤ M] [NoZeroSMulDivisors ℤ N] in
private theorem mem_simpleRootCone (j : b.support) : P.root j.val ∈ C :=
  AddSubmonoid.subset_closure ⟨j.val, j.prop, rfl⟩

set_option maxHeartbeats 850000 in
/-- If a linear Weyl action has an inversion, it inverts some simple root. -/
theorem exists_inverted_simpleRoot (w : Equiv.Perm ι) (A : M ≃ₗ[k] M)
    (hA : ∀ j, A (P.root j) = P.root (w j)) (hw : (rootInversions b w).Nonempty) :
    ∃ i : b.support, -P.root (w i.val) ∈ C := by
  by_contra h
  push_neg at h
  have hLe : C ≤ (C).comap A.toLinearMap.toAddMonoidHom := by
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change A (P.root i) ∈ C
    rw [hA]
    exact (b.root_mem_or_neg_mem (w i)).resolve_right (h ⟨i, hi⟩)
  obtain ⟨j, hj⟩ := hw
  obtain ⟨hj, hwj⟩ := (mem_rootInversions b w j).mp hj
  have hPos : A (P.root j) ∈ C := hLe hj
  rw [hA] at hPos
  exact P.ne_zero _ (eq_zero_of_mem_positive_of_neg_mem b hPos hwj)

set_option maxHeartbeats 1200000 in
/-- Right multiplication by the reflection in an inverted simple root
decreases the number of inversions by exactly one. -/
theorem card_rootInversions_mul_simple_of_inverted (w : Equiv.Perm ι)
    (A : M ≃ₗ[k] M) (hA : ∀ j, A (P.root j) = P.root (w j))
    (i : b.support) (hi : -P.root (w i.val) ∈ C) :
    (rootInversions b (w * P.reflection_perm i.val)).card + 1 = (rootInversions b w).card := by
  classical
  let r := P.reflection_perm i.val
  have hir : P.root (r i.val) = -P.root i.val := by
    rw [P.root_reflection_perm, P.reflection_apply_self]
  have hWNeg : P.root (w (r i.val)) = -P.root (w i.val) := by
    rw [← hA, hir, map_neg, hA]
  have hEq : rootInversions b (w * r) = ((rootInversions b w).erase i.val).image r := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj, hwj⟩ := (mem_rootInversions b _ _).mp hj
      change -P.root (w (r j)) ∈ C at hwj
      have hji : j ≠ i.val := by
        rintro rfl
        rw [hWNeg, neg_neg] at hwj
        exact P.ne_zero _ (eq_zero_of_mem_positive_of_neg_mem b hwj hi)
      refine Finset.mem_image.mpr ⟨r j, Finset.mem_erase.mpr ⟨?_, ?_⟩, P.reflection_perm_self i.val j⟩
      · intro he
        have he' : j = r i.val := by rw [← he]; exact (P.reflection_perm_self i.val j).symm
        rw [he', hir] at hj
        exact P.ne_zero _ (eq_zero_of_mem_positive_of_neg_mem b (mem_simpleRootCone b i) hj)
      · refine (mem_rootInversions b _ _).mpr ⟨?_, hwj⟩
        rw [P.root_reflection_perm]
        exact simpleReflection_mem_positive b i j hji hj
    · intro hj
      obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hj
      obtain ⟨hai, ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨ha, hwa⟩ := (mem_rootInversions b _ _).mp ha
      rw [← hEq]
      refine (mem_rootInversions b _ _).mpr ⟨?_, ?_⟩
      · rw [P.root_reflection_perm]
        exact simpleReflection_mem_positive b i a hai ha
      · change -P.root (w (r (r a))) ∈ C
        rwa [P.reflection_perm_self]
  have hmem : i.val ∈ rootInversions b w :=
    (mem_rootInversions b _ _).mpr ⟨mem_simpleRootCone b i, hi⟩
  change (rootInversions b (w * r)).card + 1 = _
  rw [hEq, Finset.card_image_of_injective _ r.injective, Finset.card_erase_add_one hmem]

end

end EValuesFactorization
