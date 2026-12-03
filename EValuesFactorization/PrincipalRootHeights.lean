import WideE.PrincipalWeights

/-! The simple positive roots are precisely the roots in the lowest positive principal weight. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule WideE

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C

private theorem principalHeight_of_positiveVector (b : (Φ).Base) {v : C →ₗ[k] k}
    (hv : v ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    ∃ n : ℕ, v (principalCartanElement b) = 2 * (n : k) ∧
      (n = 0 → v = 0) ∧ (n = 1 → ∃ j : b.support, v = (Φ).root j.val) := by
  let h := principalCartanElement b
  refine AddSubmonoid.closure_induction (motive := fun v _ =>
    ∃ n : ℕ, v h = 2 * (n : k) ∧ (n = 0 → v = 0) ∧
      (n = 1 → ∃ j : b.support, v = (Φ).root j.val)) ?_ ?_ ?_ hv
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := hv
    refine ⟨1, ?_, fun h => (Nat.one_ne_zero h).elim, fun _ => ⟨⟨j, hj⟩, rfl⟩⟩
    simpa only [Nat.cast_one, mul_one] using principalCartanElement_simpleRoot b ⟨j, hj⟩
  · refine ⟨0, ?_, fun _ => rfl, fun h => ?_⟩
    · simp
    · omega
  · intro v u _ _ hv hu
    obtain ⟨n, hn, hnZero, hnOne⟩ := hv
    obtain ⟨m, hm, hmZero, hmOne⟩ := hu
    refine ⟨n + m, ?_, ?_, ?_⟩
    · change (v + u) h = 2 * ((n + m : ℕ) : k)
      rw [LinearMap.add_apply, hn, hm, Nat.cast_add, mul_add]
    · intro he
      change v + u = _
      rw [hnZero (by omega), hmZero (by omega), add_zero]
    · intro he
      change ∃ j : b.support, v + u = (Φ).root j.val
      by_cases hz : n = 0
      · obtain ⟨j, hj⟩ := hmOne (by omega)
        exact ⟨j, by rw [hnZero hz, zero_add, hj]⟩
      · obtain ⟨j, hj⟩ := hnOne (by omega)
        exact ⟨j, by rw [hmZero (by omega), add_zero, hj]⟩

/-- Every root positive for the base has strictly positive integral principal height. -/
theorem exists_positivePrincipalHeight (b : (Φ).Base) (i : C.root)
    (hi : (Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    ∃ n : ℕ, 0 < n ∧ (Φ).root i (principalCartanElement b) = 2 * (n : k) := by
  obtain ⟨n, hn, hZero, _⟩ := principalHeight_of_positiveVector b hi
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
  exact fun h => (Φ).ne_zero i (hZero h)

/-- A negative root has strictly negative integral principal height. -/
theorem exists_negativePrincipalHeight (b : (Φ).Base) (i : C.root)
    (hi : -(Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support)) :
    ∃ n : ℕ, 0 < n ∧ (Φ).root i (principalCartanElement b) = -(2 * (n : k)) := by
  obtain ⟨n, hn, hZero, _⟩ := principalHeight_of_positiveVector b hi
  refine ⟨n, Nat.pos_of_ne_zero ?_, ?_⟩
  · exact fun h => (Φ).ne_zero i (neg_eq_zero.mp (hZero h))
  · rw [LinearMap.neg_apply] at hn
    exact neg_eq_iff_eq_neg.mp hn

/-- A positive root of principal height one is simple. -/
theorem mem_base_of_principalHeight_one (b : (Φ).Base) (i : C.root)
    (hi : (Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (hOne : (Φ).root i (principalCartanElement b) = 2) : i ∈ b.support := by
  obtain ⟨n, hn, _, hSimple⟩ := principalHeight_of_positiveVector b hi
  have hEq : (2 : k) * (n : k) = 2 * ((1 : ℕ) : k) := by
    simpa only [Nat.cast_one, mul_one] using hn.symm.trans hOne
  have hnOne : n = 1 := Nat.cast_injective (mul_left_cancel₀ (two_ne_zero : (2 : k) ≠ 0) hEq)
  obtain ⟨j, hj⟩ := hSimple hnOne
  exact ((Φ).root.injective hj).symm ▸ j.prop

/-- A simple root cannot be written as a sum of two nonzero elements of
the positive root cone. -/
theorem eq_zero_or_eq_zero_of_add_eq_simpleRoot (b : (Φ).Base) (i : b.support)
    {v u : C →ₗ[k] k} (hv : v ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (hu : u ∈ AddSubmonoid.closure ((Φ).root '' b.support))
    (hEq : v + u = (Φ).root i.val) : v = 0 ∨ u = 0 := by
  obtain ⟨n, hn, hnZero, _⟩ := principalHeight_of_positiveVector b hv
  obtain ⟨m, hm, hmZero, _⟩ := principalHeight_of_positiveVector b hu
  have hSum : (2 : k) * ((n + m : ℕ) : k) = 2 * ((1 : ℕ) : k) := by
    rw [Nat.cast_add, mul_add, ← hn, ← hm, ← LinearMap.add_apply, hEq,
      principalCartanElement_simpleRoot b i, Nat.cast_one, mul_one]
  have hOne : n + m = 1 := Nat.cast_injective (mul_left_cancel₀ (two_ne_zero : (2 : k) ≠ 0) hSum)
  by_cases hn₀ : n = 0
  · exact Or.inl (hnZero hn₀)
  · exact Or.inr (hmZero (by omega))

end

end EValuesFactorization
