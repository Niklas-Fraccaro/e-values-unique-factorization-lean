import EValuesFactorization.ChristolRootAverages
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Trivial action at the ramification divisor controls the nontrivial
eigenspaces of a cyclic descent action. -/

namespace EValuesFactorization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If multiplication by the coordinate is injective and has weight one,
triviality of the action modulo the coordinate forces the weight-`n` vectors
to be coordinate powers times invariant vectors. -/
theorem exists_invariant_of_coordinateEigenvector
    {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (τ X : V →ₗ[K] V) (hX : Function.Injective X)
    (hCompat : ∀ v, τ (X v) = ζ • X (τ v))
    (hTriv : ∀ v, τ v - v ∈ LinearMap.range X)
    {n : ℕ} (hn : n < m) {v : V} (hv : τ v = ζ ^ n • v) :
    ∃ w, τ w = w ∧ (X ^ n) w = v := by
  have hζ₀ : ζ ≠ 0 := by
    intro h
    have hOne := hζ.pow_eq_one
    rw [h, zero_pow hm.ne'] at hOne
    exact zero_ne_one hOne
  induction n generalizing v with
  | zero =>
    exact ⟨v, by simpa only [pow_zero, one_smul] using hv, rfl⟩
  | succ n ih =>
    have hWeight : ζ ^ (n + 1) - 1 ≠ 0 := by
      intro hz
      have hd := (hζ.pow_eq_one_iff_dvd (n + 1)).mp (sub_eq_zero.mp hz)
      exact (not_le_of_gt hn) (Nat.le_of_dvd n.succ_pos hd)
    have hMem : (ζ ^ (n + 1) - 1) • v ∈ LinearMap.range X := by
      rw [sub_smul, one_smul, ← hv]
      exact hTriv v
    obtain ⟨z, hz⟩ := hMem
    let a := ζ ^ (n + 1) - 1
    let y := a⁻¹ • z
    have hy : X y = v := by
      change X (a⁻¹ • z) = v
      rw [map_smul]
      change X z = a • v at hz
      rw [hz, smul_smul, inv_mul_cancel₀ hWeight, one_smul]
    have hY : τ y = ζ ^ n • y := by
      apply hX
      have h := (hCompat y).symm
      rw [hy, hv, pow_succ', mul_smul] at h
      have h' := congrArg (fun w : V => ζ⁻¹ • w) h
      change ζ⁻¹ • (ζ • X (τ y)) = ζ⁻¹ • (ζ • ζ ^ n • v) at h'
      simp only [← mul_smul, inv_mul_cancel_left₀ hζ₀, inv_mul_cancel₀ hζ₀, one_smul] at h'
      simpa only [map_smul, hy] using h'
    obtain ⟨w, hw, hwX⟩ := ih (Nat.lt_of_succ_lt hn) hY
    refine ⟨w, hw, ?_⟩
    rw [pow_succ']
    change X ((X ^ n) w) = v
    rw [hwX, hy]

/-- The coordinate power of an invariant vector has the corresponding weight. -/
theorem coordinatePow_invariant_eigenvector {ζ : K}
    (τ X : V →ₗ[K] V) (hCompat : ∀ v, τ (X v) = ζ • X (τ v))
    (n : ℕ) {w : V} (hw : τ w = w) :
    τ ((X ^ n) w) = ζ ^ n • (X ^ n) w := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, Module.End.one_apply] using hw
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change τ (X ((X ^ n) w)) = (ζ * ζ ^ n) • X ((X ^ n) w)
    rw [hCompat, ih, map_smul, smul_smul]

/-- A cyclic action of finite order with trivial action modulo the coordinate
generates the whole module from invariants and their first coordinate powers. -/
theorem exists_sum_coordinatePow_invariants [CharZero K]
    {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (τ X : V →ₗ[K] V) (hτ : τ ^ m = 1) (hX : Function.Injective X)
    (hCompat : ∀ v, τ (X v) = ζ • X (τ v))
    (hTriv : ∀ v, τ v - v ∈ LinearMap.range X) (v : V) :
    ∃ w : Fin m → V, (∀ n, τ (w n) = w n) ∧ (∑ n : Fin m, (X ^ (n : ℕ)) (w n)) = v := by
  let F (k : ℕ) : V :=
    (m : K)⁻¹ • ∑ j ∈ Finset.range m, ((ζ⁻¹) ^ k) ^ j • (τ ^ j) v
  have hEigen (k : ℕ) : τ (F k) = ζ ^ k • F k := by
    let a := ζ ^ k
    let g (j : ℕ) := ((ζ⁻¹) ^ k) ^ j • (τ ^ j) v
    have hInv : a * (ζ⁻¹) ^ k = 1 := by
      change ζ ^ k * (ζ⁻¹) ^ k = 1
      rw [← mul_pow, mul_inv_cancel₀ (IsPrimitiveRoot.ne_zero hζ hm.ne'), one_pow]
    have hStep (j : ℕ) : τ (g j) = a • g (j + 1) := by
      change τ (((ζ⁻¹) ^ k) ^ j • (τ ^ j) v) =
        a • (((ζ⁻¹) ^ k) ^ (j + 1) • (τ ^ (j + 1)) v)
      simp only [map_smul, pow_succ', ← mul_smul, ← mul_assoc, hInv, one_mul, Module.End.mul_apply]
    have hPeriod : g m = g 0 := by
      change ((ζ⁻¹) ^ k) ^ m • (τ ^ m) v = ((ζ⁻¹) ^ k) ^ 0 • (τ ^ 0) v
      rw [← pow_mul, mul_comm k m, pow_mul, hζ.inv.pow_eq_one, hτ]
      simp
    have hSum : (∑ j ∈ Finset.range m, g (j + 1)) = ∑ j ∈ Finset.range m, g j := by
      apply add_right_cancel (b := g 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, hPeriod]
    change τ ((m : K)⁻¹ • ∑ j ∈ Finset.range m, g j) =
      a • ((m : K)⁻¹ • ∑ j ∈ Finset.range m, g j)
    rw [map_smul, map_sum, smul_comm a (m : K)⁻¹]
    simp only [hStep, ← Finset.smul_sum, hSum]
  have hTotal : (∑ k ∈ Finset.range m, F k) = v := by
    dsimp only [F]
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
    simp only [← Finset.sum_smul, ← mul_smul, average_primitiveRoot_pow hζ.inv hm]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj₀
      have hNDvd : ¬ m ∣ j := fun hd =>
        (not_le_of_gt (Finset.mem_range.mp hj)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj₀) hd)
      simp [hNDvd]
    · simp [hm]
  choose w hw hx using fun n : Fin m =>
    exists_invariant_of_coordinateEigenvector hζ hm τ X hX hCompat hTriv n.isLt (hEigen n)
  refine ⟨w, hw, ?_⟩
  simp_rw [hx]
  rwa [Fin.sum_univ_eq_sum_range]

/-- The coordinate translates of cyclic invariants have unique coefficients. -/
theorem sum_coordinatePow_invariants_eq_zero
    {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ m) (τ X : V →ₗ[K] V)
    (hX : Function.Injective X) (hCompat : ∀ v, τ (X v) = ζ • X (τ v))
    (w : Fin m → V) (hw : ∀ n, τ (w n) = w n)
    (hSum : (∑ n : Fin m, (X ^ (n : ℕ)) (w n)) = 0) : ∀ n, w n = 0 := by
  classical
  let e (n : Fin m) := (X ^ (n : ℕ)) (w n)
  let E (n : Fin m) := Module.End.eigenspace τ (ζ ^ (n : ℕ))
  have hE (n : Fin m) : e n ∈ E n := Module.End.mem_eigenspace_iff.mpr
    (coordinatePow_invariant_eigenvector τ X hCompat n (hw n))
  have hDistinct : Function.Injective (fun n : Fin m => ζ ^ (n : ℕ)) := fun i j h =>
    Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  have hIndep : iSupIndep E := (Module.End.eigenspaces_iSupIndep τ).comp hDistinct
  intro n
  let s := Finset.univ.erase n
  have hRest : (∑ j ∈ s, e j) ∈ ⨆ j ∈ (s : Set (Fin m)), E j := by
    apply Submodule.sum_mem
    intro j hj
    have hle : E j ≤ ⨆ j ∈ (s : Set (Fin m)), E j :=
      le_iSup_of_le j (le_iSup_of_le hj le_rfl)
    exact hle (hE j)
  have hn : n ∉ (s : Set (Fin m)) := Finset.not_mem_erase n Finset.univ
  have hNeg : e n = -(∑ j ∈ s, e j) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact (Finset.sum_erase_add _ e (Finset.mem_univ n)).trans hSum
  have hz : e n = 0 := Submodule.disjoint_def.mp (hIndep.disjoint_biSup hn)
    (e n) (hE n) (hNeg.symm ▸ (⨆ j ∈ (s : Set (Fin m)), E j).neg_mem hRest)
  have hPow (k : ℕ) : Function.Injective (X ^ k : V →ₗ[K] V) := by
    induction k with
    | zero => rw [pow_zero]; exact fun _ _ h => h
    | succ k ih => rw [pow_succ']; exact hX.comp ih
  apply hPow (n : ℕ)
  exact hz.trans (map_zero _).symm

end EValuesFactorization
