import EValuesFactorization.DerivativeLeibnizSpan
import EValuesFactorization.DiscreteDerivativeLattice
import EValuesFactorization.NormUnitBallDVR
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic

/-! A uniformly bounded connection over a discretely normed field admits a
derivative-stable lattice with an explicit rank-dependent norm bound. -/

noncomputable section

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype ι]

local notation "R" => normUnitBall K

local instance : IsUltrametricDist (ι → K) := isUltrametricDist_finite_pi

private theorem norm_smul_normUnitBall_le (a : R) (x : ι → K) : ‖a • x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖(a : K) * x i‖ ≤ _
  rw [norm_mul]
  exact (by simpa only [one_mul] using mul_le_mul a.property (norm_le_pi_norm x i) (norm_nonneg _) zero_le_one)

/-- The coordinate unit ball in the standard basis of the ambient field. -/
def vectorNormUnitBall (K ι : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype ι] :
    Submodule (normUnitBall K) (ι → K) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  smul_mem' a x hx := (norm_smul_normUnitBall_le a x).trans hx

private def scaleIntoUnitBall (L : Submodule R (ι → K)) (c : K)
    (hBound : ∀ x ∈ L, ‖x‖ ≤ ‖c‖⁻¹) : L →ₗ[R] (ι → R) where
  toFun x i := ⟨c * x.val i, by
    change ‖c * x.val i‖ ≤ 1
    rw [norm_mul]
    by_cases hc : c = 0
    · simp [hc]
    · exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x.val i).trans (hBound _ x.property))
        (norm_nonneg _)).trans_eq (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc))⟩
  map_add' x y := by
    funext i
    exact Subtype.ext (mul_add _ _ _)
  map_smul' a x := by
    funext i
    exact Subtype.ext (mul_left_comm _ _ _)

private theorem scaleIntoUnitBall_injective (L : Submodule R (ι → K)) {c : K} (hc : c ≠ 0)
    (hBound : ∀ x ∈ L, ‖x‖ ≤ ‖c‖⁻¹) : Function.Injective (scaleIntoUnitBall L c hBound) := by
  intro x y he
  apply Subtype.ext
  funext i
  exact mul_left_cancel₀ hc (congrArg (fun z : ι → R => (z i : K)) he)

private theorem exists_scaleIntoUnitBall (L : Submodule R (ι → K)) {B : ℝ}
    (hBound : ∀ x ∈ L, ‖x‖ ≤ B) : ∃ f : L →ₗ[R] (ι → R), Function.Injective f := by
  obtain ⟨π, hπ₀, hπ⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 B))) hπ
  let c := π ^ n
  have hc : c ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hπ₀)
  have hcB : B ≤ ‖c‖⁻¹ := by
    apply (le_max_right 1 B).trans
    apply (le_inv_comm₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 B)) (norm_pos_iff.mpr hc)).mpr
    rw [show ‖c‖ = ‖π‖ ^ n by exact norm_pow _ _]
    exact hn.le
  exact ⟨scaleIntoUnitBall L c (fun x hx => (hBound x hx).trans hcB),
    scaleIntoUnitBall_injective L hc _⟩

omit [Fintype ι] in
private theorem noZeroSMulDivisors_normUnitBall (L : Submodule R (ι → K)) : NoZeroSMulDivisors R L :=
  ⟨fun {a x} h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      apply Subtype.ext
      funext i
      have he := congrArg (fun z : L => z.val i) h
      change (a : K) * x.val i = 0 at he
      exact (mul_eq_zero.mp he).resolve_left (fun hn => ha (Subtype.ext hn))⟩

/-- A bounded lattice containing the standard unit ball has a basis indexed
by the standard coordinates over a discrete coefficient ring. -/
theorem exists_basis_of_bounded_vectorNormLattice [IsDiscreteValuationRing R]
    (L : Submodule R (ι → K)) (hL : vectorNormUnitBall K ι ≤ L)
    {B : ℝ} (hBound : ∀ x ∈ L, ‖x‖ ≤ B) : Nonempty (Basis ι R L) := by
  obtain ⟨f, hf⟩ := exists_scaleIntoUnitBall L hBound
  letI : IsNoetherian R L := isNoetherian_of_injective f hf
  letI : Module.Finite R L := inferInstance
  letI : NoZeroSMulDivisors R L := noZeroSMulDivisors_normUnitBall L
  let b := Module.Free.chooseBasis R L
  let u : (ι → R) →ₗ[R] L :=
    { toFun := fun x => ⟨fun i => x i, hL ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (x i).property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hu : Function.Injective u := by
    intro x y he
    funext i
    exact Subtype.ext (congrArg (fun z : L => z.val i) he)
  have hUpper := LinearMap.finrank_le_finrank_of_injective hf
  have hLower := LinearMap.finrank_le_finrank_of_injective hu
  have hEq := le_antisymm hUpper hLower
  rw [Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card] at hEq
  exact ⟨b.reindex (Fintype.equivOfCardEq hEq)⟩

set_option maxHeartbeats 1300000 in
/-- Over a discrete coefficient unit ball, a bounded differential operator
generates its full stable lattice from the coordinate unit ball by rank
minus one additions of derivatives. -/
theorem derivativeStableSpan_vectorNormUnitBall_eq_of_bounded_powers
    [IsDiscreteValuationRing R] [Nonempty ι]
    (δ : K → K) (D : (ι → K) →+ (ι → K))
    (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖) (hD : ∀ (a : K) x, D (a • x) = a • D x + δ a • x)
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ n x, ‖x‖ ≤ 1 → ‖(D : (ι → K) → (ι → K))^[n] x‖ ≤ B) :
    derivativeStableSpan D (vectorNormUnitBall K ι) =
      iteratedDerivativeSpan D (vectorNormUnitBall K ι) (Fintype.card ι - 1) := by
  let S := vectorNormUnitBall K ι
  let L := derivativeStableSpan D S
  let δR (a : R) : R := ⟨δ a, (hδ a).trans a.property⟩
  have hLeibniz (a : R) (x : ι → K) : D (a • x) = a • D x + δR a • x := hD a x
  have hBoundL : ∀ x ∈ L, ‖x‖ ≤ B := fun _ hx =>
    norm_le_of_mem_derivativeStableSpan_of_bounded_powers δR D hLeibniz
      norm_smul_normUnitBall_le S hB hBound hx
  obtain ⟨b⟩ := exists_basis_of_bounded_vectorNormLattice L (le_derivativeStableSpan D S) hBoundL
  let DL : L →+ L :=
    { toFun := fun x => ⟨D x.val, derivativeStableSpan_apply_mem D S x.property⟩
      map_zero' := Subtype.ext (map_zero D)
      map_add' := fun x y => Subtype.ext (map_add D x.val y.val) }
  let SL := S.comap L.subtype
  have hMap (m : ℕ) : (iteratedDerivativeSpan DL SL m).map L.subtype = iteratedDerivativeSpan D S m := by
    rw [map_iteratedDerivativeSpan L.subtype DL D (fun _ => rfl)]
    have hS : SL.map L.subtype = S := Submodule.map_comap_eq_self
      (by rw [Submodule.range_subtype]; exact le_derivativeStableSpan D S)
    rw [hS]
  have hExhaustive (x : L) : ∃ m, x ∈ iteratedDerivativeSpan DL SL m := by
    obtain ⟨m, hm⟩ := (mem_derivativeStableSpan_iff D S x.val).mp x.property
    rw [← hMap] at hm
    obtain ⟨y, hy, he⟩ := hm
    exact ⟨m, (Subtype.ext he : y = x) ▸ hy⟩
  have hStable (x : L) (hx : x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)) :
      DL x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R L) := by
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
    · have hδa : δR a ∈ IsLocalRing.maximalIdeal R := by
        rw [normUnitBall_maximalIdeal_eq] at ha ⊢
        exact (hδ a).trans_lt ha
      have hh : DL (a • y) = a • DL y + δR a • y := Subtype.ext (hLeibniz a y.val)
      rw [hh]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul ha Submodule.mem_top)
        (Submodule.smul_mem_smul hδa Submodule.mem_top)
    · rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hTop := iteratedDerivativeSpan_eq_top_of_localBasis b DL SL hStable hExhaustive
  change L = iteratedDerivativeSpan D S (Fintype.card ι - 1)
  rw [← hMap, hTop, Submodule.map_subtype_top]

/-- The stable unit-ball lattice lies in the standard ball enlarged by
the connection norm to the power rank minus one. -/
theorem norm_le_of_mem_stable_vectorNormUnitBall [IsDiscreteValuationRing R] [Nonempty ι]
    (δ : K → K) (D : (ι → K) →+ (ι → K))
    (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖) (hD : ∀ (a : K) x, D (a • x) = a • D x + δ a • x)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C) (hGrowth : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hBound : ∀ n x, ‖x‖ ≤ 1 → ‖(D : (ι → K) → (ι → K))^[n] x‖ ≤ B)
    {x : ι → K} (hx : x ∈ derivativeStableSpan D (vectorNormUnitBall K ι)) :
    ‖x‖ ≤ C ^ (Fintype.card ι - 1) := by
  rw [derivativeStableSpan_vectorNormUnitBall_eq_of_bounded_powers δ D hδ hD hB hBound] at hx
  simpa only [one_mul] using norm_le_mul_pow_of_mem_iteratedDerivativeSpan
    norm_smul_normUnitBall_le D (vectorNormUnitBall K ι) zero_le_one hC
    (fun _ h => h) hGrowth (Fintype.card ι - 1) hx

end EValuesFactorization
