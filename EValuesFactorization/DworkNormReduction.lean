import EValuesFactorization.DworkMatrixPIDReduction
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-! Norm conditions for determinant descent and bounded inverses. -/

noncomputable section

namespace EValuesFactorization

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

/-- The closed unit ball of an ultrametric normed ring is a subring. -/
def normUnitBall (A : Type*) [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] : Subring A where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy :=
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := by simpa only [Set.mem_setOf_eq, norm_neg] using hx
  mul_mem' {x y} hx hy :=
    (norm_mul_le x y).trans (by simpa only [mul_one] using mul_le_mul hx hy (norm_nonneg y) zero_le_one)

theorem normUnitBall_piSeparated (π : normUnitBall A) (hπ : ‖(π : A)‖ < 1)
    (a : normUnitBall A) (ha : a ≠ 0) : ∃ n : ℕ, ¬π ^ n ∣ a := by
  have ha₀ : (a : A) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha₀) hπ
  refine ⟨n, fun ⟨b, hb⟩ => (not_le_of_gt hn) ?_⟩
  have h : (a : A) = (π : A) ^ n * (b : A) := congrArg Subtype.val hb
  calc
    ‖(a : A)‖ = ‖(π : A) ^ n * (b : A)‖ := congrArg norm h
    _ ≤ ‖(π : A) ^ n‖ * ‖(b : A)‖ := norm_mul_le _ _
    _ ≤ ‖(π : A) ^ n‖ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left b.property (norm_nonneg ((π : A) ^ n))
    _ ≤ ‖(π : A)‖ ^ n := norm_pow_le _ _

variable (hMul : ∀ x y : A, ‖x * y‖ = ‖x‖ * ‖y‖)

include hMul

theorem normUnitBall_dvd_of_norm_le {π : normUnitBall A} (hπ : IsUnit (π : A))
    (a : normUnitBall A) (ha : ‖(a : A)‖ ≤ ‖(π : A)‖) : π ∣ a := by
  obtain ⟨u, hu⟩ := hπ
  let v : A := ↑u⁻¹
  have hvπ : v * (π : A) = 1 := by rw [← hu]; exact u.inv_mul
  have hπv : (π : A) * v = 1 := by rw [← hu]; exact u.mul_inv
  have hv : ‖v * (a : A)‖ ≤ 1 := by
    calc
      _ = ‖v‖ * ‖(a : A)‖ := hMul _ _
      _ ≤ ‖v‖ * ‖(π : A)‖ := mul_le_mul_of_nonneg_left ha (norm_nonneg v)
      _ = 1 := by rw [← hMul, hvπ, norm_one]
  refine ⟨⟨v * (a : A), hv⟩, Subtype.ext ?_⟩
  change (a : A) = (π : A) * (v * (a : A))
  rw [← mul_assoc, hπv, one_mul]

/-- Every residue unit lifts to a unit in the closed ball of a complete ring
when the reduction kernel is contained in the open unit ball. -/
theorem isUnit_normUnitBall_of_reduction_isUnit [CompleteSpace A] {S : Type*} [CommRing S]
    (red : normUnitBall A →+* S) (hSurj : Function.Surjective red)
    (hKernel : ∀ a : normUnitBall A, red a = 0 → ‖(a : A)‖ < 1)
    (x : normUnitBall A) (hx : IsUnit (red x)) : IsUnit x := by
  let f : normUnitBall A →+* A := (normUnitBall A).subtype
  obtain ⟨w, hw⟩ := hx
  obtain ⟨y, hy⟩ := hSurj (↑w⁻¹ : S)
  have hRed : red (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, ← hw, hy, w.mul_inv, sub_self]
  have hSmall : ‖1 - f x * f y‖ < 1 := by
    have h : ‖f (1 - x * y)‖ < 1 := hKernel _ hRed
    simpa only [map_sub, map_one, map_mul] using h
  have hProd : IsUnit (f x * f y) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hSmall
  have hSum : 1 ≤ max ‖1 - f x * f y‖ ‖f x * f y‖ := by
    calc
      1 = ‖(1 - f x * f y) + f x * f y‖ := by rw [sub_add_cancel, norm_one]
      _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
  have hNormProd : 1 ≤ ‖f x * f y‖ := (le_max_iff.mp hSum).resolve_left (not_le_of_gt hSmall)
  have hNormX : ‖f x‖ = 1 := by
    apply le_antisymm x.property
    calc
      1 ≤ ‖f x * f y‖ := hNormProd
      _ = ‖f x‖ * ‖f y‖ := hMul _ _
      _ ≤ ‖f x‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left y.property (norm_nonneg (f x))
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hProd
  let v : A := ↑u⁻¹
  have hxv : f x * v = 1 := by rw [← hu]; exact u.mul_inv
  have hvx : v * f x = 1 := by rw [← hu]; exact u.inv_mul
  have hNormV : ‖v‖ ≤ 1 := by
    have h := hMul (f x) v
    rw [hxv, norm_one, hNormX, one_mul] at h
    exact h.symm.le
  exact ⟨⟨x, ⟨v, hNormV⟩, Subtype.ext hxv, Subtype.ext hvx⟩, rfl⟩

/-- Over a complete multiplicatively normed ring, the residue map and the
uniformizer gap suffice for determinant descent to a norm-one determinant. -/
theorem exists_unit_mul_matrix_norm_det_eq_one [CompleteSpace A]
    {S ι : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Fintype ι] [DecidableEq ι]
    (red : normUnitBall A →+* S) (hSurj : Function.Surjective red)
    (hKernel : ∀ a : normUnitBall A, red a = 0 ↔ ‖(a : A)‖ < 1)
    (π : normUnitBall A) (hUnit : IsUnit (π : A)) (hπ : ‖(π : A)‖ < 1)
    (hGap : ∀ a : normUnitBall A, ‖(a : A)‖ < 1 → ‖(a : A)‖ ≤ ‖(π : A)‖)
    (H : Matrix ι ι (normUnitBall A)) (hH : H.det ≠ 0) :
    ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι (normUnitBall A)), ‖(L.det : A)‖ = 1 ∧
      (normUnitBall A).subtype.mapMatrix H = (U : Matrix ι ι A) * (normUnitBall A).subtype.mapMatrix L := by
  obtain ⟨U, L, hL, h⟩ := exists_unit_mul_matrix_of_pidReduction (normUnitBall A).subtype red π hUnit hSurj
    (isUnit_normUnitBall_of_reduction_isUnit hMul red hSurj fun a => (hKernel a).mp)
    (fun a ha => normUnitBall_dvd_of_norm_le hMul hUnit a (hGap a ((hKernel a).mp ha)))
    (normUnitBall_piSeparated π hπ) H hH
  exact ⟨U, L, le_antisymm L.det.property (le_of_not_gt (fun hn => hL ((hKernel L.det).mpr hn))), h⟩

omit hMul in
/-- In a field carrying the same norm, an integral matrix with norm-one
determinant and its inverse both have bounded entries. -/
theorem matrix_norms_le_one_of_norm_det_eq_one {F ι : Type*} [NormedField F]
    [Fintype ι] [DecidableEq ι] (f : A →+* F) (hf : ∀ x : A, ‖f x‖ = ‖x‖)
    (L : Matrix ι ι (normUnitBall A)) (hL : ‖(L.det : A)‖ = 1) :
    let g := f.comp (normUnitBall A).subtype
    let M := g.mapMatrix L
    IsUnit M ∧ (∀ i j, ‖M i j‖ ≤ 1) ∧ (∀ i j, ‖M⁻¹ i j‖ ≤ 1) := by
  let g : normUnitBall A →+* F := f.comp (normUnitBall A).subtype
  let M := g.mapMatrix L
  have hBound (a : normUnitBall A) : ‖g a‖ ≤ 1 := (hf (a : A)).trans_le a.property
  have hDet : ‖M.det‖ = 1 := by
    rw [← g.map_det]
    exact (hf (L.det : A)).trans hL
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h => by rw [h, norm_zero] at hDet; exact zero_ne_one hDet
  refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr hd, fun i j => hBound (L i j), fun i j => ?_⟩
  have hInverseNorm : ‖(↑hd.unit⁻¹ : F)‖ = 1 := by
    let u : Fˣ := hd.unit
    let w : F := ↑u⁻¹
    have hVal : (u : F) = M.det := hd.unit_spec
    have hProd : w * M.det = 1 := by rw [← hVal]; exact u.inv_mul
    change ‖w‖ = 1
    calc
      ‖w‖ = ‖w‖ * ‖M.det‖ := by rw [hDet, mul_one]
      _ = ‖w * M.det‖ := (norm_mul _ _).symm
      _ = 1 := by rw [hProd, norm_one]
  have hAdj : g.mapMatrix L.adjugate = M.adjugate := g.map_adjugate L
  change ‖M⁻¹ i j‖ ≤ 1
  rw [Matrix.nonsing_inv_apply M hd, ← hAdj]
  change ‖(↑hd.unit⁻¹ : F) * g (L.adjugate i j)‖ ≤ 1
  rw [norm_mul, hInverseNorm, one_mul]
  exact hBound (L.adjugate i j)

end EValuesFactorization
