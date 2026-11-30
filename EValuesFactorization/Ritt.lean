import EValuesFactorization.Units
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The rational directions of finite exponential supports, as used in Ritt factorization. -/

namespace EValuesFactorization

noncomputable section

local notation "k" => WideE.AlgebraicComplex
local instance : Algebra k exponentialAlgebra := exponentialAlgebra.algebra

/-- The rational span of the differences between exponents in a finite sum. -/
def supportDirection (p : AddMonoidAlgebra k k) : Submodule ℚ k :=
  Submodule.span ℚ {d | ∃ a ∈ p.support, ∃ b ∈ p.support, d = a - b}

theorem supportDirection_le_iff (p : AddMonoidAlgebra k k) (L : Submodule ℚ k) :
    supportDirection p ≤ L ↔ ∀ a ∈ p.support, ∀ b ∈ p.support, a - b ∈ L := by
  rw [supportDirection, Submodule.span_le]
  constructor
  · exact fun h a ha b hb => h ⟨a, ha, b, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb

/-- Multiplication by a nonzero monomial translates the support, preserving its direction. -/
theorem supportDirection_single_mul (p : AddMonoidAlgebra k k) (a : k) {c : k}
    (hc : c ≠ 0) : supportDirection (AddMonoidAlgebra.single a c * p) = supportDirection p := by
  rw [supportDirection, supportDirection, AddMonoidAlgebra.support_single_mul p c
    (fun _ => mul_eq_zero_iff_left hc)]
  congr 1
  ext d
  simp only [Set.mem_setOf_eq, Finset.mem_map, addLeftEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hd⟩
    exact ⟨u, hu, v, hv, by simpa only [add_sub_add_left_eq_sub] using hd⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨a + u, ⟨u, hu, rfl⟩, a + v, ⟨v, hv, rfl⟩, (by simp only [add_sub_add_left_eq_sub])⟩

/-- All support differences in a product lie in the sum of the two directions. -/
theorem supportDirection_mul_le (p q : AddMonoidAlgebra k k) :
    supportDirection (p * q) ≤ supportDirection p ⊔ supportDirection q := by
  classical
  apply (supportDirection_le_iff _ _).mpr
  intro a ha b hb
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q ha)
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul p q hb)
  rw [add_sub_add_comm]
  exact Submodule.add_mem_sup
    ((supportDirection_le_iff _ _).mp le_rfl u hu x hx)
    ((supportDirection_le_iff _ _).mp le_rfl v hv y hy)

private theorem exists_mem_support_mul_of_isMaxOn
    (d : k →+ ℚ) {p q : AddMonoidAlgebra k k} {i j : ℚ}
    (hp : ∀ a ∈ p.support, d a ≤ i) (hq : ∀ b ∈ q.support, d b ≤ j)
    (hpi : ∃ a ∈ p.support, d a = i) (hqj : ∃ b ∈ q.support, d b = j) :
    ∃ c ∈ (p * q).support, d c = i + j := by
  classical
  let p₀ : AddMonoidAlgebra k k := p.filter (fun a => d a = i)
  let q₀ : AddMonoidAlgebra k k := q.filter (fun b => d b = j)
  obtain ⟨a, ha, hai⟩ := hpi
  obtain ⟨b, hb, hbj⟩ := hqj
  have hpa : a ∈ p₀.support := Finset.mem_filter.mpr ⟨ha, hai⟩
  have hqb : b ∈ q₀.support := Finset.mem_filter.mpr ⟨hb, hbj⟩
  letI : IsDomain (AddMonoidAlgebra k k) :=
    algebraicExponentialGroupAlgebraEquiv.injective.isDomain
      algebraicExponentialGroupAlgebraEquiv.toRingEquiv
  have hprod : p₀ * q₀ ≠ 0 :=
    mul_ne_zero (Finsupp.support_nonempty_iff.mp ⟨a, hpa⟩)
      (Finsupp.support_nonempty_iff.mp ⟨b, hqb⟩)
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.mpr hprod
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_mul p₀ q₀ hc)
  have hdc : d c = i + j := by
    rw [← huv, map_add, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
  have htop (x : k) (hx : x ∈ p.support) (y : k) (hy : y ∈ q.support)
      (hxy : x + y = c) : d x = i ∧ d y = j := by
    have hdxy := congrArg d hxy
    rw [map_add, hdc] at hdxy
    exact ⟨by linarith [hp x hx, hq y hy], by linarith [hp x hx, hq y hy]⟩
  have hcoeff : (p * q) c = (p₀ * q₀) c := by
    simp only [AddMonoidAlgebra.mul_apply, Finsupp.sum, p₀, q₀, Finsupp.support_filter,
      Finset.sum_filter, Finsupp.filter_apply]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxi : d x = i
    · rw [if_pos hxi]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hyj : d y = j
      · simp only [hxi, hyj, if_true]
      · rw [if_neg hyj, if_neg (fun hxy => hyj (htop x hx y hy hxy).2)]
    · rw [if_neg hxi]
      exact Finset.sum_eq_zero fun y hy => if_neg (fun hxy => hxi (htop x hx y hy hxy).1)
  refine ⟨c, Finsupp.mem_support_iff.mpr ?_, hdc⟩
  rw [hcoeff]
  exact Finsupp.mem_support_iff.mp hc

private theorem supportDirection_le_mul_left {p q : AddMonoidAlgebra k k} (hp : p ≠ 0)
    (hq : q ≠ 0) : supportDirection p ≤ supportDirection (p * q) := by
  apply (supportDirection_le_iff _ _).mpr
  intro x hx y hy
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let d : k →+ ℚ := φ.toAddMonoidHom
  obtain ⟨a, ha, hmaxp⟩ :=
    p.support.exists_max_image d (Finsupp.support_nonempty_iff.mpr hp)
  obtain ⟨b, hb, hmaxq⟩ :=
    q.support.exists_max_image d (Finsupp.support_nonempty_iff.mpr hq)
  obtain ⟨a', ha', hminp⟩ :=
    p.support.exists_min_image d (Finsupp.support_nonempty_iff.mpr hp)
  obtain ⟨b', hb', hminq⟩ :=
    q.support.exists_min_image d (Finsupp.support_nonempty_iff.mpr hq)
  obtain ⟨c, hc, hdc⟩ := exists_mem_support_mul_of_isMaxOn d hmaxp hmaxq
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  obtain ⟨c', hc', hdc'⟩ := exists_mem_support_mul_of_isMaxOn (-d)
    (fun u hu => neg_le_neg (hminp u hu)) (fun u hu => neg_le_neg (hminq u hu))
    ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
  change -(d c') = -(d a') + -(d b') at hdc'
  have hcc' : d (c - c') = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ ((supportDirection_le_iff _ _).mp le_rfl c hc c' hc')
  rw [map_sub] at hcc'
  change d (x - y) = 0
  rw [map_sub]
  have heq : d a = d a' := by
    linarith [hminp a ha, hminq b hb]
  linarith [hminp x hx, hminp y hy, hmaxp x hx, hmaxp y hy]

/-- For a product of two nonzero elements, the rational support direction is exactly
the sum of the two directions. -/
theorem supportDirection_mul {p q : AddMonoidAlgebra k k} (hp : p ≠ 0) (hq : q ≠ 0) :
    supportDirection (p * q) = supportDirection p ⊔ supportDirection q := by
  apply le_antisymm (supportDirection_mul_le p q)
  exact sup_le (supportDirection_le_mul_left hp hq)
    (mul_comm q p ▸ supportDirection_le_mul_left hq hp)


/-- The direction of the unique exponential support of a coefficient-ring element. -/
def exponentialSupportDirection (x : exponentialAlgebra) : Submodule ℚ k :=
  supportDirection (algebraicExponentialGroupAlgebraEquiv.symm x)

theorem exponentialSupportDirection_mul {x y : exponentialAlgebra} (hx : x ≠ 0) (hy : y ≠ 0) :
    exponentialSupportDirection (x * y) =
      exponentialSupportDirection x ⊔ exponentialSupportDirection y := by
  let e := algebraicExponentialGroupAlgebraEquiv.symm
  unfold exponentialSupportDirection
  rw [map_mul]
  exact supportDirection_mul (e.toRingEquiv.map_ne_zero_iff.mpr hx)
    (e.toRingEquiv.map_ne_zero_iff.mpr hy)

private theorem exponentialEval_mapDomain_polynomial (a b : k) (p : Polynomial k) :
    exponentialEval (Finsupp.mapDomain (fun n : ℕ => a + n • b) p.toFinsupp) =
      Complex.exp (a : ℂ) * p.eval₂ (algebraMap k ℂ) (Complex.exp (b : ℂ)) := by
  classical
  rw [Finsupp.mapDomain, map_finsuppSum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Finset.mul_sum]
  simp only [Finsupp.sum, Polynomial.support_toFinsupp]
  apply Finset.sum_congr rfl
  intro n _
  rw [exponentialEval_single]
  change algebraMap k ℂ (p.coeff n) * Complex.exp (algebraMap k ℂ (a + n • b)) =
    Complex.exp (algebraMap k ℂ a) * (algebraMap k ℂ (p.coeff n) *
      Complex.exp (algebraMap k ℂ b) ^ n)
  rw [map_add, map_nsmul, Complex.exp_add, nsmul_eq_mul, Complex.exp_nat_mul]
  ring

private theorem affine_nsmul_injective (a : k) {b : k} (hb : b ≠ 0) :
    Function.Injective (fun n : ℕ => a + n • b) := by
  intro m n h
  have hn : (m : ℚ) = (n : ℚ) := (smul_left_injective ℚ hb) (by
    simpa only [Nat.cast_smul_eq_nsmul] using add_left_cancel h)
  exact_mod_cast hn

private theorem supportDirection_mapDomain_polynomial_le (a b : k) (p : Polynomial k)
    (hb : b ≠ 0) :
    supportDirection (Finsupp.mapDomain (fun n : ℕ => a + n • b) p.toFinsupp) ≤
      Submodule.span ℚ {b} := by
  classical
  apply (supportDirection_le_iff _ _).mpr
  rw [Finsupp.mapDomain_support_of_injective (affine_nsmul_injective a hb)]
  intro u hu v hv
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hv
  rw [add_sub_add_left_eq_sub]
  apply Submodule.sub_mem
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)

private theorem preimage_support_nontrivial {x : exponentialAlgebra} (hx : x ≠ 0)
    (hxu : ¬ IsUnit x) :
    ∃ a ∈ (algebraicExponentialGroupAlgebraEquiv.symm x).support,
      ∃ b ∈ (algebraicExponentialGroupAlgebraEquiv.symm x).support, a ≠ b := by
  classical
  let p := algebraicExponentialGroupAlgebraEquiv.symm x
  have hp : p ≠ 0 := fun h => hx (algebraicExponentialGroupAlgebraEquiv.symm.injective
    (h.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hp
  by_contra! h
  have hsingle : p = Finsupp.single a (p a) := by
    apply Finsupp.eq_single_iff.mpr
    exact ⟨fun b hb => Finset.mem_singleton.mpr (h a ha b hb).symm, rfl⟩
  have hval : exponentialEval p = (x : ℂ) :=
    congrArg Subtype.val (algebraicExponentialGroupAlgebraEquiv.apply_symm_apply x)
  have hcoeff : (p a : ℂ) ≠ 0 :=
    fun hz => (Finsupp.mem_support_iff.mp ha) (Subtype.ext hz)
  apply hxu (isUnit_exponentialAlgebra_iff_algebraicScalarExp x |>.mpr ?_)
  refine ⟨p a, a, mem_algebraicClosure_iff.mp (p a).property, hcoeff,
    mem_algebraicClosure_iff.mp a.property, ?_⟩
  rw [← hval, hsingle, exponentialEval_single, Finsupp.single_eq_same]

/-- A simple element determines its claimed rational line from its support alone. -/
theorem IsSimpleOnLine.supportDirection_eq {x : exponentialAlgebra} {L : Submodule ℚ k}
    (hx : IsSimpleOnLine x L) : exponentialSupportDirection x = L := by
  obtain ⟨hx0, hxu, a, b, p, hb, rfl, hval⟩ := hx
  have hp : algebraicExponentialGroupAlgebraEquiv.symm x =
      Finsupp.mapDomain (fun n : ℕ => a + n • b) p.toFinsupp := by
    apply exponentialEval_injective exponentialIndependence
    rw [exponentialEval_mapDomain_polynomial]
    exact (congrArg Subtype.val (algebraicExponentialGroupAlgebraEquiv.apply_symm_apply x)).trans hval
  have hle : exponentialSupportDirection x ≤ Submodule.span ℚ {b} := by
    unfold exponentialSupportDirection
    rw [hp]
    exact supportDirection_mapDomain_polynomial_le a b p hb
  obtain ⟨u, hu, v, hv, huv⟩ := preimage_support_nontrivial hx0 hxu
  have hd : u - v ∈ exponentialSupportDirection x :=
    Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hle hd)
  have hr0 : r ≠ 0 := by
    intro h
    apply huv (sub_eq_zero.mp ?_)
    simpa [h] using hr.symm
  apply le_antisymm hle
  rw [← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr0) b, hr]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hd

/-- A finite support contained in a rational affine line lies on a translate of
a nonnegative integer lattice in that direction. -/
private theorem exists_affine_nsmul_support (p : AddMonoidAlgebra k k) (hp : p ≠ 0)
    {b : k} (hline : supportDirection p ≤ Submodule.span ℚ {b}) :
    ∃ (a d : k) (r : ℚ), r ≠ 0 ∧ d = r • b ∧
      (p.support : Set k) ⊆ Set.range (fun n : ℕ => a + n • d) := by
  classical
  obtain ⟨a₀, ha₀⟩ := Finsupp.support_nonempty_iff.mpr hp
  have repr (u : k) (hu : u ∈ p.support) : ∃ q : ℚ, u = a₀ + q • b := by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp
      ((supportDirection_le_iff _ _).mp hline u hu a₀ ha₀)
    exact ⟨q, by rw [hq]; abel⟩
  let q (u : k) : ℚ := if hu : u ∈ p.support then (repr u hu).choose else 0
  have hq (u : k) (hu : u ∈ p.support) : u = a₀ + q u • b := by
    simpa only [q, dif_pos hu] using (repr u hu).choose_spec
  obtain ⟨a, ha, hmin⟩ := p.support.exists_min_image q ⟨a₀, ha₀⟩
  let t (u : k) : ℚ := q u - q a
  let D : ℕ := ∏ u ∈ p.support, (t u).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun u _ => (t u).den_nz
  refine ⟨a, (D : ℚ)⁻¹ • b, (D : ℚ)⁻¹, inv_ne_zero hD, rfl, ?_⟩
  intro u hu
  have hu' : u ∈ p.support := hu
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u => (t u).den) hu'
  have hnum : 0 ≤ (t u).num := Rat.num_nonneg.mpr (sub_nonneg.mpr (hmin u hu'))
  let n : ℕ := (t u).num.toNat * c
  have hn : (n : ℚ) = ((t u).num : ℚ) * (c : ℚ) := by
    rw [Nat.cast_mul]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum)
  have hden : ((t u).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (t u).den_nz
  have hratio : (n : ℚ) * (D : ℚ)⁻¹ = t u := by
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hD).mpr
    change (n : ℚ) = t u * ((∏ v ∈ p.support, (t v).den : ℕ) : ℚ)
    rw [hn, hc, Nat.cast_mul]
    have hfrac : ((t u).num : ℚ) = t u * ((t u).den : ℚ) := by
      apply (div_eq_iff hden).mp
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using (t u).num_divInt_den
    rw [hfrac, mul_assoc]
  refine ⟨n, ?_⟩
  symm
  calc
    u = a₀ + q u • b := hq u hu'
    _ = (a₀ + q a • b) + t u • b := by
      change _ = _ + (q u - q a) • b
      rw [sub_smul]
      abel
    _ = a + t u • b := by rw [← hq a ha]
    _ = a + n • ((D : ℚ)⁻¹ • b) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hratio]

/-- A nonzero nonunit whose support is contained in an affine rational line
can be written as a monomial times a polynomial in a single exponential. -/
theorem isSimpleOnLine_of_supportDirection_le {x : exponentialAlgebra} (hx : x ≠ 0)
    (hxu : ¬ IsUnit x) {b : k} (hb : b ≠ 0)
    (hline : exponentialSupportDirection x ≤ Submodule.span ℚ {b}) :
    IsSimpleOnLine x (Submodule.span ℚ {b}) := by
  classical
  let p := algebraicExponentialGroupAlgebraEquiv.symm x
  have hp : p ≠ 0 := fun h => hx (algebraicExponentialGroupAlgebraEquiv.symm.injective
    (h.trans (map_zero _).symm))
  obtain ⟨a, d, r, hr, rfl, hsupp⟩ := exists_affine_nsmul_support p hp hline
  have hd : r • b ≠ 0 := smul_ne_zero hr hb
  let f (n : ℕ) : k := a + n • (r • b)
  have hf : Function.Injective f := affine_nsmul_injective a hd
  let q := Polynomial.ofFinsupp (Finsupp.comapDomain f p hf.injOn)
  have hmap : Finsupp.mapDomain f q.toFinsupp = p :=
    Finsupp.mapDomain_comapDomain f hf p hsupp
  refine ⟨hx, hxu, a, r • b, q, hd, Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr hr) b, ?_⟩
  calc
    (x : ℂ) = exponentialEval p :=
      (congrArg Subtype.val (algebraicExponentialGroupAlgebraEquiv.apply_symm_apply x)).symm
    _ = exponentialEval (Finsupp.mapDomain f q.toFinsupp) := congrArg exponentialEval hmap.symm
    _ = _ := exponentialEval_mapDomain_polynomial a (r • b) q

/-- The polynomial definition of simplicity is equivalent to the corresponding
affine support condition. -/
theorem isSimpleOnLine_span_iff {x : exponentialAlgebra} {b : k} (hb : b ≠ 0) :
    IsSimpleOnLine x (Submodule.span ℚ {b}) ↔
      x ≠ 0 ∧ ¬ IsUnit x ∧ exponentialSupportDirection x ≤ Submodule.span ℚ {b} := by
  constructor
  · exact fun hx => ⟨hx.1, hx.2.1, hx.supportDirection_eq.le⟩
  · exact fun ⟨hx, hxu, hline⟩ => isSimpleOnLine_of_supportDirection_le hx hxu hb hline

/-- Simple factors on the same rational line can be combined into one simple factor. -/
theorem IsSimpleOnLine.mul {x y : exponentialAlgebra} {L : Submodule ℚ k}
    (hx : IsSimpleOnLine x L) (hy : IsSimpleOnLine y L) : IsSimpleOnLine (x * y) L := by
  obtain ⟨_, b, _, hb, hline, _⟩ := hx.2.2
  subst L
  apply isSimpleOnLine_of_supportDirection_le (mul_ne_zero hx.1 hy.1)
    (fun h => hx.2.1 (isUnit_of_mul_isUnit_left h)) hb
  unfold exponentialSupportDirection
  rw [map_mul]
  exact (supportDirection_mul_le _ _).trans
    (sup_le hx.supportDirection_eq.le hy.supportDirection_eq.le)

/-- Every nonunit divisor of a simple factor is simple on the same line. -/
theorem IsSimpleOnLine.of_dvd {x y : exponentialAlgebra} {L : Submodule ℚ k}
    (hx : IsSimpleOnLine x L) (h : y ∣ x) (hny : ¬ IsUnit y) : IsSimpleOnLine y L := by
  obtain ⟨_, b, _, hb, hline, _⟩ := hx.2.2
  subst L
  obtain ⟨z, hz⟩ := h
  have hprod : y * z ≠ 0 := hz ▸ hx.1
  have hy := left_ne_zero_of_mul hprod
  have hz0 := right_ne_zero_of_mul hprod
  apply isSimpleOnLine_of_supportDirection_le hy hny hb
  rw [← hx.supportDirection_eq, hz, exponentialSupportDirection_mul hy hz0]
  exact le_sup_left

/-- Every common divisor of simple factors on different lines is a unit. -/
theorem IsSimpleOnLine.isUnit_common_dvd_of_ne {x y d : exponentialAlgebra}
    {L M : Submodule ℚ k} (hx : IsSimpleOnLine x L) (hy : IsSimpleOnLine y M)
    (hne : L ≠ M) (hdx : d ∣ x) (hdy : d ∣ y) : IsUnit d := by
  by_contra hd
  exact hne ((hx.of_dvd hdx hd).supportDirection_eq.symm.trans
    (hy.of_dvd hdy hd).supportDirection_eq)

/-- An irreducible exponential element cannot divide a simple factor. -/
theorem IsSimpleOnLine.not_dvd_of_irreducible {x d : exponentialAlgebra}
    {L : Submodule ℚ k} (hx : IsSimpleOnLine x L) (hd : Irreducible d) : ¬ d ∣ x := by
  intro hdx
  exact (hx.of_dvd hdx hd.not_isUnit).not_irreducible exponentialIndependence hd

theorem SimpleClassOnLine.mul {L : Submodule ℚ k} {c d : FactorClasses exponentialAlgebra}
    (hc : SimpleClassOnLine L c) (hd : SimpleClassOnLine L d) : SimpleClassOnLine L (c * d) := by
  obtain ⟨x, hx, rfl, hsx⟩ := hc
  obtain ⟨y, hy, rfl, hsy⟩ := hd
  exact ⟨x * y, mul_ne_zero hx hy, Subtype.ext Associates.mk_mul_mk.symm, hsx.mul hsy⟩

/-- Two labels for the same simple associate class are equal. -/
theorem SimpleClassOnLine.line_unique {L M : Submodule ℚ k}
    {c : FactorClasses exponentialAlgebra}
    (hL : SimpleClassOnLine L c) (hM : SimpleClassOnLine M c) : L = M := by
  obtain ⟨x, hx, rfl, hL⟩ := hL
  exact hL.supportDirection_eq.symm.trans
    (((simpleClassOnLine_of_iff hx M).mp hM).supportDirection_eq)

end

end EValuesFactorization
