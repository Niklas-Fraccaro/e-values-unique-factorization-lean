import EValuesFactorization.LaurentGaugeFiltration

/-! The leading coefficient supplies the stable dimension difference of two Laurent truncations. -/

noncomputable section

open Finset HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι]

private def truncateToLaurentPolynomial (a b : ℤ) (x : K⸨X⸩) : LaurentPolynomial K :=
  ∑ j ∈ Ico a b, AddMonoidAlgebra.single j (x.coeff j)

private theorem truncateToLaurentPolynomial_apply (a b : ℤ) (x : K⸨X⸩) (k : ℤ) :
    truncateToLaurentPolynomial a b x k = if k ∈ Ico a b then x.coeff k else 0 := by
  classical
  change (∑ j ∈ Ico a b, Finsupp.single j (x.coeff j)) k = _
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem laurentGaugeAction_mul_T (H : Matrix ι ι K⸨X⸩)
    (f : LaurentPolynomial K →ₐ[K] K⸨X⸩) (v : ι → LaurentPolynomial K) (m : ℤ) :
    laurentGaugeAction H f (fun i => LaurentPolynomial.T m * v i) =
      f (LaurentPolynomial.T m) • laurentGaugeAction H f v := by
  change H *ᵥ (fun i => f (LaurentPolynomial.T m * v i)) =
    f (LaurentPolynomial.T m) • (H *ᵥ fun i => f (v i))
  have h : (fun i => f (LaurentPolynomial.T m * v i)) =
      f (LaurentPolynomial.T m) • (fun i => f (v i)) :=
    funext fun i => map_mul f (LaurentPolynomial.T m) (v i)
  rw [h, Matrix.mulVec_smul]

private theorem coeff_single_one_mul (m j : ℤ) (x : K⸨X⸩) :
    (single m (1 : K) * x).coeff j = x.coeff (j - m) := by
  conv_lhs => rw [show j = (j - m) + m by omega, HahnSeries.coeff_single_mul_add, one_mul]

private theorem coeff_single_one_smul_apply {J : Type*} (x : J → K⸨X⸩)
    (m j : ℤ) (i : J) :
    ((single m (1 : K) • x) i).coeff j = (x i).coeff (j - m) :=
  coeff_single_one_mul m j (x i)

private theorem coeff_of_vector_shift {J : Type*} {x y : J → K⸨X⸩} {m : ℤ}
    (h : x = single m (1 : K) • y) (i : J) (j : ℤ) :
    (x i).coeff j = (y i).coeff (j - m) := by
  rw [h, coeff_single_one_smul_apply]

private theorem vanishesBelow_of_vector_shift {J : Type*} {x y : J → K⸨X⸩} {m b : ℤ}
    (h : x = single m (1 : K) • y) (hy : ∀ i, LaurentCoeffVanishBelow b (y i)) (i : J) :
    LaurentCoeffVanishBelow (m + b) (x i) := by
  intro j hj
  exact (coeff_of_vector_shift h i j).trans (hy i _ (by omega))

private theorem laurentPolynomialToSeriesAtInfinity_T (m : ℤ) :
    laurentPolynomialToSeriesAtInfinity (LaurentPolynomial.T m : LaurentPolynomial K) =
      single (-m) (1 : K) := by
  change laurentPolynomialToSeries (LaurentPolynomial.invert
    (LaurentPolynomial.T m : LaurentPolynomial K)) = _
  rw [LaurentPolynomial.invert_T]
  exact laurentPolynomialToSeries_single (-m) 1

/-- At the origin, read the first coefficient allowed by the codomain truncation. -/
def laurentGaugeLeadingCoeff (H₀ Hinf : Matrix ι ι K⸨X⸩) (n : ℕ) :
    laurentGaugeCodomain H₀ Hinf n →ₗ[K] (ι → K) where
  toFun v i := (laurentGaugeAction H₀ laurentPolynomialToSeries v.1 i).coeff (-(n : ℤ) - 1)
  map_add' u v := by
    funext i
    change (laurentGaugeAction H₀ laurentPolynomialToSeries (u.1 + v.1) i).coeff _ = _
    rw [map_add, Pi.add_apply, HahnSeries.coeff_add] <;> rfl
  map_smul' c v := by
    funext i
    change (laurentGaugeAction H₀ laurentPolynomialToSeries (c • v.1) i).coeff _ = _
    rw [map_smul, Pi.smul_apply, HahnSeries.coeff_smul] <;> rfl

theorem ker_laurentGaugeLeadingCoeff (H₀ Hinf : Matrix ι ι K⸨X⸩) (n : ℕ) :
    LinearMap.ker (laurentGaugeLeadingCoeff H₀ Hinf n) =
      (laurentGaugeDomain H₀ Hinf n).comap (laurentGaugeCodomain H₀ Hinf n).subtype := by
  apply Submodule.ext
  intro v
  rw [LinearMap.mem_ker]
  change laurentGaugeLeadingCoeff H₀ Hinf n v = 0 ↔ v.1 ∈ laurentGaugeDomain H₀ Hinf n
  constructor
  · intro hv
    refine ⟨?_, v.property.2⟩
    intro i j hj
    by_cases h : j = -(n : ℤ) - 1
    · subst j
      exact congrFun hv i
    · exact v.property.1 i j (by omega)
  · intro hv
    funext i
    exact hv.1 i (-(n : ℤ) - 1) (by omega)

variable [DecidableEq ι]

set_option maxHeartbeats 800000 in
/-- A finite Laurent truncation of the inverse origin gauge realizes every
leading coefficient. Shifting that truncation lowers its highest global
degree, so it eventually also satisfies the infinity condition. -/
theorem exists_surjective_laurentGaugeLeadingCoeff
    (H₀ Hinf : (Matrix ι ι K⸨X⸩)ˣ) :
    ∃ N : ℕ, ∀ n ≥ N, Function.Surjective
      (laurentGaugeLeadingCoeff (H₀ : Matrix ι ι K⸨X⸩) (Hinf : Matrix ι ι K⸨X⸩) n) := by
  let A : Matrix ι ι K⸨X⸩ := H₀
  let B : Matrix ι ι K⸨X⸩ := Hinf
  let Ai : Matrix ι ι K⸨X⸩ := ↑H₀⁻¹
  let f : LaurentPolynomial K →ₐ[K] K⸨X⸩ := laurentPolynomialToSeries
  let fInf : LaurentPolynomial K →ₐ[K] K⸨X⸩ := laurentPolynomialToSeriesAtInfinity
  obtain ⟨a, ha⟩ := exists_uniform_laurentCoeffVanishBelow (fun ij : ι × ι => A ij.1 ij.2)
  obtain ⟨b, hb⟩ := exists_uniform_laurentCoeffVanishBelow (fun ij : ι × ι => B ij.1 ij.2)
  obtain ⟨c, hc⟩ := exists_uniform_laurentCoeffVanishBelow (fun ij : ι × ι => Ai ij.1 ij.2)
  let u := -a
  let N := (u - b).toNat
  refine ⟨N, fun n hn d => ?_⟩
  let target (i : ι) : K⸨X⸩ := single (-1 : ℤ) (d i)
  let w := Ai *ᵥ target
  let P (i : ι) : LaurentPolynomial K := truncateToLaurentPolynomial (c - 1) u (w i)
  let v (i : ι) : LaurentPolynomial K := LaurentPolynomial.T (-(n : ℤ)) * P i
  have hw (i : ι) : LaurentCoeffVanishBelow (c - 1) (w i) := by
    rw [sub_eq_add_neg]
    apply laurentCoeffVanishBelow_mulVec Ai (fun i j => hc (i, j)) _
    intro j
    exact laurentCoeffVanishBelow_iff_orderTop.mpr orderTop_single_le
  have hOriginDiff (i : ι) : LaurentCoeffVanishBelow u (f (P i) - w i) := by
    intro k hk
    change (laurentPolynomialToSeries (P i) - w i).coeff k = 0
    rw [HahnSeries.coeff_sub, laurentPolynomialToSeries_coeff]
    dsimp only [P]
    rw [truncateToLaurentPolynomial_apply]
    by_cases hl : c - 1 ≤ k
    · rw [if_pos (mem_Ico.mpr ⟨hl, hk⟩), sub_self]
    · have hZero := hw i k (lt_of_not_ge hl)
      rw [if_neg fun h => hl (mem_Ico.mp h).1, hZero, sub_self]
  have hAinv : A *ᵥ w = target := by
    change A *ᵥ (Ai *ᵥ target) = _
    rw [Matrix.mulVec_mulVec, show A * Ai = 1 from H₀.mul_inv, Matrix.one_mulVec]
  have hOrigin (i : ι) (k : ℤ) (hk : k < 0) :
      (laurentGaugeAction A f P i).coeff k = (target i).coeff k := by
    have h := laurentCoeffVanishBelow_mulVec A (v := (fun j => f (P j)) - w)
      (fun i j => ha (i, j)) hOriginDiff i
    rw [Matrix.mulVec_sub, hAinv] at h
    have hz := h k (by simpa only [u, add_neg_cancel] using hk)
    simpa only [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] using hz
  have hInfP (i : ι) : LaurentCoeffVanishBelow (-u) (fInf (P i)) := by
    intro k hk
    change (laurentPolynomialToSeriesAtInfinity (P i)).coeff k = 0
    rw [laurentPolynomialToSeriesAtInfinity_coeff]
    dsimp only [P]
    rw [truncateToLaurentPolynomial_apply, if_neg fun h => (by omega : ¬ -k < u) (mem_Ico.mp h).2]
  have hInf (i : ι) : LaurentCoeffVanishBelow (b + -u) (laurentGaugeAction B fInf P i) :=
    laurentCoeffVanishBelow_mulVec B (fun i j => hb (i, j)) hInfP i
  have hShiftOrigin : laurentGaugeAction A f v =
      single (-(n : ℤ)) (1 : K) • laurentGaugeAction A f P := by
    dsimp only [v]
    rw [laurentGaugeAction_mul_T]
    exact congrArg (fun q : K⸨X⸩ => q • laurentGaugeAction A f P)
      (laurentPolynomialToSeries_single (-(n : ℤ)) (1 : K))
  have hShiftInf : laurentGaugeAction B fInf v =
      single (n : ℤ) (1 : K) • laurentGaugeAction B fInf P := by
    dsimp only [v]
    rw [laurentGaugeAction_mul_T]
    have hMap : fInf (LaurentPolynomial.T (-(n : ℤ))) = single (n : ℤ) (1 : K) := by
      simpa only [neg_neg] using laurentPolynomialToSeriesAtInfinity_T (K := K) (-(n : ℤ))
    rw [hMap]
  have hOriginP (i : ι) : LaurentCoeffVanishBelow (-1) (laurentGaugeAction A f P i) := by
    intro k hk
    have ht : LaurentCoeffVanishBelow (-1) (target i) :=
      laurentCoeffVanishBelow_iff_orderTop.mpr orderTop_single_le
    exact (hOrigin i k (by omega)).trans (ht k hk)
  have hOriginMem (i : ι) : LaurentCoeffVanishBelow (-(n : ℤ) - 1) (laurentGaugeAction A f v i) :=
    vanishesBelow_of_vector_shift hShiftOrigin hOriginP i
  have hInfMem (i : ι) : LaurentCoeffVanishBelow (-(n : ℤ)) (laurentGaugeAction B fInf v i) := by
    have hN : u - b ≤ (N : ℤ) := by dsimp only [N]; omega
    have hn' : (N : ℤ) ≤ n := by exact_mod_cast hn
    exact (vanishesBelow_of_vector_shift hShiftInf hInf i).mono (by omega)
  refine ⟨⟨v, hOriginMem, hInfMem⟩, ?_⟩
  funext i
  change (laurentGaugeAction A f v i).coeff (-(n : ℤ) - 1) = d i
  rw [coeff_of_vector_shift hShiftOrigin,
    show -(n : ℤ) - 1 - -(n : ℤ) = -1 by omega, hOrigin i (-1) (by decide)]
  exact coeff_single_same _ _

/-- The two-gauge Laurent truncations differ eventually by exactly one
copy of the coefficient vector space. -/
theorem exists_finrank_laurentGaugeCodomain_eq
    (H₀ Hinf : (Matrix ι ι K⸨X⸩)ˣ) :
    ∃ N : ℕ, ∀ n ≥ N,
      Module.finrank K (laurentGaugeCodomain (H₀ : Matrix ι ι K⸨X⸩) (Hinf : Matrix ι ι K⸨X⸩) n) =
        Module.finrank K (laurentGaugeDomain (H₀ : Matrix ι ι K⸨X⸩) (Hinf : Matrix ι ι K⸨X⸩) n) +
          Fintype.card ι := by
  obtain ⟨N, hN⟩ := exists_surjective_laurentGaugeLeadingCoeff H₀ Hinf
  refine ⟨N, fun n hn => ?_⟩
  let A : Matrix ι ι K⸨X⸩ := H₀
  let B : Matrix ι ι K⸨X⸩ := Hinf
  let C := laurentGaugeCodomain A B n
  let D := laurentGaugeDomain A B n
  let f := laurentGaugeLeadingCoeff A B n
  letI : FiniteDimensional K C := finiteDimensional_laurentGaugeFiltration H₀ Hinf _ _
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have hRange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (hN n hn)
  have hTop : Module.finrank K (⊤ : Submodule K (ι → K)) = Fintype.card ι :=
    (Submodule.topEquiv (R := K) (M := ι → K)).finrank_eq.trans
      (Module.finrank_fintype_fun_eq_card K)
  have hKer : Module.finrank K (LinearMap.ker f) = Module.finrank K D := by
    rw [show LinearMap.ker f = D.comap C.subtype from ker_laurentGaugeLeadingCoeff A B n]
    exact (Submodule.comapSubtypeEquivOfLe (laurentGaugeDomain_le_codomain A B n)).finrank_eq
  rw [hRange, hTop, hKer, Nat.add_comm] at hr
  exact hr.symm

end EValuesFactorization
