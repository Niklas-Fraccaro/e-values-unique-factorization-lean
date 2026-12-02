import LaurentLogSeriesEmbedding
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite Laurent-vector filtrations defined by two local formal gauges. -/

noncomputable section

open Finset HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K]

/-- Every coefficient at degree below the integer cutoff vanishes. -/
def LaurentCoeffVanishBelow (b : ℤ) (x : K⸨X⸩) : Prop :=
  ∀ j : ℤ, j < b → x.coeff j = 0

theorem LaurentCoeffVanishBelow.mono {a b : ℤ} {x : K⸨X⸩}
    (hab : a ≤ b) (hx : LaurentCoeffVanishBelow b x) : LaurentCoeffVanishBelow a x :=
  fun j hj => hx j (hj.trans_le hab)

theorem laurentCoeffVanishBelow_iff_orderTop {b : ℤ} {x : K⸨X⸩} :
    LaurentCoeffVanishBelow b x ↔ (b : WithTop ℤ) ≤ x.orderTop := by
  constructor
  · intro hx
    by_contra! h
    have ht : x.orderTop ≠ ⊤ := ne_of_lt (h.trans_le le_top)
    let m := x.orderTop.untop ht
    have hm : x.orderTop = (m : WithTop ℤ) := (WithTop.coe_untop _ ht).symm
    rw [hm, WithTop.coe_lt_coe] at h
    exact coeff_orderTop_ne hm (hx m h)
  · intro hx j hj
    exact coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj).trans_le hx)

theorem LaurentCoeffVanishBelow.mul {a b : ℤ} {x y : K⸨X⸩}
    (hx : LaurentCoeffVanishBelow a x) (hy : LaurentCoeffVanishBelow b y) :
    LaurentCoeffVanishBelow (a + b) (x * y) := by
  apply laurentCoeffVanishBelow_iff_orderTop.mpr
  rw [WithTop.coe_add]
  exact (add_le_add (laurentCoeffVanishBelow_iff_orderTop.mp hx)
    (laurentCoeffVanishBelow_iff_orderTop.mp hy)).trans orderTop_add_le_mul

private theorem exists_laurentCoeffVanishBelow (x : K⸨X⸩) : ∃ b : ℤ, LaurentCoeffVanishBelow b x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, fun _ _ => coeff_zero⟩
  · have ht := ne_zero_iff_orderTop.mp hx
    exact ⟨x.orderTop.untop ht, laurentCoeffVanishBelow_iff_orderTop.mpr
      (WithTop.coe_untop _ ht).le⟩

theorem exists_uniform_laurentCoeffVanishBelow {J : Type*} [Fintype J] (v : J → K⸨X⸩) :
    ∃ b : ℤ, ∀ i, LaurentCoeffVanishBelow b (v i) := by
  choose b hb using fun i => exists_laurentCoeffVanishBelow (v i)
  let m := univ.sup (fun i : J => (-b i).toNat)
  refine ⟨-(m : ℤ), fun i => ?_⟩
  have hi : (-b i).toNat ≤ m := le_sup (f := fun i : J => (-b i).toNat) (mem_univ i)
  exact LaurentCoeffVanishBelow.mono (by omega) (hb i)

/-- The local expansion at infinity reverses the Laurent exponents. -/
abbrev laurentPolynomialToSeriesAtInfinity : LaurentPolynomial K →ₐ[K] K⸨X⸩ :=
  laurentPolynomialToSeries.comp (LaurentPolynomial.invert (R := K)).toAlgHom

theorem laurentPolynomialToSeriesAtInfinity_coeff (P : LaurentPolynomial K) (j : ℤ) :
    (laurentPolynomialToSeriesAtInfinity P).coeff j = P (-j) := by
  change (laurentPolynomialToSeries (LaurentPolynomial.invert P)).coeff j = _
  rw [laurentPolynomialToSeries_coeff, LaurentPolynomial.invert_apply]

variable [Fintype ι]

theorem laurentCoeffVanishBelow_mulVec (H : Matrix ι ι K⸨X⸩) {v : ι → K⸨X⸩} {a b : ℤ}
    (hH : ∀ i j, LaurentCoeffVanishBelow a (H i j))
    (hv : ∀ j, LaurentCoeffVanishBelow b (v j)) (i : ι) :
    LaurentCoeffVanishBelow (a + b) ((H *ᵥ v) i) := by
  intro k hk
  rw [Matrix.mulVec, dotProduct, HahnSeries.coeff_sum]
  exact sum_eq_zero fun j _ => (LaurentCoeffVanishBelow.mul (hH i j) (hv j)) k hk

/-- Apply a local gauge after expanding the coordinates of a finite Laurent vector. -/
def laurentGaugeAction (H : Matrix ι ι K⸨X⸩) (f : LaurentPolynomial K →ₐ[K] K⸨X⸩) :
    (ι → LaurentPolynomial K) →ₗ[K] (ι → K⸨X⸩) where
  toFun v := H *ᵥ fun j => f (v j)
  map_add' v w := by
    have he : (fun j => f ((v + w) j)) = (fun j => f (v j)) + fun j => f (w j) :=
      funext fun j => map_add f (v j) (w j)
    rw [he, Matrix.mulVec_add]
  map_smul' c v := by
    have hmap (x : LaurentPolynomial K) : f (c • x) = HahnSeries.C c * f x := by
      rw [LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.C_eq_algebraMap,
        f.commutes, LaurentSeries.algebraMap_apply]
    funext i
    simp only [RingHom.id_apply, Matrix.mulVec, dotProduct, Pi.smul_apply]
    simp_rw [hmap, ← HahnSeries.C_mul_eq_smul, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-- Simultaneous lower bounds on the origin and infinity gauge coordinates. -/
def laurentGaugeFiltration (H₀ Hinf : Matrix ι ι K⸨X⸩) (a b : ℤ) :
    Submodule K (ι → LaurentPolynomial K) where
  carrier := {v |
    (∀ i, LaurentCoeffVanishBelow a ((laurentGaugeAction H₀ laurentPolynomialToSeries v) i)) ∧
      (∀ i, LaurentCoeffVanishBelow b
        ((laurentGaugeAction Hinf laurentPolynomialToSeriesAtInfinity v) i))}
  zero_mem' := by
    change (∀ i, LaurentCoeffVanishBelow a (((laurentGaugeAction H₀ laurentPolynomialToSeries) 0) i)) ∧
      (∀ i, LaurentCoeffVanishBelow b (((laurentGaugeAction Hinf laurentPolynomialToSeriesAtInfinity) 0) i))
    simp only [map_zero, Pi.zero_apply, LaurentCoeffVanishBelow, coeff_zero, implies_true, and_true]
  add_mem' hu hv := by
    have hAdd (H : Matrix ι ι K⸨X⸩) (f : LaurentPolynomial K →ₐ[K] K⸨X⸩)
        {a : ℤ} {u v : ι → LaurentPolynomial K}
        (hu : ∀ i, LaurentCoeffVanishBelow a (laurentGaugeAction H f u i))
        (hv : ∀ i, LaurentCoeffVanishBelow a (laurentGaugeAction H f v i)) (i : ι) :
        LaurentCoeffVanishBelow a (laurentGaugeAction H f (u + v) i) := by
      intro k hk
      rw [map_add, Pi.add_apply, coeff_add, hu i k hk, hv i k hk, add_zero]
    exact ⟨hAdd _ _ hu.1 hv.1, hAdd _ _ hu.2 hv.2⟩
  smul_mem' c u hu := by
    have hSmul (H : Matrix ι ι K⸨X⸩) (f : LaurentPolynomial K →ₐ[K] K⸨X⸩)
        {a : ℤ} (hu : ∀ i, LaurentCoeffVanishBelow a (laurentGaugeAction H f u i)) (i : ι) :
        LaurentCoeffVanishBelow a (laurentGaugeAction H f (c • u) i) := by
      intro k hk
      rw [map_smul, Pi.smul_apply, HahnSeries.coeff_smul, hu i k hk, smul_zero]
    exact ⟨hSmul _ _ hu.1, hSmul _ _ hu.2⟩

theorem laurentGaugeFiltration_le {H₀ Hinf : Matrix ι ι K⸨X⸩} {a b a' b' : ℤ}
    (ha : a' ≤ a) (hb : b' ≤ b) :
    laurentGaugeFiltration H₀ Hinf a b ≤ laurentGaugeFiltration H₀ Hinf a' b' := by
  intro v hv
  exact ⟨fun i => (hv.1 i).mono ha, fun i => (hv.2 i).mono hb⟩

/-- Domain truncation with the same bound at both ends. -/
abbrev laurentGaugeDomain (H₀ Hinf : Matrix ι ι K⸨X⸩) (n : ℕ) :=
  laurentGaugeFiltration H₀ Hinf (-(n : ℤ)) (-(n : ℤ))

/-- Codomain truncation allowing one extra negative degree at the origin. -/
abbrev laurentGaugeCodomain (H₀ Hinf : Matrix ι ι K⸨X⸩) (n : ℕ) :=
  laurentGaugeFiltration H₀ Hinf (-(n : ℤ) - 1) (-(n : ℤ))

theorem laurentGaugeDomain_le_codomain (H₀ Hinf : Matrix ι ι K⸨X⸩) (n : ℕ) :
    laurentGaugeDomain H₀ Hinf n ≤ laurentGaugeCodomain H₀ Hinf n :=
  laurentGaugeFiltration_le (by omega) le_rfl

theorem monotone_laurentGaugeCodomain (H₀ Hinf : Matrix ι ι K⸨X⸩) :
    Monotone (laurentGaugeCodomain H₀ Hinf) := fun _ _ h =>
  laurentGaugeFiltration_le (by omega) (by omega)

theorem monotone_laurentGaugeDomain (H₀ Hinf : Matrix ι ι K⸨X⸩) :
    Monotone (laurentGaugeDomain H₀ Hinf) := fun _ _ h =>
  laurentGaugeFiltration_le (by omega) (by omega)

theorem iSup_laurentGaugeCodomain (H₀ Hinf : Matrix ι ι K⸨X⸩) :
    (⨆ n, laurentGaugeCodomain H₀ Hinf n) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨a, ha⟩ := exists_uniform_laurentCoeffVanishBelow
    (laurentGaugeAction H₀ laurentPolynomialToSeries v)
  obtain ⟨b, hb⟩ := exists_uniform_laurentCoeffVanishBelow
    (laurentGaugeAction Hinf laurentPolynomialToSeriesAtInfinity v)
  let n := (-a).toNat + (-b).toNat
  apply (le_iSup (laurentGaugeCodomain H₀ Hinf) n)
  exact ⟨fun i => (ha i).mono (by dsimp only [n]; omega),
    fun i => (hb i).mono (by dsimp only [n]; omega)⟩

theorem iSup_laurentGaugeDomain (H₀ Hinf : Matrix ι ι K⸨X⸩) :
    (⨆ n, laurentGaugeDomain H₀ Hinf n) = ⊤ := by
  rw [← iSup_laurentGaugeCodomain H₀ Hinf]
  apply le_antisymm
  · exact iSup_mono (laurentGaugeDomain_le_codomain H₀ Hinf)
  · apply iSup_le
    intro n
    exact (laurentGaugeFiltration_le (H₀ := H₀) (Hinf := Hinf)
      (a := -(n : ℤ) - 1) (b := -(n : ℤ))
      (a' := -((n + 1 : ℕ) : ℤ)) (b' := -((n + 1 : ℕ) : ℤ))
      (by omega) (by omega)).trans (le_iSup (laurentGaugeDomain H₀ Hinf) (n + 1))

variable [DecidableEq ι]

theorem finiteDimensional_laurentGaugeFiltration
    (H₀ Hinf : (Matrix ι ι K⸨X⸩)ˣ) (a b : ℤ) :
    FiniteDimensional K (laurentGaugeFiltration (H₀ : Matrix ι ι K⸨X⸩)
      (Hinf : Matrix ι ι K⸨X⸩) a b) := by
  let C := laurentGaugeFiltration (H₀ : Matrix ι ι K⸨X⸩) (Hinf : Matrix ι ι K⸨X⸩) a b
  obtain ⟨a₀, ha₀⟩ := exists_uniform_laurentCoeffVanishBelow
    (fun ij : ι × ι => (↑H₀⁻¹ : Matrix ι ι K⸨X⸩) ij.1 ij.2)
  obtain ⟨b₀, hb₀⟩ := exists_uniform_laurentCoeffVanishBelow
    (fun ij : ι × ι => (↑Hinf⁻¹ : Matrix ι ι K⸨X⸩) ij.1 ij.2)
  have hZero (v : C) (i : ι) (k : ℤ) (hk : k ∉ Icc (a₀ + a) (-(b₀ + b))) : v.1 i k = 0 := by
    have hApply (H : (Matrix ι ι K⸨X⸩)ˣ) (f : LaurentPolynomial K →ₐ[K] K⸨X⸩) :
        (↑H⁻¹ : Matrix ι ι K⸨X⸩) *ᵥ laurentGaugeAction (H : Matrix ι ι K⸨X⸩) f v.1 =
          fun j => f (v.1 j) := by
      change (↑H⁻¹ : Matrix ι ι K⸨X⸩) *ᵥ ((H : Matrix ι ι K⸨X⸩) *ᵥ fun j => f (v.1 j)) = _
      rw [Matrix.mulVec_mulVec, H.inv_mul, Matrix.one_mulVec]
    rw [mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · have hL := laurentCoeffVanishBelow_mulVec (↑H₀⁻¹)
        (fun i j => ha₀ (i, j)) v.property.1 i
      rw [hApply H₀ laurentPolynomialToSeries] at hL
      simpa only [laurentPolynomialToSeries_coeff] using hL k hk
    · have hL := laurentCoeffVanishBelow_mulVec (↑Hinf⁻¹)
        (fun i j => hb₀ (i, j)) v.property.2 i
      rw [hApply Hinf laurentPolynomialToSeriesAtInfinity] at hL
      simpa only [laurentPolynomialToSeriesAtInfinity_coeff, neg_neg] using
        hL (-k) (by omega)
  let S := Icc (a₀ + a) (-(b₀ + b))
  let e : C →ₗ[K] (ι → S → K) :=
    { toFun := fun v i k => v.1 i k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective e
  intro u v huv
  apply Subtype.ext
  funext i
  apply Finsupp.ext
  intro k
  by_cases hk : k ∈ S
  · exact congrFun (congrFun huv i) ⟨k, hk⟩
  · rw [hZero u i k hk, hZero v i k hk]

end EValuesFactorization
