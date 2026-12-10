import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.RingTheory.Localization.Away.Basic

/-! Cofinal finite denominator sets for localizations of countable stage unions. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped BigOperators

/-- Every localization of a countable union of subrings admits compatible finite
denominator lists. Each fraction is represented at a stage containing its numerator
and all the denominators appearing before that stage. -/
theorem exists_localizationStageDenominators {R S : Type*} [CommRing R] [Countable R]
    [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (V : ℕ → Subring R) (hV : Monotone V) (hcover : ∀ a : R, ∃ n, a ∈ V n) :
    ∃ (d : ℕ → M) (stage : ℕ → ℕ),
      Surjective d ∧ Monotone stage ∧ stage 0 = 0 ∧ (∀ n, n ≤ stage n) ∧
      (∀ n i, i < n → (d i : R) ∈ V (stage n)) ∧
      ∀ x : S, ∃ (n i : ℕ) (a : V (stage n)), i < n ∧ IsLocalization.mk' S (a : R) (d i) = x := by
  obtain ⟨d, hd⟩ := exists_surjective_nat M
  choose level hlevel using fun i => hcover (d i : R)
  let stage (n : ℕ) := max n ((Finset.range n).sup level)
  have hstage : ∀ n, n ≤ stage n := fun n => le_max_left _ _
  refine ⟨d, stage, hd, fun _ _ h => max_le_max h (Finset.sup_mono (Finset.range_mono h)),
    by simp [stage], hstage, ?_, ?_⟩
  · intro n i hi
    exact hV ((Finset.le_sup (f := level) (Finset.mem_range.mpr hi)).trans (le_max_right _ _)) (hlevel i)
  · intro x
    obtain ⟨a, m, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨i, rfl⟩ := hd m
    obtain ⟨j, hj⟩ := hcover a
    let n := max (i + 1) j
    exact ⟨n, i, ⟨a, hV ((le_max_right (i + 1) j).trans (hstage n)) hj⟩,
      (Nat.lt_succ_self i).trans_le (le_max_left _ _), rfl⟩

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M : Submonoid R} [IsLocalization M S]

/-- The subring generated in the localization by the chosen stage and the
inverses of the first `n` denominators. -/
def embeddedLocalizationStage (V : ℕ → Subring R) (d : ℕ → M) (stage : ℕ → ℕ) (n : ℕ) : Subring S :=
  Subring.closure ((algebraMap R S '' (V (stage n) : Set R)) ∪
    {x | ∃ i < n, IsLocalization.mk' S 1 (d i) = x})

theorem embeddedLocalizationStage_mono (V : ℕ → Subring R) (hV : Monotone V)
    (d : ℕ → M) (stage : ℕ → ℕ) (hstage : Monotone stage) :
    Monotone (embeddedLocalizationStage (S := S) V d stage) := by
  intro m n h
  apply Subring.closure_mono
  apply Set.union_subset_union
  · exact Set.image_mono (hV (hstage h))
  · rintro x ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans_le h, rfl⟩

/-- The embedded subrings obtained from finite denominator lists exhaust the
original localization. -/
theorem exists_embeddedLocalizationStages [Countable R]
    (V : ℕ → Subring R) (hV : Monotone V) (hcover : ∀ a : R, ∃ n, a ∈ V n) :
    ∃ (d : ℕ → M) (stage : ℕ → ℕ),
      Surjective d ∧ Monotone stage ∧ stage 0 = 0 ∧ (∀ n, n ≤ stage n) ∧
      (∀ n i, i < n → (d i : R) ∈ V (stage n)) ∧
      Monotone (embeddedLocalizationStage (S := S) V d stage) ∧
      (∀ x : S, ∃ n, x ∈ embeddedLocalizationStage V d stage n) := by
  obtain ⟨d, stage, hd, hstage, hz, hle, hmem, hfrac⟩ :=
    exists_localizationStageDenominators (S := S) M V hV hcover
  refine ⟨d, stage, hd, hstage, hz, hle, hmem, embeddedLocalizationStage_mono V hV d stage hstage, ?_⟩
  intro x
  obtain ⟨n, i, a, hi, rfl⟩ := hfrac x
  refine ⟨n, ?_⟩
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact (embeddedLocalizationStage V d stage n).mul_mem
    (Subring.subset_closure (Or.inl ⟨a, a.property, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨i, hi, rfl⟩))

private theorem localizationAway_product_equiv {A P ι : Type*} [CommRing A] [CommRing P] [Fintype ι]
    (g : A →+* P) (hg : Injective g) (u : ι → A) (v : ι → P) (hv : ∀ i, g (u i) * v i = 1) :
    ∃ e : Localization.Away (∏ i, u i) ≃+* Subring.closure (Set.range g ∪ Set.range v),
      ∀ a : A, (e (algebraMap A _ a) : P) = g a := by
  let T := Subring.closure (Set.range g ∪ Set.range v)
  let d := ∏ i, u i
  let L := Localization.Away d
  let g' : A →+* T := g.codRestrict T (fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩))
  have hg' : Injective g' := fun _ _ he => hg (congrArg Subtype.val he)
  have hunit (i : ι) : IsUnit (g' (u i)) :=
    isUnit_iff_exists_inv.mpr
      ⟨⟨v i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩, Subtype.ext (hv i)⟩
  have hd : IsUnit (g' d) := by
    rw [show d = ∏ i, u i from rfl, map_prod]
    exact IsUnit.prod_univ_iff.mpr hunit
  let f : L →+* T := IsLocalization.Away.lift d hd
  have hfA (x : A) : f (algebraMap A L x) = g' x := IsLocalization.Away.lift_eq d hd x
  have hf : Injective f :=
    (IsLocalization.injective_iff_map_algebraMap_eq (M := Submonoid.powers d) f).mpr fun a b => by
      rw [hfA, hfA]
      exact ⟨fun h => (hfA a).symm.trans ((congrArg f h).trans (hfA b)),
        fun h => congrArg (algebraMap A L) (hg' h)⟩
  let w : L →+* P := T.subtype.comp f
  have hwA (x : A) : w (algebraMap A L x) = g x := congrArg Subtype.val (hfA x)
  have hRange : T ≤ w.range := by
    apply Subring.closure_le.mpr
    rintro x (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨algebraMap A L a, hwA a⟩
    · classical
      let a : Lˣ := (IsLocalization.Away.isUnit_of_dvd (S := L) d
        (Finset.dvd_prod_of_mem u (Finset.mem_univ i))).unit
      have ha : w (a : L) = g (u i) :=
        (congrArg w (IsUnit.unit_spec _)).trans (hwA (u i))
      have hInv : (↑(a⁻¹) : L) * (a : L) = 1 := a.inv_val
      refine ⟨(↑(a⁻¹) : L), ?_⟩
      calc
        w (↑(a⁻¹) : L) = w (↑(a⁻¹) : L) * (g (u i) * v i) := by rw [hv, mul_one]
        _ = (w (↑(a⁻¹) : L) * w ↑a) * v i := by rw [ha, mul_assoc]
        _ = v i := by rw [← map_mul, hInv, map_one, one_mul]
  have hs : Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := hRange x.property
    exact ⟨a, Subtype.ext ha⟩
  exact ⟨RingEquiv.ofBijective f ⟨hf, hs⟩, hwA⟩

/-- Inverting the finite list of denominators at a stage is the same as
localizing its original ring away from their product. -/
theorem embeddedLocalizationStage_productModel
    (V : ℕ → Subring R) (d : ℕ → M) (stage : ℕ → ℕ) (n : ℕ)
    (hmem : ∀ i < n, (d i : R) ∈ V (stage n)) (hinj : Injective (algebraMap R S)) :
    let u (i : Fin n) : V (stage n) := ⟨d i, hmem i i.isLt⟩
    ∃ e : Localization.Away (∏ i, u i) ≃+* embeddedLocalizationStage (S := S) V d stage n,
      ∀ a : V (stage n), (e (algebraMap (V (stage n)) _ a) : S) = algebraMap R S a := by
  intro u
  let g := (algebraMap R S).comp (V (stage n)).subtype
  let v (i : Fin n) := IsLocalization.mk' S 1 (d i)
  have hv (i : Fin n) : g (u i) * v i = 1 :=
    (IsLocalization.mk'_spec' S 1 (d i)).trans (map_one _)
  have hg : Set.range g = algebraMap R S '' (V (stage n) : Set R) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hv' : Set.range v = {x | ∃ i < n, IsLocalization.mk' S 1 (d i) = x} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  unfold embeddedLocalizationStage
  rw [← hg, ← hv']
  exact localizationAway_product_equiv g (hinj.comp Subtype.val_injective) u v hv

/-- An embedded exhaustion of a localization by localizations of the original
stages at finite products of denominators. -/
structure LocalizedStageExhaustion (V : ℕ → Subring R) (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] where
  denominator : ℕ → M
  index : ℕ → ℕ
  denominator_surjective : Surjective denominator
  index_mono : Monotone index
  index_zero : index 0 = 0
  index_cofinal : ∀ n, n ≤ index n
  denominator_mem : ∀ n i, i < n → (denominator i : R) ∈ V (index n)
  stage_mono : Monotone (embeddedLocalizationStage (S := S) V denominator index)
  cover : ∀ x : S, ∃ n, x ∈ embeddedLocalizationStage V denominator index n
  model : ∀ n,
    let u (i : Fin n) : V (index n) := ⟨denominator i, denominator_mem n i i.isLt⟩
    ∃ e : Localization.Away (∏ i, u i) ≃+* embeddedLocalizationStage (S := S) V denominator index n,
      ∀ a : V (index n), (e (algebraMap (V (index n)) _ a) : S) = algebraMap R S a

/-- Every countable cofinal union of subrings gives an embedded exhaustion of
each localization with injective structure map. -/
theorem exists_localizedStageExhaustion [Countable R]
    (V : ℕ → Subring R) (hV : Monotone V) (hcover : ∀ a : R, ∃ n, a ∈ V n)
    (hinj : Injective (algebraMap R S)) : Nonempty (LocalizedStageExhaustion V M S) := by
  obtain ⟨d, index, hd, hindex, hi0, hi, hmem, hmono, hloc⟩ :=
    exists_embeddedLocalizationStages (M := M) (S := S) V hV hcover
  exact ⟨{
    denominator := d
    index := index
    denominator_surjective := hd
    index_mono := hindex
    index_zero := hi0
    index_cofinal := hi
    denominator_mem := hmem
    stage_mono := hmono
    cover := hloc
    model := fun n => embeddedLocalizationStage_productModel V d index n (hmem n) hinj
  }⟩

end

end EValuesFactorization
