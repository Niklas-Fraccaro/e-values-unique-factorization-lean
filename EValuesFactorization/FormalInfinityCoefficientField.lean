import EValuesFactorization.FormalPhaseDifferential
import EValuesFactorization.ArithmeticLaurentRecognition
import Mathlib.Algebra.Polynomial.Lifts

/-! Finite Laurent coefficient fields for the formal logarithmic blocks at infinity. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Matrix BigOperators

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι]

local notation "L" => LaurentSeries k
local notation "P" => Polynomial (LaurentSeries k)
local notation "R" => RatFunc k

omit [CharZero k] in
private theorem infinityLogDerivative_coeff_scaled (q : ℕ) (f : P) (n : ℕ) :
    (formalInfinityLaurentLogDerivation (k := k) q f).coeff n =
      (-((RatFunc.X : R) ^ q) * algebraMap k R ((q : k)⁻¹)) •
        (laurentEuler (f.coeff n) + (algebraMap k R (q : k)) •
          ((algebraMap k R (n + 1 : k)) • f.coeff (n + 1))) := by
  change ((-Polynomial.C (single (q : ℤ) (1 : k))) * formalLaurentLogDerivation q f).coeff n = _
  rw [← map_neg Polynomial.C, Polynomial.coeff_C_mul]
  change (-single (q : ℤ) (1 : k)) *
    (algebraMap k P ((q : k)⁻¹) * logPolynomialEuler (q : k) f).coeff n = _
  rw [formalLaurentLog_algebraMap, Polynomial.coeff_C_mul, logPolynomialEuler_coeff]
  have hPow : (((RatFunc.X : R) ^ q : R) : L) = single (q : ℤ) (1 : k) :=
    ordinaryLaurentExpansion_X_pow q
  have hConst (c : k) : ((algebraMap k R c : R) : L) = single (0 : ℤ) c := by
    rw [RatFunc.algebraMap_eq_C, RatFunc.coe_C, C_apply]
  have hNat : ((algebraMap k R (n + 1 : k) : R) : L) = (n + 1 : L) := by
    change (RatFunc.coeAlgHom k) (algebraMap k R (n + 1 : k)) = _
    simp only [map_add, map_natCast, map_one]
  simp only [Algebra.smul_def]
  change (-single (q : ℤ) (1 : k)) * (single (0 : ℤ) ((q : k)⁻¹) *
    (laurentEuler (f.coeff n) + single 0 (q : k) * (f.coeff (n + 1) * (n + 1 : L)))) =
      ((-((RatFunc.X : R) ^ q) * algebraMap k R ((q : k)⁻¹) : R) : L) *
        (laurentEuler (f.coeff n) + ((algebraMap k R (q : k) : R) : L) *
          (((algebraMap k R (n + 1 : k) : R) : L) * f.coeff (n + 1)))
  rw [RatFunc.coe_mul, RatFunc.coe_neg, hPow, hConst, hConst, hNat]
  ring

set_option maxHeartbeats 1500000 in
/-- The logarithmic coefficients of one phase block generate a finite rational
differential span in the reciprocal variable, with the original poles allowed. -/
theorem exists_infinityLogLaurentDifferentialSpan
    (q : ℕ) (hq : 0 < q) (Y : Matrix ι ι P) (A : Matrix ι ι R) (phase : k)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation (k := k) q) Y + phase • Y =
      (A.map (fun x => Polynomial.C (x : L))) * Y) :
    ∃ W : Submodule R L, FiniteDimensional R W ∧
      (∀ f ∈ W, laurentOrdinaryDerivation f ∈ W) ∧ ∀ i j n, (Y i j).coeff n ∈ W := by
  classical
  let d := Finset.univ.sup (fun ij : ι × ι => (Y ij.1 ij.2).natDegree) + 1
  let v (i : ι × ι × Fin d) : L := (Y i.1 i.2.1).coeff i.2.2.val
  let W := Submodule.span R (Set.range v)
  have hMem (i j : ι) (n : ℕ) : (Y i j).coeff n ∈ W := by
    by_cases hn : n < d
    · exact Submodule.subset_span ⟨(i, j, ⟨n, hn⟩), rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : ι × ι => (Y ij.1 ij.2).natDegree)
          (Finset.mem_univ (i, j)))).trans_le (Nat.le_of_not_gt hn))]
      exact W.zero_mem
  have hD (i j : ι) (n : ℕ) :
      (formalInfinityLaurentLogDerivation (k := k) q (Y i j)).coeff n ∈ W := by
    have h := congrArg (fun M : Matrix ι ι P => (M i j).coeff n) hY
    change ((matrixDerivative (formalInfinityLaurentLogDerivation q) Y + phase • Y) i j).coeff n =
      (((A.map (fun x => Polynomial.C (x : L))) * Y) i j).coeff n at h
    have hLeft : ((phase • Y) i j).coeff n = (algebraMap k R phase) • (Y i j).coeff n := by
      rw [Matrix.smul_apply, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
      change (algebraMap k L phase) * (Y i j).coeff n = (algebraMap k R phase) • (Y i j).coeff n
      rw [Algebra.smul_def, RatFunc.algebraMap_eq_C]
      exact congrArg (· * (Y i j).coeff n) ((LaurentSeries.algebraMap_apply k phase).trans (RatFunc.coe_C phase).symm)
    have hRight : (((A.map (fun x => Polynomial.C (x : L))) * Y) i j).coeff n =
          ∑ l, A i l • (Y l j).coeff n := by
      rw [Matrix.mul_apply, Polynomial.finset_sum_coeff]
      simp only [Matrix.map_apply, Polynomial.coeff_C_mul]
      rfl
    rw [Matrix.add_apply, Polynomial.coeff_add, hLeft, hRight] at h
    change (formalInfinityLaurentLogDerivation q (Y i j)).coeff n + _ = _ at h
    rw [eq_sub_iff_add_eq.mpr h]
    exact W.sub_mem (W.sum_mem fun l _ => W.smul_mem _ (hMem l j n)) (W.smul_mem _ (hMem i j n))
  refine ⟨W, FiniteDimensional.span_of_finite R (Set.finite_range v), ?_, hMem⟩
  intro f hf
  apply laurentOrdinaryDerivation_mem_span v _ hf
  rintro ⟨i, j, n⟩
  let b : R := (-((RatFunc.X : R) ^ q)) * algebraMap k R ((q : k)⁻¹)
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero))
    ((map_ne_zero (algebraMap k R)).mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')))
  have hScaled := W.smul_mem b⁻¹ (hD i j n.val)
  rw [infinityLogDerivative_coeff_scaled, ← mul_smul, inv_mul_cancel₀ hb, one_smul] at hScaled
  have hTail := W.smul_mem (algebraMap k R (q : k))
    (W.smul_mem (algebraMap k R (n.val + 1 : k)) (hMem i j (n.val + 1)))
  have hE := W.sub_mem hScaled hTail
  rw [add_sub_cancel_right] at hE
  have hX : algebraMap R L ((RatFunc.X : R)⁻¹) = single (-1 : ℤ) (1 : k) := by
    rw [map_inv₀]
    change (((RatFunc.X : R) : L)⁻¹) = _
    rw [RatFunc.coe_X, ← RatFunc.single_inv _ one_ne_zero, inv_one]
  change single (-1 : ℤ) (1 : k) * laurentEuler ((Y i j).coeff n.val) ∈ W
  rw [← hX, ← Algebra.smul_def]
  exact W.smul_mem _ hE

theorem exists_infinityLogCoefficientField [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    (q : ℕ) (hq : 0 < q) (Y : Matrix ι ι P) (A : Matrix ι ι R) (phase : k)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation (k := k) q) Y + phase • Y =
      (A.map (fun x => Polynomial.C (x : L))) * Y) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      ∀ i j n s, ((Y i j).coeff n).coeff s ∈ F := by
  classical
  obtain ⟨W, hWfin, hW, hMem⟩ := exists_infinityLogLaurentDifferentialSpan q hq Y A phase hY
  letI : FiniteDimensional R W := hWfin
  let d := Finset.univ.sup (fun ij : ι × ι => (Y ij.1 ij.2).natDegree) + 1
  obtain ⟨F, hF, ha⟩ := exists_finiteCoefficientField_of_laurentDifferentialSpan W hW
    (fun ij : ι × ι × Fin d => (Y ij.1 ij.2.1).coeff ij.2.2.val)
    (fun ij => hMem ij.1 ij.2.1 ij.2.2.val)
  refine ⟨F, hF, fun i j n s => ?_⟩
  by_cases hn : n < d
  · exact ha (i, j, ⟨n, hn⟩) s
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : ι × ι => (Y ij.1 ij.2).natDegree)
        (Finset.mem_univ (i, j)))).trans_le (Nat.le_of_not_gt hn)), coeff_zero]
    exact F.zero_mem

/-- All logarithmic Laurent coefficients and active phase weights of the
formal infinity frame are defined over one finite extension of the field of
the original Laurent clearing. -/
theorem exists_infinityPhaseCoefficientField [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    {Λ : Type*} (q : ℕ) (hq : 0 < q) (A : Matrix ι ι R)
    (Y : Matrix ι ι (LaurentLattice Λ P)) (w : (Λ →₀ ℤ) →+ k)
    (hY : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation (k := k) q) w) Y =
      (A.map (fun a => AddMonoidAlgebra.singleZeroRingHom (Polynomial.C (a : L)))) * Y)
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧ F₀ ≤ F ∧
      (∀ i j a n s, (((Y i j) a).coeff n).coeff s ∈ F) ∧
      ∀ a, (∃ i j, (Y i j) a ≠ 0) → w a ∈ F := by
  classical
  let s := Finset.univ.biUnion (fun ij : ι × ι => (Y ij.1 ij.2).support)
  have hField (a : ↥s) : ∃ E : IntermediateField ℚ k, FiniteDimensional ℚ E ∧
      ∀ i j n m, (((Y i j) a.val).coeff n).coeff m ∈ E := by
    have h := phaseMatrixCoefficient_equation (formalInfinityLaurentLogDerivation (k := k) q) w
      (A.map (fun z => Polynomial.C (z : L))) Y hY a.val
    exact exists_infinityLogCoefficientField q hq (Y.map (fun p => p a.val)) A (w a.val) h
  choose E hE hCoeffs using hField
  letI (a : ↥s) : FiniteDimensional ℚ (E a) := hE a
  let G : IntermediateField ℚ k := F₀ ⊔ ⨆ a, E a
  letI : FiniteDimensional ℚ G := inferInstance
  obtain ⟨F, hF, hGF, hp⟩ := stage26_finite_coefficient_field_enlarge_polynomials G inferInstance
    (fun a : ↥s => Polynomial.C (w a.val))
  refine ⟨F, hF, le_sup_left.trans hGF, ?_, ?_⟩
  · intro i j a n m
    by_cases ha : a ∈ s
    · have hEG : E ⟨a, ha⟩ ≤ G := (le_iSup E ⟨a, ha⟩).trans le_sup_right
      exact hGF (hEG (hCoeffs ⟨a, ha⟩ i j n m))
    · have hZero : (Y i j) a = 0 := Finsupp.not_mem_support_iff.mp fun h =>
        ha (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, h⟩)
      rw [hZero, Polynomial.coeff_zero, coeff_zero]
      exact F.zero_mem
  · rintro a ⟨i, j, hij⟩
    have ha : a ∈ s := Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hij⟩
    simpa only [Polynomial.coeff_C_zero] using hp ⟨a, ha⟩ 0

/-- Restricting the Laurent coefficients gives an exact model of the formal
phase frame, preserving the logarithmic polynomials and phase support. -/
theorem exists_infinityPhaseFrame_over_coefficientField [Algebra ℚ k]
    {Λ : Type*} (F : IntermediateField ℚ k) (Y : Matrix ι ι (LaurentLattice Λ P))
    (hF : ∀ i j a n s, (((Y i j) a).coeff n).coeff s ∈ F) :
    ∃ Z : Matrix ι ι (LaurentLattice Λ (Polynomial (LaurentSeries F))),
      (∀ i j a, ((Z i j) a).map (laurentSeriesMap F.toSubfield.subtype) = (Y i j) a) ∧
      ∀ i j, (Z i j).support = (Y i j).support := by
  classical
  let e := laurentSeriesMap F.toSubfield.subtype
  have he : Function.Injective e := laurentSeriesMap_injective _
  have hEntry (i j : ι) (a : Λ →₀ ℤ) :
      ∃ p : Polynomial (LaurentSeries F), p.map e = (Y i j) a := by
    apply (Polynomial.mem_lifts _).mp
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    exact fun n => exists_laurentSeries_over_coefficientField F (((Y i j) a).coeff n) (hF i j a n)
  choose p hp using hEntry
  have hpZero (i j : ι) (a : Λ →₀ ℤ) : p i j a ≠ 0 → a ∈ (Y i j).support := by
    intro ha
    apply Finsupp.mem_support_iff.mpr
    intro hy
    exact ha ((Polynomial.map_injective e he) ((hp i j a).trans (hy.trans (Polynomial.map_zero _).symm)))
  let Z : Matrix ι ι (LaurentLattice Λ (Polynomial (LaurentSeries F))) :=
    fun i j => Finsupp.onFinset (Y i j).support (p i j) (hpZero i j)
  have hZ (i j : ι) (a : Λ →₀ ℤ) : ((Z i j) a).map e = (Y i j) a := by
    change (Finsupp.onFinset (Y i j).support (p i j) (hpZero i j) a).map e = _
    rw [Finsupp.onFinset_apply, hp]
  refine ⟨Z, hZ, fun i j => ?_⟩
  ext a
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  exact not_congr ((Polynomial.map_injective e he).eq_iff.symm.trans (by rw [hZ, Polynomial.map_zero]))

end EValuesFactorization
