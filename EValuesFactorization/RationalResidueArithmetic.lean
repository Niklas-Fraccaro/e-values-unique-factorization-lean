import EValuesFactorization.DiagonalNilpotentSpectrum
import EValuesFactorization.AnalyticEulerReductionNormalization
import EValuesFactorization.SplitArithmeticLaurentNormalForms
import Mathlib.LinearAlgebra.JordanChevalley
import WideE.SemisimpleEigenbasis

/-! Arithmetic realization for rational split residues. -/

noncomputable section

open Module Module.End Polynomial

namespace EValuesFactorization

variable {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem restrict_aeval_apply (s : End K V) {W : Submodule K V}
    (hW : W ∈ s.invtSubmodule) (p : K[X]) (v : W) :
    ((aeval (s.restrict hW) p v : W) : V) = aeval s p v := by
  have hpow (n : ℕ) (w : W) : (((s.restrict hW ^ n) w : W) : V) = (s ^ n) w := by
    induction n generalizing w with
    | zero => simp
    | succ n ih => simp only [pow_succ, Module.End.mul_apply, ih, LinearMap.restrict_apply, Subtype.coe_mk]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a => simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Submodule.coe_smul, hpow]

private theorem exists_eigenbasis_of_split_aeval (s : End K V) (hs : s.IsSemisimple)
    (p : K[X]) (hp : p.Splits (RingHom.id K)) (hp₀ : p ≠ 0) (hAnn : aeval s p = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (d : Fin (finrank K V) → K),
      ∀ i, s (b i) = d i • b i := by
  classical
  let U := ⨆ μ : K, s.eigenspace μ
  have hU : U ∈ s.invtSubmodule := by
    change U ≤ U.comap s
    refine iSup_le fun μ v hv => ?_
    change s v ∈ U
    rw [mem_eigenspace_iff.mp hv]
    exact U.smul_mem μ ((le_iSup s.eigenspace μ) hv)
  obtain ⟨W, hW, hCompl⟩ := isSemisimple_iff.mp hs U hU
  have hW₀ : W = ⊥ := by
    by_contra hW₀
    letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW₀
    let t := s.restrict hW
    have ht : aeval t p = 0 := by
      ext v : 1
      apply Subtype.ext
      exact (restrict_aeval_apply s hW p v).trans (DFunLike.congr_fun hAnn (v : V))
    have hSplit : (minpoly K t).Splits (RingHom.id K) :=
      Polynomial.splits_of_splits_of_dvd _ hp₀ hp (minpoly.dvd K t ht)
    have hDegree : (minpoly K t).degree ≠ 0 := fun h =>
      minpoly.not_isUnit K t ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) t)).degree_le_zero_iff_eq_one.mp h.le ▸ isUnit_one)
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_splits _ hSplit hDegree
    obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).1
      (hasEigenvalue_of_isRoot (f := t) (show (minpoly K t).IsRoot r from hr))
    have hvU : (v : V) ∈ U := by
      apply le_iSup s.eigenspace r
      exact mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hv))
    have hmem : (v : V) ∈ U ⊓ W := ⟨hvU, v.property⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hv₀ (Subtype.ext hmem)
  have hSpan : ⨆ μ : K, s.eigenspace μ = ⊤ := by
    have h := hCompl.sup_eq_top
    rwa [hW₀, sup_bot_eq] at h
  let h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top s.eigenspaces_iSupIndep hSpan
  let base := fun a => finBasis K (s.eigenspace a)
  let b := h.collectedBasis base
  let e := b.indexEquiv (finBasis K V)
  refine ⟨b.reindex e, fun i => (e.symm i).1, fun i => ?_⟩
  simp only [Basis.reindex_apply]
  exact mem_eigenspace_iff.mp (h.collectedBasis_mem base _)

private theorem aeval_semisimple_part_of_aeval_eq_zero (f n s : End K V)
    (hs : s.IsSemisimple) (hsA : s ∈ Algebra.adjoin K ({f} : Set (End K V)))
    (hn : IsNilpotent n) (hSum : f = n + s)
    (p : K[X]) (hAnn : aeval f p = 0) : aeval s p = 0 := by
  let D := Algebra.adjoin K ({f} : Set (End K V))
  letI : CommRing D := Algebra.adjoinCommRingOfComm K (by simp)
  let F : D := ⟨f, Algebra.self_mem_adjoin_singleton K f⟩
  let S : D := ⟨s, hsA⟩
  have hnil : IsNilpotent (F - S) := by
    obtain ⟨m, hm⟩ := hn
    refine ⟨m, Subtype.ext ?_⟩
    change (f - s) ^ m = 0
    rw [hSum, add_sub_cancel_right, hm]
  have hF : aeval F p = 0 := by
    apply Subtype.ext
    rw [Polynomial.aeval_subalgebra_coe]
    exact hAnn
  have hDiff := Polynomial.sub_dvd_eval_sub F S (p.map (algebraMap K D))
  rw [Polynomial.eval_map, Polynomial.eval_map] at hDiff
  change F - S ∣ aeval F p - aeval S p at hDiff
  rw [hF, zero_sub] at hDiff
  obtain ⟨g, hg⟩ := hDiff
  have hNeg : IsNilpotent (-aeval S p) := hg.symm ▸ (Commute.all _ _).isNilpotent_mul_left hnil
  have hS := hNeg.neg.map (Algebra.adjoin K ({f} : Set (End K V))).val
  rw [neg_neg, ← Polynomial.aeval_algHom_apply] at hS
  exact eq_zero_of_isNilpotent_isSemisimple hS (hs.aeval p)

variable {I : Type*} [Fintype I] [DecidableEq I] [CharZero K]

/-- Choose a constant basis for a split rational residue with a commuting
nilpotent part. The rational eigenvalues are preserved in that basis. -/
theorem exists_rationalMatrix_diagonal_add_nilpotent
    (M : Matrix I I K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∃ (P : (Matrix I I K)ˣ) (a : I → ℚ) (N : Matrix I I K),
      P.inv * M * P.val = Matrix.diagonal (fun i => (a i : K)) + N ∧
        IsNilpotent N ∧ Commute N (Matrix.diagonal fun i => (a i : K)) := by
  classical
  let E : Matrix I I K ≃ₐ[K] End K (I → K) := Matrix.toLinAlgEquiv'
  let f := E M
  obtain ⟨n, hnA, s, hsA, hn, hs, hSum⟩ := Module.End.exists_isNilpotent_isSemisimple (f := f)
  have hComm : Commute n s := Algebra.commute_of_mem_adjoin_singleton_of_commute hsA
    (Algebra.commute_of_mem_adjoin_self hnA).symm
  have hAnn : aeval f M.charpoly = 0 := by
    change aeval (E.toAlgHom M) M.charpoly = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hAnnS := aeval_semisimple_part_of_aeval_eq_zero f n s hs hsA hn hSum M.charpoly hAnn
  obtain ⟨b₀, d₀, hb₀⟩ := exists_eigenbasis_of_split_aeval s hs M.charpoly hSplit
    (Matrix.charpoly_monic M).ne_zero hAnnS
  let std := Pi.basisFun K I
  let re := b₀.indexEquiv std
  let b := b₀.reindex re
  let d (i : I) := d₀ (re.symm i)
  have hb (i : I) : s (b i) = d i • b i := by
    simpa only [b, d, Basis.reindex_apply] using hb₀ (re.symm i)
  let P : (Matrix I I K)ˣ :=
    ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip std⟩
  let φ := LinearMap.toMatrixAlgEquiv b
  have hP : φ f = P.inv * M * P.val := by
    change LinearMap.toMatrix b b (Matrix.toLin' M) = b.toMatrix std * M * std.toMatrix b
    have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b std b std (Matrix.toLin std std M)
    rw [LinearMap.toMatrix_toLin] at h
    simpa only [std, Matrix.toLin_eq_toLin'] using h.symm
  have hDiag : φ s = Matrix.diagonal d := by
    ext i j : 1
    change LinearMap.toMatrix b b s i j = Matrix.diagonal d i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  let N := φ n
  have hN : IsNilpotent N := hn.map φ.toAlgHom
  have hCommN : Commute N (Matrix.diagonal d) := hDiag ▸ hComm.map φ.toAlgHom
  have hD : P.inv * M * P.val = Matrix.diagonal d + N := by
    rw [← hP, hSum, map_add, hDiag, add_comm]
  have hRoot (i : I) : d i ∈ M.charpoly.roots := by
    have h := aeval_apply_of_hasEigenvector (p := M.charpoly)
      ⟨mem_eigenspace_iff.mpr (hb i), b.ne_zero i⟩
    rw [hAnnS, LinearMap.zero_apply] at h
    exact (mem_roots (Matrix.charpoly_monic M).ne_zero).mpr
      ((smul_eq_zero.mp h.symm).resolve_right (b.ne_zero i))
  choose a ha using fun i => hRat (d i) (hRoot i)
  refine ⟨P, a, N, ?_, hN, ?_⟩
  · rw [show (fun i => (a i : K)) = d from funext ha]
    exact hD
  · rw [show (fun i => (a i : K)) = d from funext ha]
    exact hCommN

section ConstantFrame

open Filter HahnSeries NumberField StrictEUnit WideE
open scoped LaurentSeries Matrix ENNReal Asymptotics Classical

local notation "C₀" => (HahnSeries.C : K →+* LaurentSeries K)
local notation "κ" => WideE.AlgebraicComplex

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 85000 in
omit [CharZero K] in
private theorem realizes_const_matrix_mul (e : K →+* κ)
    (V : Subalgebra (LaurentPolynomial κ) WidePunctured)
    (L R : Matrix I I K) (Y : Matrix I I K⸨X⸩)
    (hY : ∀ i j, ∃ u : V, wideLaurentTaylor u.val = laurentSeriesMap e (Y i j)) :
    ∀ i j, ∃ u : V, wideLaurentTaylor u.val =
      laurentSeriesMap e (((C₀).mapMatrix L * Y * (C₀).mapMatrix R) i j) := by
  let Z : Matrix I I V := fun i j => Classical.choose (hY i j)
  let t := wideLaurentTaylor.toRingHom.comp V.val.toRingHom
  let c (a : K) := algebraMap (LaurentPolynomial κ) V (LaurentPolynomial.C (e a))
  have hC (a : K) : t (c a) = laurentSeriesMap e (C₀ a) := by
    change wideLaurentTaylor (V.val (algebraMap (LaurentPolynomial κ) V (LaurentPolynomial.C (e a)))) = _
    rw [AlgHom.commutes, laurentSeriesMap_C]
    exact wideLaurentTaylor_C (e a)
  have hM (M : Matrix I I K) : (t.mapMatrix (M.map c)) =
      (laurentSeriesMap e).mapMatrix ((C₀).mapMatrix M) := Matrix.ext fun i j => hC (M i j)
  have hZ : t.mapMatrix Z = (laurentSeriesMap e).mapMatrix Y :=
    Matrix.ext fun i j => Classical.choose_spec (hY i j)
  let W : Matrix I I V := (L.map c) * Z * (R.map c)
  have hW : t.mapMatrix W = (laurentSeriesMap e).mapMatrix ((C₀).mapMatrix L * Y * (C₀).mapMatrix R) := by
    dsimp only [W]
    simp only [map_mul, hM, hZ]
  intro i j
  exact ⟨W i j, congrArg (fun A : Matrix I I κ⸨X⸩ => A i j) hW⟩

omit [CharZero K] in
private theorem euler_mul_const_matrix (A Y : Matrix I I K⸨X⸩)
    (M B P : Matrix I I K)
    (hY : Y.map laurentEuler + Y * (C₀).mapMatrix M = A * Y)
    (hP : M * P = P * B) :
    (Y * (C₀).mapMatrix P).map laurentEuler + (Y * (C₀).mapMatrix P) * (C₀).mapMatrix B =
      A * (Y * (C₀).mapMatrix P) := by
  let W := (C₀).mapMatrix P
  have hConst (c : K) : laurentEuler (C₀ c) = 0 := by
    ext n
    rw [laurentEuler_coeff, HahnSeries.C_apply]
    by_cases h : n = 0
    · simp [h]
    · simp [coeff_single_of_ne h]
  have hW : (Y * W).map laurentEuler = Y.map laurentEuler * W := by
    ext i j : 1
    change laurentEulerLinear (k := K) (∑ l, Y i l * C₀ (P l j)) =
      ∑ l, laurentEuler (Y i l) * C₀ (P l j)
    simp only [map_sum, laurentEulerLinear_apply, laurentEuler_mul, hConst, mul_zero, add_zero]
  have hMP : (C₀).mapMatrix M * W = W * (C₀).mapMatrix B := by
    rw [show W = (C₀).mapMatrix P from rfl, ← map_mul, ← map_mul, hP]
  change (Y * W).map laurentEuler + (Y * W) * (C₀).mapMatrix B = A * (Y * W)
  rw [hW, mul_assoc Y W, ← hMP, ← mul_assoc Y, ← add_mul, hY, mul_assoc]

private theorem const_matrix_radius_left {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (P : (Matrix I I L)ˣ) (Y : Matrix I I L⸨X⸩) :
    matrixLaurentRadius ((HahnSeries.C : L →+* L⸨X⸩).mapMatrix P.val * Y) = matrixLaurentRadius Y := by
  let c : L →+* LaurentPolynomial L := LaurentPolynomial.C
  let W := Units.map c.mapMatrix.toMonoidHom P
  have hW : laurentPolynomialToSeries.toRingHom.mapMatrix W.val =
      (HahnSeries.C : L →+* L⸨X⸩).mapMatrix P.val := by
    ext i j : 1
    exact laurentPolynomialToSeries_single (k := L) 0 (P.val i j)
  rw [← hW]
  exact matrixLaurentRadius_eq_of_finiteLaurentUnit_mul W Y

private theorem const_matrix_radius_right {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (P : (Matrix I I L)ˣ) (Y : Matrix I I L⸨X⸩) :
    matrixLaurentRadius (Y * (HahnSeries.C : L →+* L⸨X⸩).mapMatrix P.val) = matrixLaurentRadius Y := by
  have hT (X : Matrix I I L⸨X⸩) : matrixLaurentRadius Xᵀ = matrixLaurentRadius X := by
    simp only [matrixLaurentRadius, Matrix.transpose_apply]
    exact iInf_comm
  let W : (Matrix I I L)ˣ :=
    ⟨P.valᵀ, P.invᵀ,
      by rw [← Matrix.transpose_mul, show P.inv * P.val = 1 from P.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, show P.val * P.inv = 1 from P.mul_inv, Matrix.transpose_one]⟩
  rw [← hT (Y * _), Matrix.transpose_mul]
  exact (const_matrix_radius_left W Yᵀ).trans (hT Y)

set_option maxHeartbeats 3900000 in
/-- The strict and broad radius bounds realize the original prefactor and
inverse for a split rational residue in any constant basis. -/
theorem laurentPrefactor_and_inverse_realization_of_rational_formalGauges
    [NumberField K] {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (LaurentPolynomial K))
    (Y Hinf : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M Minf : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (Rinf : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (hY : Y.val.map laurentEuler + Y.val * (C₀).mapMatrix M =
      laurentPolynomialToSeries.toRingHom.mapMatrix ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ) * Y.val)
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val)
    (e : K →ₐ[ℚ] κ) (bad : Finset (FinitePlace K)) (R : FinitePlace K → ℝ≥0∞)
    (hPos : ∀ v ∉ bad, 0 < R v)
    (hRadius : ∀ v ∉ bad, R v ≤ min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) :
    let budget (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
    ((∃ Z, ∀ q, budget q ≤ Z) →
      ∀ i j, ∃ u v : strictInWideLaurent,
        wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) ∧
    ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
      ∀ i j, ∃ u v : WidePunctured,
        wideLaurentTaylor u = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j)) := by
  obtain ⟨P, a, N, hP, hN, hComm⟩ := exists_rationalMatrix_diagonal_add_nilpotent M hSplit hRat
  let D := Units.map (C₀).mapMatrix.toMonoidHom P
  let Z := Y * D
  let B := Matrix.diagonal (fun i => (a i : K)) + N
  have hMP : M * P.val = P.val * B := by
    change M * P.val = P.val * (Matrix.diagonal (fun i => (a i : K)) + N)
    rw [← hP, ← mul_assoc P.val, ← mul_assoc P.val, show P.val * P.inv = 1 from P.mul_inv, one_mul]
  have hRadius' (v : FinitePlace K) (hv : v ∉ bad) : R v ≤
      min (matrixLaurentRadius (finitePlaceLaurentUnit v Z).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Z)⁻¹).val) := by
    let f := finitePlacePadicEmbedding v
    let φ := laurentSeriesMap f
    let Pᵥ := Units.map f.mapMatrix.toMonoidHom P
    let Cᵥ : FinitePlacePadicCompletion v →+* LaurentSeries (FinitePlacePadicCompletion v) := HahnSeries.C
    have hC (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
        φ.mapMatrix ((C₀).mapMatrix Q) = Cᵥ.mapMatrix (f.mapMatrix Q) :=
      Matrix.ext fun i j => laurentSeriesMap_C f (Q i j)
    have hZ : (finitePlaceLaurentUnit v Z).val = (finitePlaceLaurentUnit v Y).val * Cᵥ.mapMatrix Pᵥ.val := by
      change φ.mapMatrix (Y.val * (C₀).mapMatrix P.val) = _
      rw [map_mul, hC]
      rfl
    have hZ' : ((finitePlaceLaurentUnit v Z)⁻¹).val =
        Cᵥ.mapMatrix (Pᵥ⁻¹).val * ((finitePlaceLaurentUnit v Y)⁻¹).val := by
      change φ.mapMatrix ((C₀).mapMatrix (P⁻¹).val * (Y⁻¹).val) = _
      rw [map_mul, hC]
      rfl
    rw [hZ, hZ', const_matrix_radius_right Pᵥ, const_matrix_radius_left Pᵥ⁻¹]
    exact hRadius v hv
  have hRecover (C : Subalgebra (LaurentPolynomial κ) WidePunctured)
      (hZ : ∀ i j, ∃ u v : C, wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Z.val i j) ∧
        wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Z⁻¹).val i j)) :
      ∀ i j, ∃ u v : C, wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Y.val i j) ∧
        wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Y⁻¹).val i j) := by
    have hu i j := (hZ i j).imp fun _ h => h.choose_spec.1
    have hv i j : ∃ v : C, wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Z⁻¹).val i j) := by
      obtain ⟨_, v, _, hv⟩ := hZ i j
      exact ⟨v, hv⟩
    have hu' := realizes_const_matrix_mul e.toRingHom C 1 (P⁻¹).val Z.val hu
    have hv' := realizes_const_matrix_mul e.toRingHom C P.val 1 (Z⁻¹).val hv
    have hBack : (C₀).mapMatrix 1 * Z.val * (C₀).mapMatrix (P⁻¹).val = Y.val := by
      rw [map_one, one_mul]
      exact D.mul_inv_cancel_right Y.val
    have hBack' : (C₀).mapMatrix P.val * (Z⁻¹).val * (C₀).mapMatrix 1 = (Y⁻¹).val := by
      rw [map_one, mul_one]
      exact D.mul_inv_cancel_left (Y⁻¹).val
    rw [hBack] at hu'
    rw [hBack'] at hv'
    intro i j
    obtain ⟨u, hu⟩ := hu' i j
    obtain ⟨v, hv⟩ := hv' i j
    exact ⟨u, v, hu, hv⟩
  have hZ : Z.val.map laurentEuler + Z.val * (C₀).mapMatrix B =
      laurentPolynomialToSeries.toRingHom.mapMatrix ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ) * Z.val :=
    euler_mul_const_matrix _ Y.val M B P.val hY hMP
  obtain ⟨hStrict, hWide⟩ := laurentPrefactor_and_inverse_realization_of_split_formalGauges (K := K) (d := d)
    A a Z Hinf N Minf Rinf hN hComm hZ hRinf hGinf e bad R hPos hRadius'
  refine ⟨fun h => hRecover _ (hStrict h), fun h i j => ?_⟩
  have hW (i j) : ∃ u v : (⊤ : Subalgebra (LaurentPolynomial κ) WidePunctured),
      wideLaurentTaylor u.val = laurentSeriesMap e.toRingHom (Z.val i j) ∧
        wideLaurentTaylor v.val = laurentSeriesMap e.toRingHom ((Z⁻¹).val i j) := by
    obtain ⟨u, v, hu, hv⟩ := hWide h i j
    exact ⟨⟨u, trivial⟩, ⟨v, trivial⟩, hu, hv⟩
  obtain ⟨u, v, hu, hv⟩ := hRecover ⊤ hW i j
  exact ⟨u.val, v.val, hu, hv⟩

end ConstantFrame

end EValuesFactorization
