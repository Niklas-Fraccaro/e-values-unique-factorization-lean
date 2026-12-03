import EValuesFactorization.DifferentialTorsorPoints
import EValuesFactorization.LaurentRegularSingularRadius
import EValuesFactorization.TateLaurentRadiusExtraction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Radius transfer from a tame analytic lift to the chosen formal branch. -/

noncomputable section

open scoped LaurentSeries TensorProduct NNReal ENNReal Polynomial

namespace EValuesFactorization.TateDisk

open WideE StrictEUnit

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {r : ℝ≥0} [Fact (0 < r)]

local notation "L" => RatFunc K⸨X⸩

local instance (priority := 2500) coverRadiusAmbientScalar : SMul K L :=
  (inferInstanceAs (Algebra K L)).toSMul

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

/-- Bounds from every inner ramified disk give the comparison of the two
possibly infinite convergence radii in the original coordinate. -/
theorem radius_le_of_all_innerPowerDisks {a b : ℝ≥0∞} {m : ℕ} (hm : 0 < m)
    (h : ∀ t : ℝ≥0, 0 < t → ((t ^ m : ℝ≥0) : ℝ≥0∞) < a →
      ((t ^ m : ℝ≥0) : ℝ≥0∞) ≤ b) : a ≤ b := by
  by_contra! hab
  obtain ⟨x, hbx, hxa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hab
  have hx : 0 < x := by exact_mod_cast ((zero_le b).trans_lt hbx)
  let t := x ^ (m : ℝ)⁻¹
  have ht : 0 < t := NNReal.rpow_pos hx
  have htm : t ^ m = x := by
    change (x ^ (m : ℝ)⁻¹) ^ m = x
    rw [← NNReal.rpow_mul_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      NNReal.rpow_one]
  have hl := h t ht (by rw [htm]; exact hxa)
  rw [htm] at hl
  exact (not_lt_of_ge hl) hbx

omit [CharZero K] in
private theorem laurentLogTaylor_ground
    (A : Type*) [CommRing A] [Algebra (TateDisk K r) A] [Algebra K A]
    [IsScalarTower K (TateDisk K r) A] [IsLocalization.Away (coordinate (K := K) r) A] (c : K) :
    laurentLogTaylor (K := K) r A (algebraMap K A[X] c) = algebraMap K L c := by
  change algebraMap (K⸨X⸩)[X] L ((Polynomial.C (algebraMap K A c)).map (laurentTaylor r A)) = _
  rw [Polynomial.map_C, IsScalarTower.algebraMap_apply K (TateDisk K r) A, laurentTaylor_algebraMap]
  change algebraMap (K⸨X⸩)[X] L
    (Polynomial.C (HahnSeries.ofPowerSeries ℤ K (taylor r (algebraMap K (TateDisk K r) c)))) = _
  rw [taylor_algebraMap, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  exact seriesRationalScalar_eq_algebraMap c

omit [CharZero K] in
private theorem pow_le_coverMatrixLaurentRadius
    (A : Type*) [CommRing A] [Algebra (TateDisk K r) A]
    [IsLocalization.Away (coordinate (K := K) r) A]
    {ι : Type*} {m : ℕ} (hm : 0 < m) (P : Matrix ι ι A[X]) (F : Matrix ι ι K⸨X⸩)
    (h : P.map (laurentLogTaylor r A) = F.map ((RatFunc.C : K⸨X⸩ →+* L).comp
      (formalLaurentExpand K m hm))) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ matrixLaurentRadius F := by
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  change ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius (laurentPowerTail (F i j) 0)
  have hTail : laurentPowerTail (F i j) 0 = nonnegativePowerPart (F i j) := by
    ext n
    simp only [laurentPowerTail, nonnegativePowerPart, PowerSeries.coeff_mk, zero_add]
  rw [hTail]
  exact pow_le_powerSeriesRadius_of_normalized_laurentLogTaylor A (P i j) (F i j) hm
    (congrArg (fun M : Matrix ι ι L => M i j) h)

section ExtendedConstants

variable {k R : Type*} [Field k] [CommRing R]
  [groundAlgebra : Algebra k (RatFunc (LaurentSeries K))]
  [baseAlgebra : Algebra R (RatFunc (LaurentSeries K))]

local instance : SMul k L := groundAlgebra.toSMul
local instance : SMul R L := baseAlgebra.toSMul

/-- A tame analytic lift and the chosen formal lift differ by a constant group
point over the disk's coefficient field. Its matrix acts over the analytic disk,
so convergence transfers to the formal Laurent prefactor and its inverse. -/
theorem pow_le_laurentRadii_of_tameCoverLift_of_algebra
    (A : Type*) [CommRing A] [Algebra (TateDisk K r) A] [Algebra K A]
    [IsScalarTower K (TateDisk K r) A] [IsLocalization.Away (coordinate (K := K) r) A]
    {S H ι : Type*} [Algebra k K] [CommRing S] [CommRing H]
    [Fintype ι] [DecidableEq ι] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [HopfAlgebra k H] [IsScalarTower k K L] [IsScalarTower k R L]
    (T : AffineHopfTorsor k R S H) (δ : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (s : S →+* A[X]) (p e : S →ₐ[R] L) {q m : ℕ} (hq : q ≠ 0) (hm : 0 < m)
    (hp : ∀ a, formalAmbientDerivation q hq (p a) = p (D a))
    (he : ∀ a, formalAmbientDerivation q hq (e a) = e (D a))
    (hEval : ∀ a, e a = laurentLogTaylor r A (s a))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι S)ˣ)
    (hY : Y.val.map T.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom)
    (W : (Matrix ι ι A[X])ˣ) (F : (Matrix ι ι K⸨X⸩)ˣ)
    (hNorm : Y.val.map p.toRingHom * W.val.map (laurentLogTaylor r A) =
      F.val.map ((RatFunc.C : K⸨X⸩ →+* L).comp (formalLaurentExpand K m hm))) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ min (matrixLaurentRadius F.val) (matrixLaurentRadius (F⁻¹).val) := by
  obtain ⟨g, hg, _⟩ := existsUnique_constant_translation_in_formalAmbient_of_algebra
    T δ D hD hT q hq e p he hp
  let gL := (IsScalarTower.toAlgHom k K L).comp g
  let gA := (algebraMap K A[X]).comp g.toRingHom
  let t := laurentLogTaylor (K := K) r A
  let f := (RatFunc.C : K⸨X⸩ →+* L).comp (formalLaurentExpand K m hm)
  have hFrame : Y.val.map p.toRingHom = Y.val.map e.toRingHom * U.val.map gL.toRingHom := by
    ext i j
    have hEntry := congrArg (fun M : Matrix ι ι (S ⊗[k] H) => M i j) hY
    change T.coaction (Y.val i j) =
      (Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom) i j at hEntry
    have hPoint := DFunLike.congr_fun hg (Y.val i j)
    change tensorPoint e gL (T.coaction (Y.val i j)) = p (Y.val i j) at hPoint
    rw [Matrix.mul_apply] at hEntry
    rw [hEntry, map_sum] at hPoint
    simpa only [Matrix.map_apply, Matrix.mul_apply, map_mul, tensorPoint_tmul,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_one, mul_one, one_mul] using hPoint.symm
  have hYMap : (Y.val.map s).map t = Y.val.map e.toRingHom :=
    Matrix.ext fun i j => (hEval (Y.val i j)).symm
  have hGMap : (U.val.map gA).map t = U.val.map gL.toRingHom :=
    Matrix.ext fun i j => laurentLogTaylor_ground A (g (U.val i j))
  let M := Units.map s.mapMatrix.toMonoidHom Y * Units.map gA.mapMatrix.toMonoidHom U * W
  have hM : Units.map t.mapMatrix.toMonoidHom M = Units.map f.mapMatrix.toMonoidHom F := by
    apply Units.ext
    change ((Y.val.map s * U.val.map gA) * W.val).map t = F.val.map f
    rw [Matrix.map_mul, Matrix.map_mul, hYMap, hGMap, ← hFrame, hNorm]
  have hInv : Units.map t.mapMatrix.toMonoidHom M⁻¹ = Units.map f.mapMatrix.toMonoidHom F⁻¹ := by
    rw [map_inv, map_inv, hM]
  exact le_min (pow_le_coverMatrixLaurentRadius A hm M.val F.val (congrArg Units.val hM))
    (pow_le_coverMatrixLaurentRadius A hm (M⁻¹).val (F⁻¹).val (congrArg Units.val hInv))

end ExtendedConstants

/-- On a tame power cover, convergence transfers to the chosen formal Laurent
prefactor and its inverse. -/
theorem pow_le_laurentRadii_of_tameCoverLift
    (A : Type*) [CommRing A] [Algebra (TateDisk K r) A] [Algebra K A]
    [IsScalarTower K (TateDisk K r) A] [IsLocalization.Away (coordinate (K := K) r) A]
    {R S H ι : Type*} [CommRing R] [CommRing S] [CommRing H]
    [Fintype ι] [DecidableEq ι] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [HopfAlgebra K H] [Algebra R L] [IsScalarTower K R L]
    (T : AffineHopfTorsor K R S H) (δ : Derivation K R R) (D : Derivation K S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (δ a))
    (hT : ∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a))
    (s : S →+* A[X]) (p e : S →ₐ[R] L) {q m : ℕ} (hq : q ≠ 0) (hm : 0 < m)
    (hp : ∀ a, formalAmbientDerivation q hq (p a) = p (D a))
    (he : ∀ a, formalAmbientDerivation q hq (e a) = e (D a))
    (hEval : ∀ a, e a = laurentLogTaylor r A (s a))
    (U : (Matrix ι ι H)ˣ) (Y : (Matrix ι ι S)ˣ)
    (hY : Y.val.map T.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H).toRingHom *
        U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[K] S ⊗[K] H).toRingHom)
    (W : (Matrix ι ι A[X])ˣ) (F : (Matrix ι ι K⸨X⸩)ˣ)
    (hNorm : Y.val.map p.toRingHom * W.val.map (laurentLogTaylor r A) =
      F.val.map ((RatFunc.C : K⸨X⸩ →+* L).comp (formalLaurentExpand K m hm))) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ min (matrixLaurentRadius F.val) (matrixLaurentRadius (F⁻¹).val) :=
  pow_le_laurentRadii_of_tameCoverLift_of_algebra A T δ D hD hT s p e hq hm hp he hEval U Y hY W F hNorm

end EValuesFactorization.TateDisk
