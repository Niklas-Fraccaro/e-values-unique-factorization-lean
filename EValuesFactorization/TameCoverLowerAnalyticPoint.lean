import EValuesFactorization.TameCoverLaurentCoordinates
import EValuesFactorization.CoverRealization

/-! The lower formal point is analytic on every inner ramified disk. -/

noncomputable section

open scoped LaurentSeries Matrix NNReal ENNReal Polynomial TensorProduct

namespace EValuesFactorization.TateDisk

open WideE StrictEUnit

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)] (A : Type*) [CommRing A] [Algebra (TateDisk K r) A]
  [IsLocalization.Away (coordinate (K := K) r) A]

local instance (priority := 2500) laurentDiskAmbientScalar : SMul K (RatFunc K⸨X⸩) :=
  (inferInstanceAs (Algebra K (RatFunc K⸨X⸩))).toSMul

/-- A Laurent frame and its inverse both have analytic realizations inside
their common convergence radius. -/
theorem exists_laurentTaylor_matrixUnit_of_lt_radius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (Matrix ι ι K⸨X⸩)ˣ)
    (h : (r : ℝ≥0∞) < min (matrixLaurentRadius F.val) (matrixLaurentRadius F⁻¹.val)) :
    ∃ B : (Matrix ι ι A)ˣ, B.val.map (laurentTaylor (K := K) r A) = F.val := by
  have hVal (i j : ι) : (r : ℝ≥0∞) < powerSeriesRadius (laurentPowerTail (F.val i j) 0) :=
    ((lt_min_iff.mp h).1).trans_le ((iInf_le _ i).trans (iInf_le _ j))
  have hInv (i j : ι) : (r : ℝ≥0∞) < powerSeriesRadius (laurentPowerTail (F⁻¹.val i j) 0) :=
    ((lt_min_iff.mp h).2).trans_le ((iInf_le _ i).trans (iInf_le _ j))
  choose P hP using fun i j => exists_laurentTaylor_eq_of_lt_radius A (F.val i j) (hVal i j)
  choose Q hQ using fun i j => exists_laurentTaylor_eq_of_lt_radius A (F⁻¹.val i j) (hInv i j)
  let P₀ : Matrix ι ι A := P
  let Q₀ : Matrix ι ι A := Q
  let t := laurentTaylor (K := K) r A
  let tM : Matrix ι ι A →+* Matrix ι ι K⸨X⸩ := t.mapMatrix
  have hP' : tM P₀ = F.val := Matrix.ext hP
  have hQ' : tM Q₀ = F⁻¹.val := Matrix.ext hQ
  have htM : Function.Injective tM := fun _ _ he =>
    Matrix.ext fun i j => laurentTaylor_injective r A (congrArg (fun M => M i j) he)
  have hPQ : P₀ * Q₀ = 1 := by
    apply htM
    rw [map_mul, hP', hQ', map_one, Units.mul_inv]
  have hQP : Q₀ * P₀ = 1 := by
    apply htM
    rw [map_mul, hP', hQ', map_one, Units.inv_mul]
  exact ⟨⟨P₀, Q₀, hPQ, hQP⟩, hP'⟩

set_option maxHeartbeats 850000 in
/-- On an inner disk for the ramified coordinate, the formal pullback of a
Laurent frame is analytic and its inverse is analytic as well. -/
theorem exists_laurentLogTaylor_matrixUnit_of_lt_powerRadius
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 0 < q)
    (F : (Matrix ι ι K⸨X⸩)ˣ)
    (h : ((r ^ q : ℝ≥0) : ℝ≥0∞) < min (matrixLaurentRadius F.val) (matrixLaurentRadius F⁻¹.val)) :
    ∃ B : (Matrix ι ι A[X])ˣ,
      B.val.map (laurentLogTaylor (K := K) r A) =
        F.val.map ((RatFunc.C : K⸨X⸩ →+* RatFunc K⸨X⸩).comp (formalLaurentExpand K q hq)) := by
  letI : Fact (0 < r ^ q) := ⟨pow_pos (Fact.out : 0 < r) _⟩
  let A₀ := Localization.Away (coordinate (K := K) (r ^ q))
  obtain ⟨B, hB⟩ := exists_laurentTaylor_matrixUnit_of_lt_radius A₀ F h
  let f := laurentExpand (K := K) r q A₀ A hq
  let g : A₀ →+* A[X] := Polynomial.C.comp f
  refine ⟨Units.map g.mapMatrix.toMonoidHom B, ?_⟩
  ext i j
  change laurentLogTaylor (K := K) r A (Polynomial.C (f (B.val i j))) =
    RatFunc.C (formalLaurentExpand K q hq (F.val i j))
  have hTaylor : laurentTaylor (K := K) r A (f (B.val i j)) =
      formalLaurentExpand K q hq (F.val i j) := by
    rw [show laurentTaylor (K := K) r A (f (B.val i j)) =
        ((laurentTaylor (K := K) r A).comp f) (B.val i j) from rfl,
      laurentTaylor_comp_expand r q A₀ A hq]
    exact congrArg (formalLaurentExpand K q hq) (congrArg (fun M => M i j) hB)
  change algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩)
    (Polynomial.map (laurentTaylor (K := K) r A) (Polynomial.C (f (B.val i j)))) = _
  rw [Polynomial.map_C, RatFunc.algebraMap_C, hTaylor]

variable [Algebra K A] [IsScalarTower K (TateDisk K r) A]

private def laurentLogTaylorAlgHom : A[X] →ₐ[K] RatFunc K⸨X⸩ where
  toRingHom := laurentLogTaylor r A
  commutes' c := by
    change algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩)
      ((Polynomial.C (algebraMap K A c)).map (laurentTaylor r A)) = algebraMap K _ c
    rw [Polynomial.map_C, IsScalarTower.algebraMap_apply K (TateDisk K r) A, laurentTaylor_algebraMap]
    change algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩)
      (Polynomial.C (HahnSeries.ofPowerSeries ℤ K (taylor r (algebraMap K (TateDisk K r) c)))) = _
    rw [taylor_algebraMap, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    exact seriesRationalScalar_eq_algebraMap c

section Ground

variable {k : Type*} [CommRing k] [Algebra k K] [ground : Algebra k (RatFunc K⸨X⸩)]

local instance (priority := 2500) lowerPointScalar : SMul k (RatFunc K⸨X⸩) := ground.toSMul

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 850000 in
/-- The generating frame of the lower formal point determines a point of the
same torsor over the inner disk, with the original formal germ. -/
theorem exists_analyticPoint_of_formalFrame
    {R S ι : Type*} [CommRing R] [CommRing S] [Algebra k S] [Algebra R S] [Algebra k A[X]]
    [IsScalarTower k K A[X]] [IsScalarTower k K (RatFunc K⸨X⸩)]
    [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 0 < q)
    (b : S →ₐ[k] RatFunc K⸨X⸩) (Y : Matrix ι ι S)
    (hGen : Algebra.adjoin R (Set.range fun ij : ι × ι => Y ij.1 ij.2) = ⊤)
    (hBase : ∀ a : R, b (algebraMap R S a) ∈ (laurentLogTaylor (K := K) r A).range)
    (F : (Matrix ι ι K⸨X⸩)ˣ) (W₁ W₂ : (Matrix ι ι (LaurentLogBase K))ˣ)
    (h : ((r ^ q : ℝ≥0) : ℝ≥0∞) < min (matrixLaurentRadius F.val) (matrixLaurentRadius F⁻¹.val))
    (hNorm : Y.map b.toRingHom = W₁.val.map formalBaseEmbedding.toRingHom *
      F.val.map ((RatFunc.C : K⸨X⸩ →+* RatFunc K⸨X⸩).comp (formalLaurentExpand K q hq)) *
        W₂.val.map formalBaseEmbedding.toRingHom) :
    ∃ a : S →ₐ[k] A[X], ∀ x, laurentLogTaylor (K := K) r A (a x) = b x := by
  obtain ⟨B, hB⟩ := exists_laurentLogTaylor_matrixUnit_of_lt_powerRadius A hq F h
  obtain ⟨V₁, h₁⟩ := exists_laurentLogBaseUnit_toDisk (K := K) (r := r) A W₁
  obtain ⟨V₂, h₂⟩ := exists_laurentLogBaseUnit_toDisk (K := K) (r := r) A W₂
  let t := (laurentLogTaylorAlgHom (K := K) (r := r) A).restrictScalars k
  let M := V₁.val * B.val * V₂.val
  have hM : M.map t.toRingHom = Y.map b.toRingHom := by
    change (V₁.val * B.val * V₂.val).map (laurentLogTaylor (K := K) r A) = _
    rw [Matrix.map_mul, Matrix.map_mul, h₁, hB, h₂, hNorm]
  have hIn (x : S) : b x ∈ t.range := by
    have hx : x ∈ Algebra.adjoin R (Set.range fun ij : ι × ι => Y ij.1 ij.2) := by
      rw [hGen]
      trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        exact ⟨M i j, congrArg (fun N => N i j) hM⟩
    | algebraMap a => exact hBase a
    | add x y _ _ hx hy => simpa only [map_add] using t.range.add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using t.range.mul_mem hx hy
  let e := AlgEquiv.ofInjective t (laurentLogTaylor_injective r A)
  let a := e.symm.toAlgHom.comp (b.codRestrict t.range hIn)
  exact ⟨a, fun x => congrArg Subtype.val (e.apply_symm_apply ((b.codRestrict t.range hIn) x))⟩

end Ground
end EValuesFactorization.TateDisk
