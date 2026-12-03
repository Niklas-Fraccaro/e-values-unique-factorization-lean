import EValuesFactorization.ExtendedBigCellFractionUniqueness

/-! The enlarged torus on the normal big cell is a closed affine subgroup candidate. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k S T R : Type*} [CommRing k] [CommRing S] [CommRing T] [CommRing R]
  [Algebra k S] [Algebra k T] [Algebra k R] [Algebra S T] [IsScalarTower k S T]

/-- A surjective evaluation of a principal chart is already surjective on
the affine ring if the inverse of the inverted coordinate is in the image. -/
theorem surjective_eval_of_surjective_localizationAway (d : S) [IsLocalization.Away d T]
    (f : T →ₐ[k] R) (hf : Function.Surjective f) (s : S)
    (hs : f (algebraMap S T d) * f (algebraMap S T s) = 1) :
    Function.Surjective (f.comp (IsScalarTower.toAlgHom k S T)) := by
  intro y
  obtain ⟨z, rfl⟩ := hf y
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj d z
  refine ⟨a * s ^ n, ?_⟩
  let g := f.comp (IsScalarTower.toAlgHom k S T)
  have h : f z * g d ^ n = g a := by
    simpa only [g, AlgHom.comp_apply, map_mul, map_pow, IsScalarTower.coe_toAlgHom] using congrArg f ha
  change g (a * s ^ n) = f z
  calc
    _ = (f z * g d ^ n) * g s ^ n := by rw [map_mul, map_pow, ← h]
    _ = f z := by rw [mul_assoc, ← mul_pow, show g d * g s = 1 from hs, one_pow, mul_one]

section Torus

variable {F H U B B' V N : Type*} [Field F] [CharZero F] [CommRing H] [HopfAlgebra F H]
  [IsDomain H] [Algebra.FiniteType F H] [CommRing U] [HopfAlgebra F U]
  [CommRing B] [HopfAlgebra F B] [CommRing B'] [Algebra F B'] [CommRing V] [HopfAlgebra F V]
  [CommRing N] [Algebra H N] [Algebra F N] [IsScalarTower F H N]

local notation "Chart" => ((U ⊗[F] B') ⊗[F] V)

set_option maxHeartbeats 1300000 in
/-- The torus slice of the enlarged big cell restricts to a surjective
coordinate map of the unlocalized cover, commuting with the original torus quotient. -/
theorem closedBigCellTorus_onChart [Algebra N Chart] [IsScalarTower F N Chart]
    (πL : H →ₐc[F] U) (πD : H →ₐc[F] B) (πU : H →ₐc[F] V)
    (hπD : Function.Surjective πD) (i : B →ₐ[F] B')
    {d : H} (chart : Localization.Away d ≃ₐ[F] ((U ⊗[F] B) ⊗[F] V))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    [IsLocalization.Away (algebraMap H N d) Chart] :
    let b := IsScalarTower.toAlgHom F N Chart
    let j := IsScalarTower.toAlgHom F H N
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id F U) i) (AlgHom.id F V)
    b.comp j = t.comp (tripleHopfProduct πL πD πU) →
      let q := (tripleChartPoint ((Algebra.ofId F B').comp (Bialgebra.counitAlgHom F U))
        (AlgHom.id F B') ((Algebra.ofId F B').comp (Bialgebra.counitAlgHom F V))).comp b
      Function.Surjective q ∧ q.comp j = i.comp (πD : H →ₐ[F] B) := by
  intro b j t hb
  let eL := Bialgebra.counitAlgHom F U
  let eU := Bialgebra.counitAlgHom F V
  let f := tripleChartPoint ((Algebra.ofId F B').comp eL) (AlgHom.id F B') ((Algebra.ofId F B').comp eU)
  let f₀ := tripleChartPoint ((Algebra.ofId F B).comp eL) (AlgHom.id F B) ((Algebra.ofId F B).comp eU)
  have hf₀ : f₀.comp (tripleHopfProduct πL πD πU) = (πD : H →ₐ[F] B) := by
    rw [tripleChartPoint_comp_tripleHopfProduct]
    simp only [f₀, eL, eU, AlgHom.id_comp, AlgHom.comp_assoc, BialgHomClass.counitAlgHom_comp]
    letI : Group (H →ₐ[F] B) := hopfPointGroup
    exact (one_mul ((_ : H →ₐ[F] B) * 1)).trans (mul_one _)
  have hd : IsUnit (πD d) := by
    have h : IsUnit (chart (algebraMap H (Localization.Away d) d)) :=
      (IsLocalization.Away.algebraMap_isUnit d).map chart
    have h' := h.map f₀
    rw [hChart d] at h'
    exact (AlgHom.congr_fun hf₀ d) ▸ h'
  let q := f.comp b
  have hF : f.comp t = i.comp f₀ := by
    rw [tripleChartPoint_comp_middle]
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext'
      intro a z
      simp only [f₀, t, Algebra.TensorProduct.includeLeft_apply, AlgHom.comp_apply, tripleChartPoint_tmul,
        AlgHom.id_apply, map_one, mul_one, map_mul, Algebra.ofId_apply, AlgHom.commutes]
    · apply AlgHom.ext
      intro a
      change tripleChartPoint ((Algebra.ofId F B').comp eL) ((AlgHom.id F B').comp i)
        ((Algebra.ofId F B').comp eU) (((1 : U) ⊗ₜ[F] (1 : B)) ⊗ₜ[F] a) =
        i (f₀ (((1 : U) ⊗ₜ[F] (1 : B)) ⊗ₜ[F] a))
      simp only [f₀, AlgHom.comp_apply, tripleChartPoint_tmul, AlgHom.id_apply, map_one, one_mul,
        Algebra.ofId_apply, AlgHom.commutes]
  have hq : q.comp j = i.comp (πD : H →ₐ[F] B) := by
    change (f.comp b).comp j = _
    rw [AlgHom.comp_assoc, hb, ← AlgHom.comp_assoc, hF, AlgHom.comp_assoc, hf₀]
  obtain ⟨a, ha⟩ := hπD ↑(hd.unit⁻¹)
  have hInv : q (j d) * q (j a) = 1 := by
    rw [show q (j d) = i (πD d) from AlgHom.congr_fun hq d,
      show q (j a) = i (πD a) from AlgHom.congr_fun hq a, ha, ← map_mul]
    have hUnit : πD d * (↑(hd.unit⁻¹) : B) = 1 :=
      (congrArg (· * (↑(hd.unit⁻¹) : B)) hd.unit_spec.symm).trans (Units.mul_inv hd.unit)
    rw [hUnit, map_one]
  have hf : Function.Surjective f := by
    intro a
    refine ⟨(((1 : U) ⊗ₜ[F] a) ⊗ₜ[F] (1 : V)), ?_⟩
    simp only [f, tripleChartPoint_tmul, map_one, AlgHom.id_apply, one_mul, mul_one]
  exact ⟨surjective_eval_of_surjective_localizationAway (algebraMap H N d) f hf (j a) hInv, hq⟩

/-- The torus slice gives a closed affine map over the original torus quotient. -/
theorem exists_closedBigCellTorus [Algebra N Chart] [IsScalarTower F N Chart]
    (πL : H →ₐc[F] U) (πD : H →ₐc[F] B) (πU : H →ₐc[F] V)
    (hπD : Function.Surjective πD) (i : B →ₐ[F] B')
    {d : H} (chart : Localization.Away d ≃ₐ[F] ((U ⊗[F] B) ⊗[F] V))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    [IsLocalization.Away (algebraMap H N d) Chart] :
    let b := IsScalarTower.toAlgHom F N Chart
    let j := IsScalarTower.toAlgHom F H N
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id F U) i) (AlgHom.id F V)
    b.comp j = t.comp (tripleHopfProduct πL πD πU) →
      ∃ q : N →ₐ[F] B', Function.Surjective q ∧ q.comp j = i.comp (πD : H →ₐ[F] B) := by
  intro b j t hb
  obtain ⟨hSurj, hSquare⟩ := closedBigCellTorus_onChart πL πD πU hπD i chart hChart hb
  exact ⟨_, hSurj, hSquare⟩

end Torus

end EValuesFactorization
