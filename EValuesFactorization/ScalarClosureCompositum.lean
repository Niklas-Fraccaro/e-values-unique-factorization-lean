import EValuesFactorization.ScalarCompositumEtale
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement

/-! The compositum with the relative algebraic closure of the scalars. -/

namespace EValuesFactorization

noncomputable section

/-- In a Galois overfield, the compositum with the relative algebraic closure
of the smaller coefficient field is again Galois over the base field. -/
theorem isGalois_adjoin_algebraicClosure
    {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsGalois F Ω] :
    IsGalois F (IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)) := by
  let M := IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)
  letI : Algebra.IsSeparable F M := Algebra.IsSeparable.of_algHom _ _ M.val
  refine { to_isSeparable := inferInstance, to_normal := ?_ }
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  change (IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)).map σ.toAlgHom ≤ M
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  apply IntermediateField.subset_adjoin F (algebraicClosure K Ω : Set Ω)
  exact (map_mem_algebraicClosure_iff (σ.restrictScalars K).toAlgHom).mpr hx

/-- A finite separable subextension of the scalar compositum is contained
in a compositum with an embedded finite scalar field. -/
theorem exists_finite_scalarCompositum_of_le_adjoin_algebraicClosure
    {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] (J : IntermediateField F Ω) [FiniteDimensional F J] [Algebra.IsSeparable F J]
    (hJ : J ≤ IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)) :
    ∃ C : IntermediateField K Ω, FiniteDimensional K C ∧ C ≤ algebraicClosure K Ω ∧
      J ≤ IntermediateField.adjoin F (C : Set Ω) := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F J
  have hGen : IntermediateField.adjoin F ({(x : Ω)} : Set Ω) = J := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg (IntermediateField.lift (F := J)) hx
  obtain ⟨s, hs, hxs⟩ := IntermediateField.exists_finset_of_mem_adjoin (hJ x.property)
  let C := IntermediateField.adjoin K (s : Set Ω)
  letI : FiniteDimensional K C := IntermediateField.finiteDimensional_adjoin
    (fun a ha => mem_algebraicClosure_iff'.mp (hs ha))
  refine ⟨C, inferInstance, IntermediateField.adjoin_le_iff.mpr hs, ?_⟩
  rw [← hGen, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact IntermediateField.adjoin.mono F (s : Set Ω) (C : Set Ω)
    (IntermediateField.subset_adjoin K (s : Set Ω)) hxs

/-- In an algebraically closed overfield, the relative algebraic closure
is the embedded image of an algebraic closure of the coefficient field. -/
theorem exists_algEquiv_relativeAlgebraicClosure
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] :
    Nonempty (AlgebraicClosure K ≃ₐ[K] algebraicClosure K Ω) := by
  let j : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) Ω := j.toRingHom.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) Ω := IsScalarTower.of_algHom j
  have hC : j.fieldRange = algebraicClosure K Ω := by
    apply le_antisymm
    · rintro x ⟨a, rfl⟩
      exact mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := K) a).map j)
    · intro x hx
      have h := mem_algebraicClosure_iff'.mpr
        ((mem_algebraicClosure_iff'.mp hx).tower_top (A := AlgebraicClosure K))
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (AlgebraicClosure K) Ω)] at h
      exact IntermediateField.mem_bot.mp h
  exact ⟨(AlgEquiv.ofInjective j j.injective).trans (IntermediateField.equivOfEq hC)⟩

/-- With characteristic-zero scalars, any finite subextension inside the
scalar compositum is contained in a finite Galois scalar compositum. -/
theorem exists_finiteGalois_scalarCompositum_of_le_adjoin_algebraicClosure
    {K F Ω : Type*} [Field K] [CharZero K] [Field F] [Field Ω] [IsAlgClosed Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    (J : IntermediateField F Ω) [FiniteDimensional F J] [Algebra.IsSeparable F J]
    (hJ : J ≤ IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω)) :
    ∃ C : FiniteGaloisIntermediateField K Ω, C.toIntermediateField ≤ algebraicClosure K Ω ∧
      J ≤ IntermediateField.adjoin F (C.toIntermediateField : Set Ω) := by
  obtain ⟨C, hFin, hC, hGen⟩ := exists_finite_scalarCompositum_of_le_adjoin_algebraicClosure J hJ
  obtain ⟨e⟩ := exists_algEquiv_relativeAlgebraicClosure (K := K) (Ω := Ω)
  let A := algebraicClosure K Ω
  letI : IsGalois K (AlgebraicClosure K) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  letI : IsGalois K A := IsGalois.of_algEquiv e
  let C₀ := C.comap A.val
  have hC₀ : C₀.map A.val = C :=
    IntermediateField.map_comap_eq_self (by simpa only [IntermediateField.fieldRange_val] using hC)
  letI : FiniteDimensional K C := hFin
  let eC := (C₀.equivMap A.val).trans (IntermediateField.equivOfEq hC₀)
  letI : FiniteDimensional K C₀ := eC.symm.toLinearEquiv.finiteDimensional
  let D₀ := IntermediateField.normalClosure K C₀ A
  letI : FiniteDimensional K D₀ := normalClosure.is_finiteDimensional K C₀ A
  letI : IsGalois K D₀ := IsGalois.normalClosure K C₀ A
  let D := D₀.map A.val
  let eD := D₀.equivMap A.val
  letI : FiniteDimensional K D := eD.toLinearEquiv.finiteDimensional
  letI : IsGalois K D := IsGalois.of_algEquiv eD
  have hD : D ≤ A := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hCD : C ≤ D :=
    hC₀.ge.trans (IntermediateField.map_mono A.val (IntermediateField.le_normalClosure C₀))
  exact ⟨⟨D⟩, hD, hGen.trans (IntermediateField.adjoin.mono F (C : Set Ω) (D : Set Ω) hCD)⟩

/-- A finite Galois extension of the scalars gives a finite Galois
extension of the original field after taking the compositum. -/
theorem finiteDimensional_isGalois_adjoin_scalarField
    {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsGalois F Ω] (C : IntermediateField K Ω)
    [FiniteDimensional K C] [IsGalois K C] :
    FiniteDimensional F (IntermediateField.adjoin F (C : Set Ω)) ∧
      IsGalois F (IntermediateField.adjoin F (C : Set Ω)) := by
  let D := IntermediateField.adjoin F (C : Set Ω)
  have hFin : FiniteDimensional F D := by
    obtain ⟨x, hx⟩ := Field.exists_primitive_element K C
    have hGen : IntermediateField.adjoin K ({(x : Ω)} : Set Ω) = C := by
      simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
        congrArg (IntermediateField.lift (F := C)) hx
    have hEq : IntermediateField.adjoin F ({(x : Ω)} : Set Ω) = D := by
      apply le_antisymm
      · exact IntermediateField.adjoin.mono F _ (C : Set Ω) (Set.singleton_subset_iff.mpr x.property)
      · apply IntermediateField.adjoin_le_iff.mpr
        have hle : IntermediateField.adjoin K ({(x : Ω)} : Set Ω) ≤
            (IntermediateField.adjoin F ({(x : Ω)} : Set Ω)).restrictScalars K :=
          IntermediateField.adjoin_le_iff.mpr
            (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin F _ (by simp)))
        exact hGen.ge.trans hle
    rw [← hEq]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) (x : Ω))
  refine ⟨hFin, { to_isSeparable := Algebra.IsSeparable.of_algHom _ _ D.val, to_normal := ?_ }⟩
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  change (IntermediateField.adjoin F (C : Set Ω)).map σ.toAlgHom ≤ D
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  apply IntermediateField.subset_adjoin F (C : Set Ω)
  let j : C →ₐ[K] Ω := (σ.restrictScalars K).toAlgHom.comp C.val
  have hN : j.fieldRange ≤ C := j.fieldRange_le_normalClosure.trans
    (IntermediateField.normalClosure_of_normal (F := K) (K := C) (L := Ω)).le
  exact hN ⟨⟨x, hx⟩, rfl⟩

/-- The finite scalar field that generates a rational compositum is its
relative algebraic closure, computed inside the compositum itself. -/
theorem finiteDimensional_and_adjoin_algebraicClosure_of_scalarCompositum
    {K F Ω ι : Type} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] (e : FractionRing (MvPolynomial ι K) ≃ₐ[K] F)
    (C : IntermediateField K Ω) [FiniteDimensional K C] :
    let D := IntermediateField.adjoin F (C : Set Ω)
    FiniteDimensional K (algebraicClosure K D) ∧
      IntermediateField.adjoin F (algebraicClosure K D : Set D) = ⊤ := by
  let D := IntermediateField.adjoin F (C : Set Ω)
  let j : C →ₐ[K] D := IntermediateField.inclusion
    (show C ≤ D.restrictScalars K from IntermediateField.subset_adjoin F (C : Set Ω))
  let A := j.fieldRange
  letI : FiniteDimensional K A := (AlgEquiv.ofInjective j j.injective).toLinearEquiv.finiteDimensional
  have hImage : Subtype.val '' (A : Set D) = C := by
    ext x
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact c.property
    · intro hx
      exact ⟨j ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hTop : IntermediateField.adjoin F (A : Set D) = ⊤ := by
    apply (IntermediateField.lift_injective D)
    rw [IntermediateField.lift_adjoin, hImage, IntermediateField.lift_top]
  change FiniteDimensional K (algebraicClosure K D) ∧
    IntermediateField.adjoin F (algebraicClosure K D : Set D) = ⊤
  rw [algebraicClosure_eq_of_scalarCompositum e A hTop]
  exact ⟨inferInstance, hTop⟩

/-- A subextension generated by its own algebraic scalars lies in the
ambient scalar compositum. -/
theorem le_adjoin_algebraicClosure_of_generated
    {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] (J : IntermediateField F Ω)
    (hJ : IntermediateField.adjoin F (algebraicClosure K J : Set J) = ⊤) :
    J ≤ IntermediateField.adjoin F (algebraicClosure K Ω : Set Ω) := by
  have h := congrArg (IntermediateField.lift (F := J)) hJ
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top] at h
  rw [← h]
  apply IntermediateField.adjoin.mono F
  rintro _ ⟨x, hx, rfl⟩
  exact mem_algebraicClosure_iff'.mpr ((mem_algebraicClosure_iff'.mp hx).map (J.val.restrictScalars K))

end

end EValuesFactorization
