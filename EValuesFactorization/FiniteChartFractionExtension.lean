import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! A finite algebra extension of integral charts gives a finite extension of their function fields. -/

noncomputable section

namespace EValuesFactorization

set_option maxHeartbeats 1300000 in
/-- The images of a finite module spanning set generate the larger function
field over any intermediate field that contains the lower coordinates. -/
theorem finiteDimensional_fraction_of_finiteChart
    {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K] [Field L]
    [Algebra A B] [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing B L] [Module.Finite A B] :
    FiniteDimensional K L := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  let t := algebraMap B L '' (s : Set B)
  let M := IntermediateField.adjoin K t
  letI : Finite t := (s.finite_toSet.image (algebraMap B L)).to_subtype
  letI : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨b, _, rfl⟩ := hx
    have hb : IsIntegral A b := Algebra.IsIntegral.isIntegral (R := A) b
    have h : IsIntegral A (algebraMap B L b) := hb.map (IsScalarTower.toAlgHom A B L)
    exact IsIntegral.tower_top (R := A) (A := K) h)
  have hImage (b : B) : algebraMap B L b ∈ M := by
    have hb : b ∈ Submodule.span A (s : Set B) := hs.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K t ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
        IsScalarTower.algebraMap_apply A K L]
      exact M.mul_mem (M.algebraMap_mem _) hx
  have hTop : M = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    exact M.div_mem (hImage a) (hImage b)
  haveI : FiniteDimensional K (⊤ : IntermediateField K L) := hTop ▸ (inferInstance : FiniteDimensional K M)
  exact (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finiteDimensional

end EValuesFactorization
