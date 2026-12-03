import EValuesFactorization.TripleBigCellCoordinates
import Mathlib.RingTheory.Localization.FractionRing

/-! A function field map of an enlarged big cell is determined by the lower group and the enlarged torus. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

open WideE

variable {k H A B B' C K J : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing B'] [Algebra k B'] [CommRing C] [HopfAlgebra k C]
  [Field K] [Field J] [Algebra k K] [Algebra k J]

local notation "T" => ((A ⊗[k] B) ⊗[k] C)
local notation "S" => ((A ⊗[k] B') ⊗[k] C)

set_option maxHeartbeats 850000 in
/-- Restriction to the three factor inclusions recovers any evaluation of the tensor chart. -/
theorem tripleChartPoint_of_algHom {R : Type*} [CommRing R] [Algebra k R] (f : S →ₐ[k] R) :
    let l : A →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
    let m : B' →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
    let r : C →ₐ[k] S := Algebra.TensorProduct.includeRight
    tripleChartPoint (f.comp l) (f.comp m) (f.comp r) = f := by
  let l : A →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let m : B' →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let r : C →ₐ[k] S := Algebra.TensorProduct.includeRight
  change tripleChartPoint (f.comp l) (f.comp m) (f.comp r) = f
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext'
    intro a b
    have h : (l a * m b) = ((a ⊗ₜ[k] b) ⊗ₜ[k] (1 : C)) := by
      change (((a ⊗ₜ[k] (1 : B')) ⊗ₜ[k] (1 : C)) * ((1 ⊗ₜ[k] b) ⊗ₜ[k] (1 : C))) = _
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change tripleChartPoint (f.comp l) (f.comp m) (f.comp r) ((a ⊗ₜ[k] b) ⊗ₜ[k] (1 : C)) = _
    rw [tripleChartPoint_tmul, map_one, mul_one]
    change f (l a) * f (m b) = f ((a ⊗ₜ[k] b) ⊗ₜ[k] (1 : C))
    rw [← map_mul, h]
  · apply AlgHom.ext
    intro c
    change tripleChartPoint (f.comp l) (f.comp m) (f.comp r) ((1 ⊗ₜ[k] 1) ⊗ₜ[k] c) = f (r c)
    simp only [tripleChartPoint_tmul, map_one, one_mul, AlgHom.comp_apply]

/-- The chart over the original torus is obtained by restricting the middle factor. -/
theorem tripleChartPoint_comp_middle {R : Type*} [CommRing R] [Algebra k R]
    (i : B →ₐ[k] B') (l : A →ₐ[k] R) (m : B' →ₐ[k] R) (r : C →ₐ[k] R) :
    (tripleChartPoint l m r).comp (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)) =
        tripleChartPoint l (m.comp i) r := by
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, tripleChartPoint_tmul, mul_one]
  · apply AlgHom.ext
    intro c
    change tripleChartPoint l m r
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)
        ((1 ⊗ₜ[k] 1) ⊗ₜ[k] c)) = tripleChartPoint l (m.comp i) r ((1 ⊗ₜ[k] 1) ⊗ₜ[k] c)
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, tripleChartPoint_tmul, one_mul]

set_option maxHeartbeats 850000 in
/-- A lift on the fraction field is determined by its map on the original
group and by the values of the enlarged torus coordinates. -/
theorem fractionMap_eq_of_extendedBigCell [IsDomain S] [Algebra S K] [IsScalarTower k S K]
    [IsFractionRing S K] (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐ[k] B') {d : H} (chart : Localization.Away d ≃ₐ[k] T)
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    (f g : K →ₐ[k] J) :
    let j := IsScalarTower.toAlgHom k S K
    let m : B' →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
    let P := (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)).comp
      (tripleHopfProduct πL πD πU)
    (f.comp j).comp P = (g.comp j).comp P → (f.comp j).comp m = (g.comp j).comp m → f = g := by
  intro j m P hLower hMiddle
  let l : A →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let r : C →ₐ[k] S := Algebra.TensorProduct.includeRight
  let x := f.comp j
  let y := g.comp j
  have hx : tripleChartPoint (x.comp l) (x.comp m) (x.comp r) = x := tripleChartPoint_of_algHom x
  have hy : tripleChartPoint (y.comp l) (y.comp m) (y.comp r) = y := tripleChartPoint_of_algHom y
  have hLower' :
      (tripleChartPoint (x.comp l) ((x.comp m).comp i) (x.comp r)).comp (tripleHopfProduct πL πD πU) =
      (tripleChartPoint (y.comp l) ((y.comp m).comp i) (y.comp r)).comp (tripleHopfProduct πL πD πU) := by
    rw [← tripleChartPoint_comp_middle, ← tripleChartPoint_comp_middle, hx, hy,
      AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact hLower
  obtain ⟨hl, _, hr⟩ := tripleChartPoint_injective_on_product πL πD πU chart hChart hLower'
  have hxy : x = y := by
    calc
      x = tripleChartPoint (x.comp l) (x.comp m) (x.comp r) := hx.symm
      _ = tripleChartPoint (y.comp l) (y.comp m) (y.comp r) := by
        rw [hl, show x.comp m = y.comp m from hMiddle, hr]
      _ = y := hy
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := S)
  intro z
  exact AlgHom.congr_fun hxy z

end EValuesFactorization
