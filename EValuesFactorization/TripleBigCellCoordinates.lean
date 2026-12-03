import EValuesFactorization.PointwiseLDUChart

/-! Points of a literal multiplication chart have unique factor coordinates. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

open WideE

section TensorPoint

variable {k A B C J : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [CommRing J]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k J]

local notation "T" => (A ⊗[k] B) ⊗[k] C

/-- Evaluate the tensor product of the three coordinate rings on a choice
of points of the three factors over the same algebra. -/
def tripleChartPoint (l : A →ₐ[k] J) (m : B →ₐ[k] J) (r : C →ₐ[k] J) : T →ₐ[k] J :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift l m fun _ _ => Commute.all _ _)
    r fun _ _ => Commute.all _ _

@[simp] theorem tripleChartPoint_tmul
    (l : A →ₐ[k] J) (m : B →ₐ[k] J) (r : C →ₐ[k] J) (a : A) (b : B) (c : C) :
    tripleChartPoint l m r ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (l a * m b) * r c := by
  simp [tripleChartPoint]

end TensorPoint

variable {k H A B C J : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]
  [CommRing J] [Algebra k J]

local notation "T" => (A ⊗[k] B) ⊗[k] C

/-- The chart evaluates the literal product of the three chosen points. -/
theorem tripleChartPoint_comp_tripleHopfProduct
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (l : A →ₐ[k] J) (m : B →ₐ[k] J) (r : C →ₐ[k] J) :
    (tripleChartPoint l m r).comp (tripleHopfProduct πL πD πU) =
      hopfPointMul (l.comp (πL : H →ₐ[k] A)) (hopfPointMul
        (m.comp (πD : H →ₐ[k] B)) (r.comp (πU : H →ₐ[k] C))) := by
  let e := tripleChartPoint l m r
  let jL : A →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let jM : B →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let jU : C →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hl : e.comp jL = l := AlgHom.ext fun a => by
    change e ((a ⊗ₜ[k] 1) ⊗ₜ[k] 1) = l a
    simp [e]
  have hm : e.comp jM = m := AlgHom.ext fun b => by
    change e ((1 ⊗ₜ[k] b) ⊗ₜ[k] 1) = m b
    simp [e]
  have hr : e.comp jU = r := AlgHom.ext fun c => by
    change e ((1 ⊗ₜ[k] 1) ⊗ₜ[k] c) = r c
    simp [e]
  have hOne (p : H →ₐ[k] J) : hopfPointMul p hopfPointOne = p := by
    letI : Group (H →ₐ[k] J) := hopfPointGroup (k := k) (H := H) (A := J)
    exact mul_one p
  change e.comp (hopfPointListProduct
    [jL.comp (πL : H →ₐ[k] A), jM.comp (πD : H →ₐ[k] B), jU.comp (πU : H →ₐ[k] C)]) = _
  have hl' : e.comp (jL.comp (πL : H →ₐ[k] A)) = l.comp (πL : H →ₐ[k] A) :=
    congrArg (fun v : A →ₐ[k] J => v.comp (πL : H →ₐ[k] A)) hl
  have hm' : e.comp (jM.comp (πD : H →ₐ[k] B)) = m.comp (πD : H →ₐ[k] B) :=
    congrArg (fun v : B →ₐ[k] J => v.comp (πD : H →ₐ[k] B)) hm
  have hr' : e.comp (jU.comp (πU : H →ₐ[k] C)) = r.comp (πU : H →ₐ[k] C) :=
    congrArg (fun v : C →ₐ[k] J => v.comp (πU : H →ₐ[k] C)) hr
  simp only [hopfPointListProduct_cons, hopfPointListProduct_nil, hopfPointMul_postcompose,
    hopfPointOne_postcompose, hOne, hl', hm', hr']

/-- If two choices of factor points give the same group point, the exact
localization chart forces the two choices to coincide. -/
theorem tripleChartPoint_injective_on_product
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    {d : H} (chart : Localization.Away d ≃ₐ[k] T)
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) =
      tripleHopfProduct πL πD πU a)
    {l l' : A →ₐ[k] J} {m m' : B →ₐ[k] J} {r r' : C →ₐ[k] J}
    (h : (tripleChartPoint l m r).comp (tripleHopfProduct πL πD πU) =
      (tripleChartPoint l' m' r').comp (tripleHopfProduct πL πD πU)) :
    l = l' ∧ m = m' ∧ r = r' := by
  let e := tripleChartPoint l m r
  let e' := tripleChartPoint l' m' r'
  have he : e.comp chart.toAlgHom = e'.comp chart.toAlgHom := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro a
    change e (chart (algebraMap H (Localization.Away d) a)) =
      e' (chart (algebraMap H (Localization.Away d) a))
    rw [hChart]
    exact AlgHom.congr_fun h a
  have he' : e = e' := AlgHom.ext fun t => by
    obtain ⟨z, rfl⟩ := chart.surjective t
    exact AlgHom.congr_fun he z
  refine ⟨AlgHom.ext fun a => ?_, AlgHom.ext fun b => ?_, AlgHom.ext fun c => ?_⟩
  · simpa [e, e'] using AlgHom.congr_fun he' ((a ⊗ₜ[k] (1 : B)) ⊗ₜ[k] (1 : C))
  · simpa [e, e'] using AlgHom.congr_fun he' (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] (1 : C))
  · simpa [e, e'] using AlgHom.congr_fun he' (((1 : A) ⊗ₜ[k] (1 : B)) ⊗ₜ[k] c)

end EValuesFactorization
