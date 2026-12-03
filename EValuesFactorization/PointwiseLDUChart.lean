import EValuesFactorization.DominantLDUChartEval
import EValuesFactorization.TripleHopfProduct
import WideE.BlockExponential

/-! Points of a triangular multiplication chart factor through the actual group inclusions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

section Generators

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private theorem tensor_eq_top_of_factors (S : Subalgebra k (A ⊗[k] B))
    (hA : ∀ a : A, (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) a ∈ S)
    (hB : ∀ b : B, (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) b ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul a b =>
    have h := S.mul_mem (hA a) (hB b)
    change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) ∈ S at h
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

variable {H ι : Type*} [CommRing H] [Algebra k H] (M : Matrix ι ι H)

private theorem mem_of_surjective_generator_map
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M ij.1 ij.2) = ⊤)
    (π : H →ₐ[k] A) (hπ : Surjective π) (f : A →ₐ[k] B) (S : Subalgebra k B)
    (h : ∀ i j, f (π (M i j)) ∈ S) : ∀ a, f a ∈ S := by
  intro a
  obtain ⟨b, rfl⟩ := hπ a
  change b ∈ (S.comap f).comap π
  have hl : Algebra.adjoin k (Set.range fun ij : ι × ι => M ij.1 ij.2) ≤ (S.comap f).comap π := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact h i j
  rw [hGen] at hl
  exact hl (by simp)

end Generators

variable {k H A B C ι β : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]

local notation "T" => (A ⊗[k] B) ⊗[k] C

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The principal leading-minor open has the actual multiplication chart
of the closed lower, middle and upper subgroups. -/
theorem exists_tripleHopfMulChart [IsDomain T]
    (w : ι → β) (M : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M.val ij.1 ij.2) = ⊤)
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (hπL : Surjective πL) (hπD : Surjective πD) (hπU : Surjective πU)
    (hL : BlockUnitriangular (OrderDual.toDual ∘ w) (M.val.map (πL : H →ₐ[k] A)))
    (hD : ∀ i j, w i ≠ w j → πD (M.val i j) = 0)
    (hU : BlockUnitriangular w (M.val.map (πU : H →ₐ[k] C)))
    (hSpan : ∀ t : HopfLieVector k H k,
      ∃ (x : HopfLieVector k A k) (y : HopfLieVector k B k) (z : HopfLieVector k C k),
        hopfLiePullback (πL : H →ₐ[k] A) (BialgHomClass.counitAlgHom_comp πL) x +
          hopfLiePullback (πD : H →ₐ[k] B) (BialgHomClass.counitAlgHom_comp πD) y +
          hopfLiePullback (πU : H →ₐ[k] C) (BialgHomClass.counitAlgHom_comp πU) z = t) :
    ∃ chart : Localization.Away (blockLeadingDetProduct w M.val) ≃ₐ[k] T,
      ∀ a : H, chart (algebraMap H (Localization.Away (blockLeadingDetProduct w M.val)) a) =
        tripleHopfProduct πL πD πU a := by
  let jL : A →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let jD : B →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let jU : C →ₐ[k] T := Algebra.TensorProduct.includeRight
  let pL := jL.comp (πL : H →ₐ[k] A)
  let pD := jD.comp (πD : H →ₐ[k] B)
  let pU := jU.comp (πU : H →ₐ[k] C)
  letI : Group (H →ₐ[k] T) := hopfPointGroup (k := k) (H := H) (A := T)
  let ρ := hopfPointMatrix (A := T) M hΔ hε
  let L := ρ pL
  let D := ρ pD
  let U := ρ pU
  let f := tripleHopfProduct πL πD πU
  have hf : Injective f := tripleHopfProduct_injective πL πD πU hSpan
  have hM : M.val.map f = L.val * D.val * U.val := by
    change (ρ (pL * (pD * (pU * 1)))).val = _
    rw [mul_one, map_mul, map_mul]
    exact congrArg Units.val (mul_assoc L D U).symm
  have hL' := BlockUnitriangular.map (R := A) (S := T) hL jL.toRingHom
  have hU' := BlockUnitriangular.map (R := C) (S := T) hU jU.toRingHom
  have hD' (i j : ι) (h : w i ≠ w j) : D.val i j = 0 := by
    change jD (πD (M.val i j)) = 0
    rw [hD i j h, map_zero]
  have hTop (S : Subalgebra k T) (hSL : ∀ i j, L.val i j ∈ S)
      (hSD : ∀ i j, D.val i j ∈ S) (_ : ∀ i j, D.val⁻¹ i j ∈ S)
      (hSU : ∀ i j, U.val i j ∈ S) : S = ⊤ := by
    have mL := mem_of_surjective_generator_map M.val hGen (πL : H →ₐ[k] A) hπL jL S hSL
    have mD := mem_of_surjective_generator_map M.val hGen (πD : H →ₐ[k] B) hπD jD S hSD
    have mU := mem_of_surjective_generator_map M.val hGen (πU : H →ₐ[k] C) hπU jU S hSU
    let j : A ⊗[k] B →ₐ[k] T := Algebra.TensorProduct.includeLeft
    have hj : S.comap j = ⊤ := tensor_eq_top_of_factors (S.comap j) mL mD
    refine tensor_eq_top_of_factors S (fun a => ?_) mU
    change a ∈ S.comap j
    simp [hj]
  exact ⟨dominantLDUChart w f hf M L D U hM hL'.1 hL'.2 hD' hU'.1 hU'.2 hTop,
    dominantLDUChart_algebraMap w f hf M L D U hM hL'.1 hL'.2 hD' hU'.1 hU'.2 hTop⟩

/-- Any point of the principal open factors through the actual multiplication
chart over its coefficient algebra. -/
theorem tripleFactorization_of_mulChart {J : Type*} [CommRing J] [Algebra k J]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    {d : H} (chart : Localization.Away d ≃ₐ[k] T)
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) =
      tripleHopfProduct πL πD πU a)
    (p : H →ₐ[k] J) (hp : IsUnit (p d)) :
    ∃ (l : A →ₐ[k] J) (m : B →ₐ[k] J) (u : C →ₐ[k] J),
      p = hopfPointMul (l.comp (πL : H →ₐ[k] A)) (hopfPointMul
        (m.comp (πD : H →ₐ[k] B)) (u.comp (πU : H →ₐ[k] C))) := by
  let jL : A →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let jD : B →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let jU : C →ₐ[k] T := Algebra.TensorProduct.includeRight
  let pL := jL.comp (πL : H →ₐ[k] A)
  let pD := jD.comp (πD : H →ₐ[k] B)
  let pU := jU.comp (πU : H →ₐ[k] C)
  let f := tripleHopfProduct πL πD πU
  let q := localizationAwayUnitEval p d hp
  let eval : T →ₐ[k] J := q.comp chart.symm.toAlgHom
  have hpEval (a : H) : eval (f a) = p a := by
    change eval (tripleHopfProduct πL πD πU a) = p a
    rw [← hChart a]
    change q (chart.symm (chart (algebraMap H (Localization.Away d) a))) = p a
    rw [chart.symm_apply_apply, localizationAwayUnitEval_algebraMap]
  refine ⟨eval.comp jL, eval.comp jD, eval.comp jU, ?_⟩
  rw [← show eval.comp f = p from AlgHom.ext hpEval]
  change eval.comp (hopfPointListProduct [pL, pD, pU]) = _
  have hr (a : H →ₐ[k] J) : hopfPointMul a hopfPointOne = a := by
    letI : Group (H →ₐ[k] J) := hopfPointGroup (k := k) (H := H) (A := J)
    exact mul_one a
  simp only [hopfPointListProduct_cons, hopfPointListProduct_nil, hopfPointMul_postcompose,
    hopfPointOne_postcompose, hr, pL, pD, pU, AlgHom.comp_assoc]

/-- The principal leading-minor open consists of actual products of closed
lower, middle and upper subgroup points. -/
theorem exists_tripleFactorization_at_leadingMinor [IsDomain T]
    (w : ι → β) (M : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M.val ij.1 ij.2) = ⊤)
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (hπL : Surjective πL) (hπD : Surjective πD) (hπU : Surjective πU)
    (hL : BlockUnitriangular (OrderDual.toDual ∘ w) (M.val.map (πL : H →ₐ[k] A)))
    (hD : ∀ i j, w i ≠ w j → πD (M.val i j) = 0)
    (hU : BlockUnitriangular w (M.val.map (πU : H →ₐ[k] C)))
    (hSpan : ∀ t : HopfLieVector k H k,
      ∃ (x : HopfLieVector k A k) (y : HopfLieVector k B k) (z : HopfLieVector k C k),
        hopfLiePullback (πL : H →ₐ[k] A) (BialgHomClass.counitAlgHom_comp πL) x +
          hopfLiePullback (πD : H →ₐ[k] B) (BialgHomClass.counitAlgHom_comp πD) y +
          hopfLiePullback (πU : H →ₐ[k] C) (BialgHomClass.counitAlgHom_comp πU) z = t)
    (p : H →ₐ[k] k) (hp : p (blockLeadingDetProduct w M.val) ≠ 0) :
    ∃ (l : A →ₐ[k] k) (d : B →ₐ[k] k) (u : C →ₐ[k] k),
      p = hopfPointMul (l.comp (πL : H →ₐ[k] A)) (hopfPointMul
        (d.comp (πD : H →ₐ[k] B)) (u.comp (πU : H →ₐ[k] C))) := by
  obtain ⟨chart, hChart⟩ := exists_tripleHopfMulChart w M hΔ hε hGen πL πD πU
    hπL hπD hπU hL hD hU hSpan
  exact tripleFactorization_of_mulChart πL πD πU chart hChart p (isUnit_iff_ne_zero.mpr hp)

end

end EValuesFactorization
