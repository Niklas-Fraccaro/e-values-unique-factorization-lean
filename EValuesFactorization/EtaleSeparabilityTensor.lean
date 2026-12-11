import Mathlib.RingTheory.Etale.Basic

/-! Unique square-zero lifting from a separability tensor. -/

namespace EValuesFactorization

open scoped BigOperators TensorProduct

universe u

private theorem mul_eq_zero_of_mem_squareZero {B : Type u} [CommRing B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  rw [← Ideal.mem_bot, ← hI, pow_two]
  exact Ideal.mul_mem_mul hx hy

/-- A separability tensor forces two lifts through a square-zero ideal to agree. -/
theorem formallyUnramified_of_separabilityTensor {R S : Type u} {ι : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] (a b : ι → S)
    (hOne : ∑ i, a i * b i = 1)
    (hComm : ∀ s : S, (∑ i, (s * a i) ⊗ₜ[R] b i) = ∑ i, a i ⊗ₜ[R] (b i * s)) :
    Algebra.FormallyUnramified R S := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ I hI g h hgh
  let d := g.toLinearMap - h.toLinearMap
  have hd (s : S) : d s ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change (Ideal.Quotient.mk I) (g s - h s) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun hgh s
  let μ : S →ₗ[R] S →ₗ[R] B := LinearMap.mk₂ R (fun x y => g x * d y)
    (fun x x' y => by simp only [map_add, add_mul])
    (fun r x y => by simp only [map_smul, smul_mul_assoc])
    (fun x y y' => by simp only [map_add, mul_add])
    (fun r x y => by simp only [map_smul, mul_smul_comm])
  let z := ∑ i, g (a i) * d (b i)
  have hz : z ∈ I := Ideal.sum_mem I fun i _ => I.mul_mem_left _ (hd (b i))
  have hgOne : ∑ i, g (a i) * g (b i) = 1 := by
    simp only [← map_mul, ← map_sum, hOne, map_one]
  apply AlgHom.ext
  intro s
  have he := congrArg (TensorProduct.lift μ) (hComm s)
  simp only [map_sum, TensorProduct.lift.tmul] at he
  change (∑ i, g (s * a i) * d (b i)) = ∑ i, g (a i) * d (b i * s) at he
  have hdMul (x y : S) : d (x * y) = g x * d y + d x * h y := by
    change g (x * y) - h (x * y) = g x * (g y - h y) + (g x - h x) * h y
    rw [map_mul, map_mul]
    ring
  have heL : (∑ i, g (s * a i) * d (b i)) = g s * z := by
    simp only [z, map_mul, mul_assoc, Finset.mul_sum]
  have heR : (∑ i, g (a i) * d (b i * s)) = d s + z * h s := by
    simp only [hdMul, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hgOne, one_mul, z]
  rw [heL, heR] at he
  apply sub_eq_zero.mp
  change d s = 0
  calc
    d s = g s * z - h s * z := by rw [he]; ring
    _ = d s * z := by rw [← sub_mul]; rfl
    _ = 0 := mul_eq_zero_of_mem_squareZero I hI (hd s) hz

set_option maxHeartbeats 450000 in
/-- A projective algebra with a separability tensor is formally étale. -/
theorem formallyEtale_of_projective_of_separabilityTensor {R S : Type u} {ι : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Projective R S] [Fintype ι] (a b : ι → S)
    (hOne : ∑ i, a i * b i = 1)
    (hComm : ∀ s : S, (∑ i, (s * a i) ⊗ₜ[R] b i) = ∑ i, a i ⊗ₜ[R] (b i * s)) :
    Algebra.FormallyEtale R S := by
  letI : Algebra.FormallyUnramified R S := formallyUnramified_of_separabilityTensor a b hOne hComm
  constructor
  intro B _ _ I hI
  let q := Ideal.Quotient.mkₐ R I
  refine ⟨Algebra.FormallyUnramified.comp_injective I hI, ?_⟩
  intro f
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q.toLinearMap f.toLinearMap
    (show Function.Surjective q from Ideal.Quotient.mk_surjective)
  have hl' (x : S) : q (l x) = f x := LinearMap.congr_fun hl x
  let d : S →ₗ[R] S →ₗ[R] B := LinearMap.mk₂ R (fun x y => l (x * y) - l x * l y)
    (fun x x' y => by simp only [add_mul, map_add]; ring)
    (fun r x y => by simp only [smul_mul_assoc, map_smul, smul_sub])
    (fun x y y' => by simp only [mul_add, map_add]; ring)
    (fun r x y => by simp only [mul_smul_comm, map_smul, smul_sub])
  have hd (x y : S) : d x y ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (l (x * y) - l x * l y) = 0
    rw [map_sub q, map_mul q, hl', hl', hl', map_mul f, sub_self]
  let w : S →ₗ[R] B := ∑ i, (Algebra.lmul R B (l (a i))).comp (d (b i))
  have hw (s : S) : w s = ∑ i, l (a i) * d (b i) s := by
    rw [LinearMap.sum_apply]
    rfl
  have hwI (s : S) : w s ∈ I := by
    rw [hw]
    exact Ideal.sum_mem I fun i _ => I.mul_mem_left _ (hd (b i) s)
  let D := ∑ i, l (a i) * l (b i)
  have hD : D - 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q ((∑ i, l (a i) * l (b i)) - 1) = 0
    rw [map_sub q, map_one q, sub_eq_zero, map_sum]
    simp only [map_mul q, hl']
    simp only [← map_mul f, ← map_sum f, hOne, map_one]
  have hDmul (x y : S) : D * d x y = d x y := by
    have h := mul_eq_zero_of_mem_squareZero I hI hD (hd x y)
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  have hSwap (x y : S) : (∑ i, l (a i) * d (b i * x) y) = l x * w y := by
    let m : S →ₗ[R] S →ₗ[R] B := LinearMap.mk₂ R (fun s t => l s * d t y)
      (fun s s' t => by simp only [map_add, add_mul])
      (fun r s t => by simp only [map_smul, smul_mul_assoc])
      (fun s t t' => by simp only [map_add, LinearMap.add_apply, mul_add])
      (fun r s t => by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm])
    have he := congrArg (TensorProduct.lift m) (hComm x)
    simp only [map_sum, TensorProduct.lift.tmul] at he
    change (∑ i, l (x * a i) * d (b i) y) = ∑ i, l (a i) * d (b i * x) y at he
    rw [← he, hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := mul_eq_zero_of_mem_squareZero I hI (hd x (a i)) (hd (b i) y)
    change (l (x * a i) - l x * l (a i)) * d (b i) y = 0 at h
    rwa [sub_mul, sub_eq_zero, mul_assoc] at h
  have hAssoc (z x y : S) : d z (x * y) = d (z * x) y + d z x * l y - l z * d x y := by
    change l (z * (x * y)) - l z * l (x * y) =
      l ((z * x) * y) - l (z * x) * l y + (l (z * x) - l z * l x) * l y -
        l z * (l (x * y) - l x * l y)
    rw [mul_assoc z x y]
    ring
  have hWmul (x y : S) : w (x * y) = l x * w y + w x * l y - d x y := by
    calc
      w (x * y) = (∑ i, l (a i) * d (b i * x) y) + w x * l y - D * d x y := by
        rw [hw (x * y), hw x, Finset.sum_mul]
        change _ = _ - (∑ i, l (a i) * l (b i)) * d x y
        rw [Finset.sum_mul]
        simp only [hAssoc, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = _ := by rw [hSwap, hDmul]
  let m := l + w
  have hm (x : S) : q (m x) = f x := by
    change q (l x + w x) = f x
    have hQw : q (w x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hwI x)
    rw [map_add, hl', hQw, add_zero]
  have hmMul (x y : S) : m (x * y) = m x * m y := by
    change l (x * y) + w (x * y) = (l x + w x) * (l y + w y)
    rw [hWmul]
    change l (x * y) + (l x * w y + w x * l y - (l (x * y) - l x * l y)) = _
    have hZ := mul_eq_zero_of_mem_squareZero I hI (hwI x) (hwI y)
    rw [show (l x + w x) * (l y + w y) = l x * l y + l x * w y + w x * l y + w x * w y by ring,
      hZ, add_zero]
    ring
  have hUnit : m 1 = 1 := by
    have h : m 1 - 1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (m 1 - 1) = 0
      rw [map_sub, hm, map_one, map_one, sub_self]
    have h2 := mul_eq_zero_of_mem_squareZero I hI h h
    have hId : m 1 * m 1 = m 1 := by simpa only [one_mul] using (hmMul 1 1).symm
    have he : (m 1 - 1) * (m 1 - 1) = 1 - m 1 := by
      calc
        _ = m 1 * m 1 - m 1 - m 1 + 1 := by ring
        _ = _ := by rw [hId]; ring
    exact (sub_eq_zero.mp (he.symm.trans h2)).symm
  let g : S →ₐ[R] B :=
    { m with
      map_one' := hUnit
      map_zero' := m.map_zero
      map_mul' := hmMul
      commutes' := fun r => by
        change m (algebraMap R S r) = algebraMap R B r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hUnit, ← Algebra.algebraMap_eq_smul_one] }
  exact ⟨g, AlgHom.ext hm⟩

end EValuesFactorization
