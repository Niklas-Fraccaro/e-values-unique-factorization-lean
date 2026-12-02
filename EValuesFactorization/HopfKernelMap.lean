import WideE.HopfKernelTorsor

/-! A commuting square of affine group maps induces the actual map of
identity-fiber Hopf quotients. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

variable {k Q A S B : Type*} [Field k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [HopfAlgebra k S] [CommRing B] [HopfAlgebra k B]
  (j : Q →ₐc[k] A) (j' : S →ₐc[k] B) (i : A →ₐc[k] B) (r : Q →ₐc[k] S)

theorem hopfKernelIdeal_map_le (hSquare : i.comp j = j'.comp r) :
    (hopfKernelIdeal j).map (i : A →ₐ[k] B).toRingHom ≤ hopfKernelIdeal j' := by
  have hr := congrArg (fun f : Q →ₐc[k] B => (f : Q →ₐ[k] B).toRingHom) hSquare
  change (i : A →ₐ[k] B).toRingHom.comp (j : Q →ₐ[k] A).toRingHom =
    (j' : S →ₐ[k] B).toRingHom.comp (r : Q →ₐ[k] S).toRingHom at hr
  rw [hopfKernelIdeal, Ideal.map_map, hr, ← Ideal.map_map, hopfKernelIdeal]
  apply Ideal.map_mono
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change Coalgebra.counit (R := k) (r x) = 0
  rw [CoalgHomClass.counit_comp_apply (R := k) r x]
  exact hx

private theorem hopfKernelMap_kills (hSquare : i.comp j = j'.comp r) :
    hopfKernelIdeal j ≤ RingHom.ker (((Ideal.Quotient.mkₐ k (hopfKernelIdeal j')).comp
      (i : A →ₐ[k] B)).toRingHom) := by
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (hopfKernelIdeal_map_le j j' i r hSquare (Ideal.mem_map_of_mem (i : A →ₐ[k] B).toRingHom hx))

set_option maxHeartbeats 650000 in
/-- The coordinate map on the actual kernel is induced by the ambient map. -/
def hopfKernelMap (hSquare : i.comp j = j'.comp r) :
    letI := (hopfKernelIdeal_isHopf j).quotientHopf
    letI := (hopfKernelIdeal_isHopf j').quotientHopf
    (A ⧸ hopfKernelIdeal j) →ₐc[k] (B ⧸ hopfKernelIdeal j') := by
  let K := A ⧸ hopfKernelIdeal j
  let L := B ⧸ hopfKernelIdeal j'
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
  let p := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let p' := (hopfKernelIdeal_isHopf j').quotientBialgHom
  let a : A →ₐ[k] K := p
  let b : B →ₐ[k] L := p'
  let f : A →ₐ[k] B := i
  let c : K →ₐ[k] L := Ideal.Quotient.liftₐ _ (b.comp f) (hopfKernelMap_kills j j' i r hSquare)
  have hc : c.comp a = b.comp f := rfl
  apply BialgHom.ofAlgHom c
  · apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j) x
    change Coalgebra.counit (R := k) (p' (i y)) = Coalgebra.counit (R := k) (p y)
    rw [CoalgHomClass.counit_comp_apply (R := k) p', CoalgHomClass.counit_comp_apply (R := k) i,
      CoalgHomClass.counit_comp_apply (R := k) p]
  · apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j) x
    change Algebra.TensorProduct.map c c (Coalgebra.comul (R := k) (p y)) =
      Coalgebra.comul (R := k) (p' (i y))
    calc
      _ = Algebra.TensorProduct.map c c
          (Algebra.TensorProduct.map a a (Coalgebra.comul (R := k) y)) :=
        congrArg (Algebra.TensorProduct.map c c)
          (CoalgHomClass.map_comp_comul_apply (R := k) p y).symm
      _ = Algebra.TensorProduct.map b b
          (Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) y)) := by
        change ((Algebra.TensorProduct.map c c).comp (Algebra.TensorProduct.map a a))
            (Coalgebra.comul (R := k) y) =
          ((Algebra.TensorProduct.map b b).comp (Algebra.TensorProduct.map f f))
            (Coalgebra.comul (R := k) y)
        rw [← Algebra.TensorProduct.map_comp, hc, Algebra.TensorProduct.map_comp]
      _ = Algebra.TensorProduct.map b b (Coalgebra.comul (R := k) (i y)) :=
        congrArg (Algebra.TensorProduct.map b b) (CoalgHomClass.map_comp_comul_apply (R := k) i y)
      _ = _ := CoalgHomClass.map_comp_comul_apply (R := k) p' (i y)

@[simp] theorem hopfKernelMap_apply (hSquare : i.comp j = j'.comp r) (x : A) :
    letI := (hopfKernelIdeal_isHopf j).quotientHopf
    letI := (hopfKernelIdeal_isHopf j').quotientHopf
    hopfKernelMap j j' i r hSquare (Ideal.Quotient.mkₐ k (hopfKernelIdeal j) x) =
      Ideal.Quotient.mkₐ k (hopfKernelIdeal j') (i x) := rfl

/-- Injectivity of a kernel transition is exactly contraction of the
identity-fiber ideal. -/
theorem hopfKernelMap_injective_iff (hSquare : i.comp j = j'.comp r) :
    letI := (hopfKernelIdeal_isHopf j).quotientHopf
    letI := (hopfKernelIdeal_isHopf j').quotientHopf
    Function.Injective (hopfKernelMap j j' i r hSquare) ↔
      (hopfKernelIdeal j').comap (i : A →ₐ[k] B).toRingHom = hopfKernelIdeal j := by
  letI := (hopfKernelIdeal_isHopf j).quotientHopf
  letI := (hopfKernelIdeal_isHopf j').quotientHopf
  let F := hopfKernelMap j j' i r hSquare
  let p := Ideal.Quotient.mkₐ k (hopfKernelIdeal j)
  constructor
  · intro hF
    apply le_antisymm
    · intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p x = 0
      apply hF
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    · exact (Ideal.map_le_iff_le_comap).mp (hopfKernelIdeal_map_le j j' i r hSquare)
  · intro h
    change Function.Injective F.toLinearMap
    apply (injective_iff_map_eq_zero F.toLinearMap).mpr
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal j) a
    have hx : i x ∈ hopfKernelIdeal j' := Ideal.Quotient.eq_zero_iff_mem.mp ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← h]
    exact hx

end

end EValuesFactorization
