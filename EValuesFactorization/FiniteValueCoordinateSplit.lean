import EValuesFactorization.FiniteTensorSupportSplit
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename

/-! The transition on finite coordinates is the inclusion of the left factor after splitting. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

variable {k C I J : Type} [Field k] [CommRing C] [Algebra k C]

open scoped Classical in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 130000 in
private theorem exists_finitePolynomialSplit {s t : Finset J} (h : s ⊆ t) :
    ∃ e : MvPolynomial t k ≃ₐ[k] (MvPolynomial s k ⊗[k] MvPolynomial (t \ s : Finset J) k),
      e.toAlgHom.comp (MvPolynomial.rename (fun i : s => (⟨i.val, h i.property⟩ : t))) =
        Algebra.TensorProduct.includeLeft := by
  let A := MvPolynomial s k
  let B := MvPolynomial (t \ s : Finset J) k
  let T := MvPolynomial t k
  let j₁ : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let j₂ : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let l : A →ₐ[k] T := MvPolynomial.rename (fun i : s => (⟨i.val, h i.property⟩ : t))
  let r : B →ₐ[k] T := MvPolynomial.rename
    (fun i : (t \ s : Finset J) => (⟨i.val, Finset.sdiff_subset i.property⟩ : t))
  let v (i : t) : A ⊗[k] B := if hi : i.val ∈ s then j₁ (MvPolynomial.X ⟨i.val, hi⟩) else
    j₂ (MvPolynomial.X (⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩ : (t \ s : Finset J)))
  let f : T →ₐ[k] A ⊗[k] B := MvPolynomial.aeval v
  let g : A ⊗[k] B →ₐ[k] T := Algebra.TensorProduct.productMap l r
  have fL : f.comp l = j₁ := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.aeval v (MvPolynomial.rename _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    simp only [v, dif_pos i.property]
    rfl
  have fR : f.comp r = j₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.aeval v (MvPolynomial.rename _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    simp only [v, dif_neg (Finset.mem_sdiff.mp i.property).2]
    rfl
  have gL : g.comp j₁ = l := by
    apply AlgHom.ext
    intro x
    change l x * r 1 = l x
    rw [map_one, mul_one]
  have gR : g.comp j₂ = r := by
    apply AlgHom.ext
    intro x
    change l 1 * r x = r x
    rw [map_one, one_mul]
  have fg : f.comp g = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext
    · change (f.comp g).comp j₁ = (AlgHom.id _ _).comp j₁
      rw [AlgHom.comp_assoc, gL, fL, AlgHom.id_comp]
    · change (f.comp g).comp j₂ = (AlgHom.id _ _).comp j₂
      rw [AlgHom.comp_assoc, gR, fR, AlgHom.id_comp]
  have gf : g.comp f = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (MvPolynomial.aeval v (MvPolynomial.X i)) = MvPolynomial.X i
    rw [MvPolynomial.aeval_X]
    by_cases hi : i.val ∈ s
    · simp only [v, dif_pos hi]
      rw [show g (j₁ _) = l _ from AlgHom.congr_fun gL _]
      exact MvPolynomial.rename_X _ _
    · simp only [v, dif_neg hi]
      rw [show g (j₂ _) = r _ from AlgHom.congr_fun gR _]
      exact MvPolynomial.rename_X _ _
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, fL⟩

section ProductSplit

variable {P Q Ps Qs : Type} [CommRing P] [CommRing Q] [CommRing Ps] [CommRing Qs]
  [Algebra k P] [Algebra k Q] [Algebra k Ps] [Algebra k Qs]
  (Pnew Qnew : Type) [CommRing Pnew] [CommRing Qnew] [Algebra k Pnew] [Algebra k Qnew]

/-- Two coordinate inclusions split together, with the added coordinates in the right factor. -/
def IsSplitCoordinateMap (p : P →ₐ[k] Ps) (q : Q →ₐ[k] Qs) : Prop :=
  ∃ e : (Ps ⊗[k] Qs) ≃ₐ[k] ((P ⊗[k] Q) ⊗[k] (Pnew ⊗[k] Qnew)),
    e.toAlgHom.comp (Algebra.TensorProduct.map p q) = Algebra.TensorProduct.includeLeft

private theorem splitCoordinateMap_of_equivs
    (p : P →ₐ[k] Ps) (q : Q →ₐ[k] Qs)
    (eP : Ps ≃ₐ[k] (P ⊗[k] Pnew)) (eQ : Qs ≃ₐ[k] (Q ⊗[k] Qnew))
    (hP : eP.toAlgHom.comp p = Algebra.TensorProduct.includeLeft)
    (hQ : eQ.toAlgHom.comp q = Algebra.TensorProduct.includeLeft) :
    IsSplitCoordinateMap Pnew Qnew p q := by
  let e := (Algebra.TensorProduct.congr eP eQ).trans
    (Algebra.TensorProduct.tensorTensorTensorComm k k P Pnew Q Qnew)
  refine ⟨e, Algebra.TensorProduct.ext' fun a b => ?_⟩
  have hp : eP (p a) = a ⊗ₜ[k] 1 := AlgHom.congr_fun hP a
  have hq : eQ (q b) = b ⊗ₜ[k] 1 := AlgHom.congr_fun hQ b
  change Algebra.TensorProduct.tensorTensorTensorComm k k P Pnew Q Qnew
    (eP (p a) ⊗ₜ[k] eQ (q b)) = (a ⊗ₜ[k] b) ⊗ₜ[k] 1
  rw [hp, hq, Algebra.TensorProduct.tensorTensorTensorComm_tmul, Algebra.TensorProduct.one_def]

end ProductSplit

open scoped Classical in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Splitting both finite supports turns the old polynomial and group coordinates
into the left tensor factor, with the original generator maps. -/
theorem exists_finiteValueCoordinateSplit (F : I → Subalgebra k C)
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    IsSplitCoordinateMap (MvPolynomial (s' \ s : Finset J) k)
      (⨂[k] i : (t' \ t : Finset I), F i.val)
      (MvPolynomial.rename (R := k) (fun j : s => (⟨j.val, hs j.property⟩ : s')))
      (finiteSupportInclusion F ht) := by
  obtain ⟨eP, hP⟩ := exists_finitePolynomialSplit (k := k) hs
  obtain ⟨eT, hT⟩ := exists_finiteSupportSplit F ht
  exact splitCoordinateMap_of_equivs _ _ _ _ eP eT hP hT

end

end EValuesFactorization
