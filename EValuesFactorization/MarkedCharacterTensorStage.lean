import EValuesFactorization.SplitHopfTensor
import EValuesFactorization.StageTensorMultiplication
import WideE.HopfRestriction

/-! One split chart on the full algebra induces the exact scalar-extended
chart on every marked character stage. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k Q A B : Type*} [Field k] [CommRing Q] [CommRing A] [CommRing B]
  [HopfAlgebra k Q] [HopfAlgebra k A] [Algebra k B]

private def scalarBaseChangeEquiv
    (f : Q →ₐ[k] A) (d : Q →ₐ[k] B) (c : B →ₐ[k] A)
    (hd : Surjective d) (hc : c.comp d = f) :
    letI : Algebra Q A := f.toRingHom.toAlgebra
    letI : Algebra Q B := d.toRingHom.toAlgebra
    letI : Algebra B A := c.toRingHom.toAlgebra
    B ⊗[Q] A ≃ₐ[B] A := by
  letI : Algebra Q A := f.toRingHom.toAlgebra
  letI : Algebra Q B := d.toRingHom.toAlgebra
  letI : Algebra B A := c.toRingHom.toAlgebra
  have h : (AlgHom.id k A).comp f = c.comp d := hc.symm
  let μ : B ⊗[Q] A →ₐ[B] A :=
    ⟨stageTensorMultiplication d f c (AlgHom.id k A) h, fun z => by
      change stageTensorMultiplication d f c (AlgHom.id k A) h (z ⊗ₜ[Q] (1 : A)) = c z
      rw [stageTensorMultiplication_tmul, map_one, mul_one]⟩
  have hμ (a : A) : μ ((1 : B) ⊗ₜ[Q] a) = a := by
    change stageTensorMultiplication d f c (AlgHom.id k A) h ((1 : B) ⊗ₜ[Q] a) = a
    rw [stageTensorMultiplication_tmul, map_one, one_mul, AlgHom.id_apply]
  have hRight (z : B ⊗[Q] A) : ∃ a : A, (1 : B) ⊗ₜ[Q] a = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [TensorProduct.tmul_add, ha, hb]⟩
    | tmul b a =>
      obtain ⟨q, rfl⟩ := hd b
      refine ⟨f q * a, ?_⟩
      change (1 : B) ⊗ₜ[Q] (algebraMap Q A q * a) = algebraMap Q B q ⊗ₜ[Q] a
      have hBalance : (q • (1 : B)) ⊗ₜ[Q] a = (1 : B) ⊗ₜ[Q] (q • a) :=
        TensorProduct.smul_tmul q (1 : B) a
      rw [Algebra.smul_def q (1 : B), mul_one, Algebra.smul_def q a] at hBalance
      exact hBalance.symm
  refine AlgEquiv.ofBijective μ ⟨?_, fun a => ⟨_, hμ a⟩⟩
  intro x y he
  obtain ⟨a, rfl⟩ := hRight x
  obtain ⟨b, rfl⟩ := hRight y
  rw [hμ, hμ] at he
  rw [he]

private theorem scalarBaseChangeEquiv_apply_right
    (f : Q →ₐ[k] A) (d : Q →ₐ[k] B) (c : B →ₐ[k] A)
    (hd : Surjective d) (hc : c.comp d = f) (a : A) :
    letI : Algebra Q A := f.toRingHom.toAlgebra
    letI : Algebra Q B := d.toRingHom.toAlgebra
    scalarBaseChangeEquiv f d c hd hc ((1 : B) ⊗ₜ[Q] a) = a := by
  letI : Algebra Q A := f.toRingHom.toAlgebra
  letI : Algebra Q B := d.toRingHom.toAlgebra
  change stageTensorMultiplication d f c (AlgHom.id k A) hc.symm ((1 : B) ⊗ₜ[Q] a) = a
  rw [stageTensorMultiplication_tmul, map_one, one_mul, AlgHom.id_apply]

variable (f : Q →ₐc[k] A) (s : A →ₐ[k] B) (c : B →ₐ[k] A)
  (hs : Surjective (s.comp (f : Q →ₐ[k] A)))
  (hc : c.comp (s.comp (f : Q →ₐ[k] A)) = (f : Q →ₐ[k] A))

/-- Use the given global section and coefficient inclusion for the
split tensor chart on the whole coordinate algebra. -/
def splitHopfTensorOfSurjectiveSection (f : Q →ₐc[k] A) (s : A →ₐ[k] B) (c : B →ₐ[k] A)
    (hs : Surjective (s.comp (f : Q →ₐ[k] A)))
    (hc : c.comp (s.comp (f : Q →ₐ[k] A)) = (f : Q →ₐ[k] A)) :
    letI : Algebra B A := c.toRingHom.toAlgebra
    (B ⊗[k] (A ⧸ hopfKernelIdeal f)) ≃ₐ[B] A := by
  letI : Algebra B A := c.toRingHom.toAlgebra
  letI : Algebra Q A := (f : Q →ₐ[k] A).toRingHom.toAlgebra
  letI : Algebra Q B := (s.comp (f : Q →ₐ[k] A)).toRingHom.toAlgebra
  let e : B ⊗[Q] A ≃ₐ[B] A :=
    scalarBaseChangeEquiv (f : Q →ₐ[k] A) (s.comp (f : Q →ₐ[k] A)) c hs hc
  exact (splitHopfTensor f s).symm.trans e

theorem splitHopfTensorOfSurjectiveSection_apply_right (a : A) :
    letI : Algebra B A := c.toRingHom.toAlgebra
    letI : Algebra Q A := (f : Q →ₐ[k] A).toRingHom.toAlgebra
    letI : Algebra Q B := (s.comp (f : Q →ₐ[k] A)).toRingHom.toAlgebra
    splitHopfTensorOfSurjectiveSection f s c hs hc
      (splitHopfTensor f s ((1 : B) ⊗ₜ[Q] a)) = a := by
  letI : Algebra B A := c.toRingHom.toAlgebra
  letI : Algebra Q A := (f : Q →ₐ[k] A).toRingHom.toAlgebra
  letI : Algebra Q B := (s.comp (f : Q →ₐ[k] A)).toRingHom.toAlgebra
  rw [splitHopfTensorOfSurjectiveSection, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    scalarBaseChangeEquiv_apply_right]

set_option maxHeartbeats 1300000 in
/-- The finite marked stage uses the restriction of the same global
section. Its chart embeds into the global chart by the actual kernel
map, with equality of the resulting algebra maps into the value algebra. -/
theorem exists_markedCharacterStageTensorEquiv
    {Q₀ H : Type*} [CommRing Q₀] [CommRing H] [HopfAlgebra k Q₀] [HopfAlgebra k H]
    (j : Q₀ →ₐc[k] H) (a : H →ₐc[k] A)
    (κ : (H ⧸ hopfKernelIdeal j) →ₐ[k] (A ⧸ hopfKernelIdeal f))
    (hκ : κ.comp (Ideal.Quotient.mkₐ k (hopfKernelIdeal j)) =
      (Ideal.Quotient.mkₐ k (hopfKernelIdeal f)).comp (a : H →ₐ[k] A))
    (hInj : Injective κ) :
    letI : Algebra B A := c.toRingHom.toAlgebra
    let D := Algebra.adjoin B (Set.range a)
    ∃ E₀ : (B ⊗[k] (H ⧸ hopfKernelIdeal j)) ≃ₐ[B] D,
      D.val.comp E₀.toAlgHom = (splitHopfTensorOfSurjectiveSection f s c hs hc).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id B B) κ) := by
  letI : Algebra B A := c.toRingHom.toAlgebra
  let s₀ := s.comp (a : H →ₐ[k] A)
  letI : Algebra Q₀ H := (j : Q₀ →ₐ[k] H).toRingHom.toAlgebra
  letI : Algebra Q₀ B := (s₀.comp (j : Q₀ →ₐ[k] H)).toRingHom.toAlgebra
  letI : Algebra Q A := (f : Q →ₐ[k] A).toRingHom.toAlgebra
  letI : Algebra Q B := (s.comp (f : Q →ₐ[k] A)).toRingHom.toAlgebra
  let D := Algebra.adjoin B (Set.range a)
  let E := splitHopfTensorOfSurjectiveSection f s c hs hc
  let σ := Algebra.TensorProduct.map (AlgHom.id B B) κ
  let ν := E.toAlgHom.comp σ
  let e₀ := splitHopfTensor j s₀
  let μ := ν.comp e₀.toAlgHom
  have hμ (x : H) : μ ((1 : B) ⊗ₜ[Q₀] x) = a x := by
    change E (σ (e₀ ((1 : B) ⊗ₜ[Q₀] x))) = a x
    rw [show σ (e₀ ((1 : B) ⊗ₜ[Q₀] x)) = splitHopfTensor f s ((1 : B) ⊗ₜ[Q] a x)
      from splitHopfTensor_natural_on_stage j s₀ f s a κ hκ rfl x]
    exact splitHopfTensorOfSurjectiveSection_apply_right f s c hs hc (a x)
  have hRange : ν.range = D := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := e₀.surjective z
      change μ x ∈ D
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact D.zero_mem
      | add x y hx hy => rw [map_add]; exact D.add_mem hx hy
      | tmul b y =>
        have he : b ⊗ₜ[Q₀] y = b • ((1 : B) ⊗ₜ[Q₀] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [he, Algebra.smul_def, map_mul, μ.commutes, hμ]
        exact D.mul_mem (D.algebraMap_mem b) (Algebra.subset_adjoin ⟨y, rfl⟩)
    · rintro _ ⟨x, rfl⟩
      exact ⟨e₀ ((1 : B) ⊗ₜ[Q₀] x), hμ x⟩
  have hσ : Injective σ :=
    tensorAlgHom_injective (AlgHom.id k B) κ (fun _ _ he => he) hInj
  let E₀ := (AlgEquiv.ofInjective ν (E.injective.comp hσ)).trans (Subalgebra.equivOfEq _ _ hRange)
  exact ⟨E₀, AlgHom.ext fun _ => rfl⟩

end

end EValuesFactorization
