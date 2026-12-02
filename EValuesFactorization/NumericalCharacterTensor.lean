import EValuesFactorization.NumericalCharacterHopfSection

/-! The character splitting over the literal algebra of exponential values. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

/-- Transport a split Hopf coordinate chart to an isomorphic coefficient algebra. -/
theorem tensor_of_rebasedHopfRetraction
    {k Q A B : Type*} [CommRing k] [CommRing Q] [CommRing A] [CommRing B]
    [HopfAlgebra k Q] [HopfAlgebra k A] [Algebra k B]
    (f : Q →ₐc[k] A) (r : A →ₐ[k] Q)
    (hr : r.comp (f : Q →ₐ[k] A) = AlgHom.id k Q)
    (e : Q ≃ₐ[k] B) (jB : B →ₐ[k] A) (he : ∀ q, jB (e q) = f q) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    Nonempty ((B ⊗[k] (A ⧸ hopfKernelIdeal f)) ≃ₐ[B] A) := by
  letI : Algebra Q A := (f : Q →ₐ[k] A).toRingHom.toAlgebra
  let C := A ⧸ hopfKernelIdeal f
  let h : A ≃ₐ[Q] Q ⊗[k] C := splitHopfTensorOfRetraction f r hr
  let t : B ⊗[k] C ≃ₐ[k] Q ⊗[k] C := Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : C ≃ₐ[k] C)
  letI : Algebra B A := jB.toRingHom.toAlgebra
  refine ⟨AlgEquiv.ofRingEquiv (f := t.toRingEquiv.trans h.symm.toRingEquiv) ?_⟩
  intro z
  change h.symm (e.symm z ⊗ₜ[k] (1 : C)) = jB z
  calc
    _ = f (e.symm z) := h.symm.commutes (e.symm z)
    _ = _ := by
      rw [← he, AlgEquiv.apply_symm_apply]

local notation "k₀" => WideE.AlgebraicComplex
local notation "K" => AddMonoidAlgebra k₀
local notation "B" => exponentialAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

local instance numericalTensorBaseAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

variable {A : Type} [CommRing A] [HopfAlgebra k₀ A]
  {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, IsDomain (H n)]
  [∀ n, HopfAlgebra k₀ (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
  (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
  (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
  (hjStep : ∀ n, (j (n + 1)).comp (i n) = j n)
  (coverA : ∀ a : A, ∃ n x, j n x = a)

local notation "j₀" => (fun n => ev.comp (j n : H n →ₐ[k₀] A))

variable (classify : ∀ (n : ℕ) (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))

local notation "V" => (fun n => numericalCharacterLattice (j₀ n) (classify n))

include ev hev i hi j hj hjStep coverA classify in
/-- The literal numerical value algebra is a tensor product over the original
exponential coefficient algebra, with its usual inclusion into the value algebra. -/
theorem exists_numericalCharacterTensor
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n)
    (hB : B →ₐ[k₀] A) (hcomp : ev.comp hB = exponentialAlgebra.val) :
    letI : Algebra B A := hB.toRingHom.toAlgebra
    ∃ f : K k₀ →ₐc[k₀] A,
      Nonempty ((B ⊗[k₀] (A ⧸ hopfKernelIdeal f)) ≃ₐ[B] A) := by
  obtain ⟨f, r, hrf, hRange⟩ :=
    exists_numericalCharacterHopfSection (A := A) (H := H) ev hev i hi j hj hjStep coverA classify coverV
  let g : K k₀ →ₐ[k₀] ℂ := ev.comp (f : K k₀ →ₐ[k₀] A)
  have hrf₀ : (r : A →ₐ[k₀] K k₀).comp (f : K k₀ →ₐ[k₀] A) = AlgHom.id k₀ (K k₀) :=
    congrArg (fun u : K k₀ →ₐc[k₀] K k₀ => (u : K k₀ →ₐ[k₀] K k₀)) hrf
  have hf : Injective f :=
    (show LeftInverse (r : A → K k₀) (f : K k₀ → A) from DFunLike.congr_fun hrf).injective
  let e₀ : K k₀ ≃ₐ[k₀] g.range := AlgEquiv.ofInjective g (hev.comp hf)
  let e₁ : g.range ≃ₐ[k₀] B := Subalgebra.equivOfEq _ _ hRange
  let e : K k₀ ≃ₐ[k₀] B := e₀.trans e₁
  have hε (q : K k₀) : hB (e q) = f q := by
    apply hev
    exact DFunLike.congr_fun hcomp (e q)
  exact ⟨f, tensor_of_rebasedHopfRetraction f r hrf₀ e hB hε⟩

end

end EValuesFactorization
