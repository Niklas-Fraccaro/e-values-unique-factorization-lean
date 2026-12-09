import EValuesFactorization.CharacterBaseChangedStages
import EValuesFactorization.CharacterKernelTransitionInjective
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.MarkedCharacterTensorStage
import EValuesFactorization.NumericalCharacterStageEmbedding
import EValuesFactorization.NumericalCharacterTensor

/-! The finite numerical character kernels are integral stages of the global
kernel appearing in the tensor decomposition. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "K" => AddMonoidAlgebra k₀
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k₀
local notation "B" => exponentialAlgebra

local instance numericalKernelCoefficientAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {A : Type} [CommRing A] [HopfAlgebra k₀ A] [IsDomain A]
  {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
  (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
  (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
  (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
  (hCover : ∀ a : A, ∃ n x, j n x = a)

local notation "j₀" => (fun n => ev.comp (j n : H n →ₐ[k₀] A))
variable (classify : ∀ (n : ℕ) (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))
local notation "V" => (fun n => numericalCharacterLattice (j₀ n) (classify n))
local notation "b" => (fun n => numericalCharacterGroupBialgHom (j₀ n)
  (classify n) (hev.comp (hj n)))
local notation "Cₙ" => (fun n => H n ⧸ hopfKernelIdeal (b n))
local notation "φ" => bialgHomTowerTransition i

include hStep hCover hi in
/-- The kernel of the full numerical phase quotient has an exhaustive tower
of images of the finite character kernels. The chart uses the actual
inclusion of the exponential coefficient algebra. -/
theorem exists_numericalCharacterKernelStages_with_phase_maps
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n)
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    ∃ (f : K k₀ →ₐc[k₀] A) (S : ℕ → Subalgebra k₀ (A ⧸ hopfKernelIdeal f)),
      let C := A ⧸ hopfKernelIdeal f
      IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧
      (∀ n, Algebra.FiniteType k₀ (S n) ∧
        Nonempty ((B ⊗[k₀] Cₙ n) ≃ₐ[B] Algebra.adjoin B (Set.range (j n))) ∧
        ∃ e : Cₙ n ≃ₐ[k₀] S n, ∀ x : H n,
          (e (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) : C) =
            Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x)) ∧
      ∃ E : (B ⊗[k₀] C) ≃ₐ[B] A,
        (∀ n (l : Cₙ n →ₐ[k₀] C),
          (∀ x : H n, l (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) =
            Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x)) →
          (E.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B) l)).range =
            Algebra.adjoin B (Set.range (j n))) ∧
        (∀ n, f.comp (M (V n).subtype) = (j n).comp (b n)) := by
  letI : Algebra B A := jB.toRingHom.toAlgebra
  obtain ⟨f, r, hrf, hRange, hStage⟩ :=
    exists_numericalCharacterHopfSection_with_stages ev hev i hi j hj hStep hCover classify coverV
  let C := A ⧸ hopfKernelIdeal f
  let r₀ : A →ₐ[k₀] K k₀ := r
  have hrf₀ : r₀.comp (f : K k₀ →ₐ[k₀] A) = AlgHom.id k₀ (K k₀) :=
    congrArg (fun u : K k₀ →ₐc[k₀] K k₀ => (u : K k₀ →ₐ[k₀] K k₀)) hrf
  have hf : Injective f :=
    (show LeftInverse (r : A → K k₀) (f : K k₀ → A) from DFunLike.congr_fun hrf).injective
  let g : K k₀ →ₐ[k₀] ℂ := ev.comp (f : K k₀ →ₐ[k₀] A)
  let e : K k₀ ≃ₐ[k₀] B :=
    (AlgEquiv.ofInjective g (hev.comp hf)).trans (Subalgebra.equivOfEq _ _ hRange)
  have he (q : K k₀) : jB (e q) = f q := hev (DFunLike.congr_fun hjB (e q))
  let s : A →ₐ[k₀] B := e.toAlgHom.comp r₀
  have hs : s.comp (f : K k₀ →ₐ[k₀] A) = e.toAlgHom := by
    change (e.toAlgHom.comp r₀).comp (f : K k₀ →ₐ[k₀] A) = e.toAlgHom
    rw [AlgHom.comp_assoc, hrf₀, AlgHom.comp_id]
  have hsSurj : Surjective (s.comp (f : K k₀ →ₐ[k₀] A)) := hs.symm ▸ e.surjective
  have hsCoe : jB.comp (s.comp (f : K k₀ →ₐ[k₀] A)) = (f : K k₀ →ₐ[k₀] A) := by
    rw [hs]
    exact AlgHom.ext he
  let E : (B ⊗[k₀] C) ≃ₐ[B] A := splitHopfTensorOfSurjectiveSection f s jB hsSurj hsCoe
  have hDomain : IsDomain C :=
    isDomain_of_tensorDecomposition_right (k := k₀) (C := C) E
  let d (n : ℕ) := M (V n).subtype
  let h (n : ℕ) : (j n).comp (b n) = f.comp (d n) := (hStage n).symm
  have hMul (n : ℕ) : Injective (characterStageBaseChangeMap (V n) (b n) f (j n) (h n)) :=
    numericalCharacterStageBaseChangeMap_injective ev hev i j hj hStep hCover classify coverV
      f hStage n
  let κ (n : ℕ) : Cₙ n →ₐ[k₀] C := hopfKernelTransition (b n) f (j n) (d n)
    (congrArg (fun g : K (V n) →ₐc[k₀] A => (g : K (V n) →ₐ[k₀] A)) (h n))
  have hκ (n : ℕ) : Injective (κ n) :=
    hopfKernelTransition_injective_of_stageTensorMultiplication (d n) (b n) f (j n) (h n)
      r₀ hrf₀ (hMul n)
  let S (n : ℕ) := (κ n).range
  have hStageImage (n : ℕ) (l : Cₙ n →ₐ[k₀] C)
      (hl : ∀ x : H n, l (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) =
        Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x)) :
      (E.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B) l)).range =
        Algebra.adjoin B (Set.range (j n)) := by
    have hlκ : l = κ n := by
      apply AlgHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)) z
      exact hl x
    subst l
    obtain ⟨En, hEn⟩ := exists_markedCharacterStageTensorEquiv f s jB hsSurj hsCoe
      (b n) (j n) (κ n) (AlgHom.ext fun _ => rfl) (hκ n)
    change (E.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B) (κ n))).range = _
    rw [← hEn]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (En z).property
    · intro hy
      obtain ⟨z, hz⟩ := En.surjective ⟨y, hy⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  refine ⟨f, S, hDomain, ?_, ?_, ?_, E, hStageImage, hStage⟩
  · intro n m hnm z
    rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)) x
    refine ⟨Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b m)) (φ n m hnm y), ?_⟩
    have hcomp := algHom_comp_bialgHomTowerTransition i (fun r => (j r : H r →ₐ[k₀] A))
      (fun r => congrArg (fun g : H r →ₐc[k₀] A => (g : H r →ₐ[k₀] A)) (hStep r)) hnm
    change (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f)) (j m (φ n m hnm y)) =
      (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f)) (j n y)
    exact congrArg (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f)) (DFunLike.congr_fun hcomp y)
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal f) z
    obtain ⟨n, y, rfl⟩ := hCover x
    exact ⟨n, Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) y, rfl⟩
  · intro n
    letI : Algebra.FiniteType k₀ (Cₙ n) := Algebra.FiniteType.of_surjective inferInstance
      (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)))
      (Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)))
    let en := AlgEquiv.ofInjective (κ n) (hκ n)
    refine ⟨Algebra.FiniteType.equiv inferInstance en, ?_, en, fun _ => rfl⟩
    let b₀ : K (V n) →ₐ[k₀] H n := b n
    let d₀ : K (V n) →ₐ[k₀] K k₀ := d n
    let f₀ : K k₀ →ₐ[k₀] A := f
    let i₀ : H n →ₐ[k₀] A := j n
    let s : H n →ₐ[k₀] B := e.toAlgHom.comp (r₀.comp i₀)
    have hAlg : i₀.comp b₀ = f₀.comp d₀ :=
      congrArg (fun g : K (V n) →ₐc[k₀] A => (g : K (V n) →ₐ[k₀] A)) (h n)
    have hd : e.symm.toAlgHom.comp (s.comp b₀) = d₀ := by
      apply AlgHom.ext
      intro z
      change e.symm (e (r₀ (i₀ (b₀ z)))) = d₀ z
      rw [e.symm_apply_apply, show i₀ (b₀ z) = f₀ (d₀ z) from DFunLike.congr_fun hAlg z]
      exact DFunLike.congr_fun hrf₀ (d₀ z)
    have hc : f₀.comp e.symm.toAlgHom = jB := by
      apply AlgHom.ext
      intro z
      change f (e.symm z) = jB z
      rw [← he, e.apply_symm_apply]
    have hs : i₀.comp b₀ = jB.comp (s.comp b₀) := by
      rw [← hc, AlgHom.comp_assoc, hd]
      exact hAlg
    apply nonempty_characterBaseChangedStageEquiv_of_multiplication (b n) s i₀ jB hs
    exact stageTensorMultiplication_injective_of_coeffEquiv d₀ b₀ f₀ i₀ hAlg
      (s.comp b₀) jB e.symm hd hc hs (hMul n)

include hStep hCover hi in
/-- The finite character kernels give an exhaustive system of embedded stages
of the right tensor factor over the original exponential coefficient algebra. -/
theorem exists_numericalCharacterKernelStages
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n)
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    ∃ (f : K k₀ →ₐc[k₀] A) (S : ℕ → Subalgebra k₀ (A ⧸ hopfKernelIdeal f)),
      let C := A ⧸ hopfKernelIdeal f
      IsDomain C ∧ Monotone S ∧ (∀ c : C, ∃ n, c ∈ S n) ∧
      (∀ n, Algebra.FiniteType k₀ (S n) ∧
        Nonempty ((B ⊗[k₀] Cₙ n) ≃ₐ[B] Algebra.adjoin B (Set.range (j n))) ∧
        ∃ e : Cₙ n ≃ₐ[k₀] S n, ∀ x : H n,
          (e (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) : C) =
            Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x)) ∧
      Nonempty ((B ⊗[k₀] C) ≃ₐ[B] A) := by
  obtain ⟨f, S, hC, hMono, hAll, hStages, E, _, _⟩ :=
    exists_numericalCharacterKernelStages_with_phase_maps ev hev i hi j hj hStep hCover classify coverV jB hjB
  exact ⟨f, S, hC, hMono, hAll, hStages, ⟨E⟩⟩

end

end EValuesFactorization
