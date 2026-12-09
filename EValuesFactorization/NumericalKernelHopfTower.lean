import EValuesFactorization.HopfKernelMap
import EValuesFactorization.NumericalCharacterKernelStages

/-! The actual finite character kernels form a Hopf tower with the embeddings
of the tensor decomposition. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "K" => AddMonoidAlgebra k₀
local notation "B" => exponentialAlgebra
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k₀

local instance numericalKernelExponentialAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

variable {A : Type} [CommRing A] [HopfAlgebra k₀ A] [IsDomain A]
  {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k₀ (H n)]
  (ev : A →ₐ[k₀] ℂ) (hev : Injective ev)
  (i : ∀ n, H n →ₐc[k₀] H (n + 1)) (hi : ∀ n, Injective (i n))
  (j : ∀ n, H n →ₐc[k₀] A) (hj : ∀ n, Injective (j n))
  (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
  (hCover : ∀ a : A, ∃ n x, j n x = a)
  (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev (j n (u : H n))))

local notation "evₙ" => (fun n => ev.comp (j n : H n →ₐ[k₀] A))
local notation "V" => (fun n => numericalCharacterLattice (evₙ n) (classify n))
local notation "b" => (fun n => numericalCharacterGroupBialgHom (evₙ n)
  (classify n) (hev.comp (hj n)))
local notation "Q" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxRecDepth 4096 in
include hi hStep hCover in
/-- The embeddings into the right tensor factor are compatible with the
Hopf maps on the actual finite character kernels. -/
theorem exists_markedNumericalCharacterKernelHopfTower
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n)
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    ∃ f : K k₀ →ₐc[k₀] A,
      let C := A ⧸ hopfKernelIdeal f
      letI : HopfAlgebra k₀ C := (hopfKernelIdeal_isHopf f).quotientHopf
      letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
      ∃ (e : ∀ n, Q n →ₐc[k₀] C) (g : ∀ n, Q n →ₐc[k₀] Q (n + 1)),
        IsDomain C ∧ (∀ n, Injective (e n)) ∧ (∀ x : C, ∃ n y, e n y = x) ∧
        (∀ n, (e (n + 1)).comp (g n) = e n) ∧
        (∀ n x, e n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) =
          Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x)) ∧
        ∃ E : (B ⊗[k₀] C) ≃ₐ[B] A,
          ∀ n, (E.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B)
            (e n : Q n →ₐ[k₀] C))).range = Algebra.adjoin B (Set.range (j n)) := by
  letI : Algebra B A := jB.toRingHom.toAlgebra
  obtain ⟨f, S, hC, _, hAll, hStages, E, hImage, hf⟩ :=
    exists_numericalCharacterKernelStages_with_phase_maps ev hev i hi j hj hStep hCover classify coverV jB hjB
  let C := A ⧸ hopfKernelIdeal f
  letI : HopfAlgebra k₀ C := (hopfKernelIdeal_isHopf f).quotientHopf
  letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  choose φ hφ using fun n => (hStages n).2.2
  let e (n : ℕ) : Q n →ₐc[k₀] C :=
    hopfKernelMap (b n) f (j n) (M (V n).subtype) (hf n).symm
  have he (n : ℕ) (x : H n) : e n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) =
      Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x) := rfl
  have hEmbed (n : ℕ) (x : Q n) : e n x = (φ n x : C) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)) x
    exact (he n y).trans (hφ n y).symm
  have hEvalStep (n : ℕ) : (evₙ (n + 1)).comp (i n : H n →ₐ[k₀] H (n + 1)) = evₙ n :=
    AlgHom.ext fun x => congrArg ev (DFunLike.congr_fun (hStep n) x)
  have hV : Monotone V := numericalTowerCharacterLattice_monotone i evₙ hEvalStep classify
  let d (n : ℕ) : K (V n) →ₐc[k₀] K (V (n + 1)) :=
    M (AddSubgroup.inclusion (hV (Nat.le_succ n)))
  have hSquare (n : ℕ) : (i n).comp (b n) = (b (n + 1)).comp (d n) :=
    numericalCharacterGroupBialgHom_natural (evₙ n) (evₙ (n + 1)) (classify n) (classify (n + 1))
      (hev.comp (hj n)) (hev.comp (hj (n + 1))) (i n) (hEvalStep n)
  let g (n : ℕ) : Q n →ₐc[k₀] Q (n + 1) :=
    hopfKernelMap (b n) (b (n + 1)) (i n) (d n) (hSquare n)
  refine ⟨f, e, g, hC, ?_, ?_, ?_, he, E, fun n => hImage n (e n) (he n)⟩
  · intro n x y h
    rw [hEmbed, hEmbed] at h
    exact (φ n).injective (Subtype.ext h)
  · intro x
    obtain ⟨n, hn⟩ := hAll x
    refine ⟨n, (φ n).symm ⟨x, hn⟩, ?_⟩
    rw [hEmbed, AlgEquiv.apply_symm_apply]
  · intro n
    apply DFunLike.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)) x
    change e (n + 1) (g n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x)) = _
    rw [show g n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) =
      Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b (n + 1))) (i n x) from rfl, he, he]
    exact congrArg (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f)) (DFunLike.congr_fun (hStep n) x)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxRecDepth 4096 in
include hi hStep hCover in
/-- The unmarked consequences of the numerical character-kernel construction. -/
theorem exists_numericalCharacterKernelHopfTower
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n)
    (jB : B →ₐ[k₀] A) (hjB : ev.comp jB = exponentialAlgebra.val) :
    letI : Algebra B A := jB.toRingHom.toAlgebra
    ∃ f : K k₀ →ₐc[k₀] A,
      let C := A ⧸ hopfKernelIdeal f
      letI : HopfAlgebra k₀ C := (hopfKernelIdeal_isHopf f).quotientHopf
      letI : ∀ n, HopfAlgebra k₀ (Q n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
      ∃ (e : ∀ n, Q n →ₐc[k₀] C) (g : ∀ n, Q n →ₐc[k₀] Q (n + 1)),
        IsDomain C ∧ (∀ n, Injective (e n)) ∧ (∀ x : C, ∃ n y, e n y = x) ∧
        (∀ n, (e (n + 1)).comp (g n) = e n) ∧
        (∀ n x, e n (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)) x) =
          Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal f) (j n x)) ∧
        Nonempty ((B ⊗[k₀] C) ≃ₐ[B] A) := by
  letI : Algebra B A := jB.toRingHom.toAlgebra
  obtain ⟨f, e, g, hDom, hInj, hAll, hComp, hMark, E, _⟩ :=
    exists_markedNumericalCharacterKernelHopfTower ev hev i hi j hj hStep hCover classify coverV jB hjB
  exact ⟨f, e, g, hDom, hInj, hAll, hComp, hMark, ⟨E⟩⟩

end

end EValuesFactorization
