import EValuesFactorization.NumericalCharacterSections
import EValuesFactorization.GlobalCharacterSplit

/-! The Hopf retraction onto all numerical characters. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "K" => AddMonoidAlgebra k₀
local notation "B" => exponentialAlgebra
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k₀

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

local instance exponentialTensorBaseAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

private theorem numericalCharacterRange_of_stages
    (V : ℕ → AddSubgroup k₀) (hV : Monotone V)
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n) (g : K k₀ →ₐ[k₀] ℂ)
    (hRange : ∀ n, (g.comp (M (V n).subtype : K (V n) →ₐ[k₀] K k₀)).range =
      exponentialSubgroupAlgebra (V n)) :
    g.range = B := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, y, rfl⟩ := exists_subgroupGroupAlgebra_stage V hV coverV x
    have hmem : g (M (V n).subtype y) ∈ exponentialSubgroupAlgebra (V n) := by
      rw [← hRange]
      exact ⟨y, rfl⟩
    have hle : exponentialSubgroupAlgebra (V n) ≤ B := by
      rw [exponentialSubgroupAlgebra_eq_adjoin, exponentialAlgebra_eq_adjoin]
      apply Algebra.adjoin_mono
      rintro _ ⟨a, rfl⟩
      exact ⟨a.val, rfl⟩
    exact hle hmem
  · rw [exponentialAlgebra_eq_adjoin]
    apply Algebra.adjoin_le
    rintro z ⟨a, rfl⟩
    obtain ⟨n, ha⟩ := coverV a
    have hmem : Complex.exp (a : ℂ) ∈ exponentialSubgroupAlgebra (V n) := by
      rw [exponentialSubgroupAlgebra_eq_adjoin]
      exact Algebra.subset_adjoin ⟨⟨a, ha⟩, rfl⟩
    rw [← hRange] at hmem
    obtain ⟨y, hy⟩ := hmem
    exact ⟨M (V n).subtype y, hy⟩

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
local notation "b" => (fun n => numericalCharacterGroupBialgHom (j₀ n)
  (classify n) (hev.comp (hj n)))
local notation "φ" => bialgHomTowerTransition i

include ev hev i hi j hj hjStep coverA classify in
/-- The phase algebra is a Hopf retract of the numerical union. Its image in
the complex numbers is exactly the original exponential coefficient algebra. -/
theorem exists_numericalCharacterHopfSection_with_stages
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n) :
    ∃ (f : K k₀ →ₐc[k₀] A) (r : A →ₐc[k₀] K k₀),
      r.comp f = BialgHom.id k₀ (K k₀) ∧ (ev.comp (f : K k₀ →ₐ[k₀] A)).range = B ∧
      ∀ n, f.comp (M (V n).subtype) = (j n).comp (b n) := by
  have hj₀ (n : ℕ) : Injective (j₀ n) := hev.comp (hj n)
  have hj₀Step (n : ℕ) : (j₀ (n + 1)).comp (i n : H n →ₐ[k₀] H (n + 1)) = j₀ n := by
    apply AlgHom.ext
    intro x
    exact congrArg ev (DFunLike.congr_fun (hjStep n) x)
  have hV : Monotone V := numericalTowerCharacterLattice_monotone i j₀ hj₀Step classify
  have hφ (n m : ℕ) (h : n ≤ m) : (j m).comp (φ n m h) = j n := by
    apply BialgHom.coe_algHom_injective
    exact algHom_comp_bialgHomTowerTransition i
      (fun r => (j r : H r →ₐ[k₀] A))
      (fun r => congrArg (fun f : H r →ₐc[k₀] A => (f : H r →ₐ[k₀] A)) (hjStep r)) h
  have hb (n m : ℕ) (h : n ≤ m) :
      (φ n m h).comp (b n) = (b m).comp (M (AddSubgroup.inclusion (hV h))) :=
    numericalCharacterGroupBialgHom_natural (j₀ n) (j₀ m) (classify n) (classify m)
      (hj₀ n) (hj₀ m) (φ n m h) (algHom_comp_bialgHomTowerTransition i j₀ hj₀Step h)
  obtain ⟨s, hs, hsφ⟩ := exists_numericalCharacterTowerSections
    i hi j₀ hj₀ hj₀Step classify coverV
  obtain ⟨f, r, hrf, hf⟩ := exists_globalCharacterHopfSection V hV coverV j hj coverA φ hφ b hb s hsφ hs
  let g : K k₀ →ₐ[k₀] ℂ := ev.comp (f : K k₀ →ₐ[k₀] A)
  refine ⟨f, r, hrf, numericalCharacterRange_of_stages V hV coverV g ?_, hf⟩
  intro n
  have hg : g.comp (M (V n).subtype : K (V n) →ₐ[k₀] K k₀) =
      (j₀ n).comp (b n : K (V n) →ₐ[k₀] H n) :=
    AlgHom.ext fun x => congrArg ev (DFunLike.congr_fun (hf n) x)
  rw [hg]
  exact numericalCharacterGroupBialgHom_numerical_range (j₀ n) (classify n) (hj₀ n)

include ev hev i hi j hj hjStep coverA classify in
/-- The phase algebra is a Hopf retract of the numerical union. -/
theorem exists_numericalCharacterHopfSection
    (coverV : ∀ a : k₀, ∃ n, a ∈ V n) :
    ∃ (f : K k₀ →ₐc[k₀] A) (r : A →ₐc[k₀] K k₀),
      r.comp f = BialgHom.id k₀ (K k₀) ∧ (ev.comp (f : K k₀ →ₐ[k₀] A)).range = B := by
  obtain ⟨f, r, hrf, hRange, _⟩ :=
    exists_numericalCharacterHopfSection_with_stages ev hev i hi j hj hjStep coverA classify coverV
  exact ⟨f, r, hrf, hRange⟩

end

end EValuesFactorization
