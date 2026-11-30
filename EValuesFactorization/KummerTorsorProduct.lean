import EValuesFactorization.CyclicHopfModel
import Mathlib.RingTheory.PiTensorProduct

/-! Sections of a finite tensor product of cyclic torsor algebras. -/

noncomputable section

open scoped TensorProduct BigOperators

namespace EValuesFactorization

/-- Sections of the factors over the same ring map induce a section of the
finite tensor product. On pure tensors this map is the product of the sections. -/
theorem exists_section_of_finite_tensor_product {ι B A S : Type*} [Fintype ι]
    [CommRing B] [CommRing A] [CommRing S] [Algebra B S]
    (C : ι → Type*) [∀ i, CommRing (C i)] [∀ i, Algebra B (C i)]
    (e : (⨂[B] i, C i) ≃ₐ[B] S) (f : B →+* A)
    (h : ∀ i, ∃ s : C i →+* A, s.comp (algebraMap B (C i)) = f) :
    ∃ s : S →+* A, s.comp (algebraMap B S) = f := by
  classical
  choose s hs using h
  letI : Algebra B A := f.toAlgebra
  let s₀ (i : ι) : C i →ₐ[B] A :=
    { toRingHom := s i, commutes' := RingHom.congr_fun (hs i) }
  let g : MultilinearMap B C A :=
    (MultilinearMap.mkPiAlgebra B ι A).compLinearMap fun i => (s₀ i).toLinearMap
  have hg₁ : g 1 = 1 := by
    simp only [g, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Pi.one_apply, AlgHom.toLinearMap_apply, map_one, Finset.prod_const_one]
  have hgMul (x y : ∀ i, C i) : g (x * y) = g x * g y := by
    simp only [g, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Pi.mul_apply, AlgHom.toLinearMap_apply, map_mul, Finset.prod_mul_distrib]
  let q := (PiTensorProduct.liftAlgHom g hg₁ hgMul).comp e.symm.toAlgHom
  exact ⟨q.toRingHom, RingHom.ext q.commutes⟩

namespace TateDisk

open NNReal Polynomial WideE

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- A tame fixed-radius cover splits a finite tensor product of cyclic
torsor algebras when the orders all divide the cover degree. -/
theorem exists_muTorsorProduct_section_under_powerCover
    (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    [Algebra K L₀[X]] {S ι : Type*} [CommRing S] [Algebra L₀[X] S] [Fintype ι]
    (C : ι → Type*) [∀ i, CommRing (C i)] [∀ i, Algebra K (C i)] [∀ i, Algebra L₀[X] (C i)]
    [∀ i, IsScalarTower K L₀[X] (C i)] {n : ι → ℕ}
    (T : ∀ i, AffineHopfTorsor K L₀[X] (C i) (MuCoordinateAlgebra K (n i)))
    (e : (⨂[L₀[X]] i, C i) ≃ₐ[L₀[X]] S)
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m) :
    ∃ s : S →+* L₁[X], s.comp (algebraMap L₀[X] S) =
      Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) := by
  apply exists_section_of_finite_tensor_product C e
  intro i
  exact exists_muTorsor_section_under_powerCover L₀ L₁ (T i) hm htame (hn i)

end TateDisk

end EValuesFactorization
