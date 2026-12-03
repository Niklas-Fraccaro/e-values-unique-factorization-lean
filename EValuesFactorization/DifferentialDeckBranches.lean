import EValuesFactorization.DifferentialChartTorsor
import Mathlib.RingTheory.TensorProduct.Pi

/-! Differential deck branch evaluations give the affine PV torsor. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct BigOperators

/-- A finite product of copies of a finite-type algebra is of finite type. -/
theorem finiteType_deckCoordinateProduct
    {k H ι : Type*} [CommRing k] [CommRing H] [Algebra k H]
    [Fintype ι] [Algebra.FiniteType k H] : Algebra.FiniteType k (ι → H) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k H).out
  let single (i : ι) (x : H) : ι → H := Pi.single i x
  let t : Finset (ι → H) := Finset.univ.biUnion (fun i => (insert 1 s).image (single i))
  let A := Algebra.adjoin k (↑t : Set (ι → H))
  have hGen (i : ι) (h : H) (hh : h ∈ insert 1 s) : single i h ∈ A :=
    Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hh⟩)
  have hSingle (i : ι) (h : H) : single i h ∈ A := by
    have hh : h ∈ Algebra.adjoin k (↑s : Set H) := hs.symm ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem x hx => exact hGen i x (Finset.mem_insert_of_mem hx)
    | algebraMap c =>
      have hEq : single i (algebraMap k H c) = algebraMap k (ι → H) c * single i 1 := by
        ext j
        by_cases hj : j = i <;> simp [single, Pi.single_apply, hj]
      rw [hEq]
      exact A.mul_mem (A.algebraMap_mem _) (hGen i 1 (Finset.mem_insert_self _ _))
    | add x y _ _ hx hy =>
      have hEq : single i (x + y) = single i x + single i y := by
        ext j
        by_cases hj : j = i <;> simp [single, Pi.single_apply, hj]
      rw [hEq]
      exact A.add_mem hx hy
    | mul x y _ _ hx hy =>
      have hEq : single i (x * y) = single i x * single i y := by
        ext j
        by_cases hj : j = i <;> simp [single, Pi.single_apply, hj]
      rw [hEq]
      exact A.mul_mem hx hy
  refine ⟨⟨t, top_unique (fun u _ => ?_)⟩⟩
  have hEq : ∑ i, single i (u i) = u := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [single]
    · intro i _ hi
      simp [single, Pi.single_apply, Ne.symm hi]
    · simp
  rw [← hEq]
  exact A.sum_mem fun i _ => hSingle i (u i)

set_option maxHeartbeats 850000 in
/-- When a split tensor chart is given by the differential deck steps and the
connected coaction, its coordinates are the actual PV group coordinates. -/
theorem exists_differentialTorsor_of_deckBranches
    {k B S H ι : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [Nontrivial S]
    [Fintype ι] [DecidableEq ι] [Algebra k B] [Algebra k S] [Algebra k H]
    [Algebra B S] [IsScalarTower k B S] [Module.FaithfullyFlat B S] [Algebra.FiniteType k (ι → H)]
    (dB : Derivation k B B) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap B S a) = algebraMap B S (dB a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k S c = a)
    (g : ι → S →ₐ[k] S) (hg : ∀ i a, D (g i a) = g i (D a))
    (ρ : S →ₐ[k] S ⊗[k] H) (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a))
    (E : (S ⊗[B] S) ≃ₐ[S] (ι → S ⊗[k] H))
    (hE : ∀ (a b : S) (i : ι), E (a ⊗ₜ[B] b) i = ((a ⊗ₜ[k] (1 : H)) * ρ (g i b))) :
    ∃ m : Function.Bijective (pvConstantMultiplication dB D hD),
      letI := pvConstantHopfAlgebra dB D hD m hC
      ∃ X : AffineHopfTorsor k B S (pvConstantAlgebra dB D hD),
        ∀ s, tensorDerivation D (X.coaction s) = X.coaction (D s) := by
  let P := Algebra.TensorProduct.piRight k S S (fun _ : ι => H)
  have hP (z : S ⊗[k] (ι → H)) (i : ι) :
      P (tensorDerivation D z) i = tensorDerivation D (P z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul a b => simp only [P, tensorDerivation_tmul, Algebra.TensorProduct.piRight_tmul]
  have hRel (z : S ⊗[B] S) (i : ι) :
      E (relativeTensorDerivation dB D hD z) i = tensorDerivation D (E z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul a b =>
      rw [relativeTensorDerivation_tmul, map_add, Pi.add_apply, hE, hE, hE, Derivation.leibniz,
        tensorDerivation_tmul, hρ, hg, smul_eq_mul, smul_eq_mul]
      ring
  let e := P.trans E.symm
  have he (z : S ⊗[k] (ι → H)) :
      relativeTensorDerivation dB D hD (e z) = e (tensorDerivation D z) := by
    apply E.injective
    ext i
    rw [hRel, show E (e z) = P z from E.apply_symm_apply _, ← hP]
    exact congrFun (E.apply_symm_apply _) i |>.symm
  obtain ⟨m, X, hX, _⟩ := exists_affineHopfTorsor_of_differentialChart dB D hD e he hC
  exact ⟨m, X, hX⟩

end EValuesFactorization
