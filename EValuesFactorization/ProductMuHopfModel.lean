import EValuesFactorization.TameAbelianTorsor
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-! The split Hopf presentation of the group algebra of a finite product. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (k : Type*) [CommRing k] (G : ι → Type*) [∀ i, CommMonoid (G i)]

private def productGroupAlgebraInclusion (i : ι) :
    MonoidAlgebra k (G i) →ₐc[k] MonoidAlgebra k (∀ i, G i) :=
  MonoidAlgebra.mapDomainBialgHom k (MonoidHom.mulSingle G i)

private def productGroupAlgebraProjection (i : ι) :
    MonoidAlgebra k (∀ i, G i) →ₐc[k] MonoidAlgebra k (G i) :=
  MonoidAlgebra.mapDomainBialgHom k (Pi.evalMonoidHom G i)

omit [Fintype ι] in
private theorem productGroupAlgebra_split (i : ι) :
    Function.LeftInverse (productGroupAlgebraProjection k G i) (productGroupAlgebraInclusion k G i) := by
  have h : (Pi.evalMonoidHom G i).comp (MonoidHom.mulSingle G i) = MonoidHom.id (G i) := by
    ext a
    exact Pi.mulSingle_eq_same i a
  intro a
  change ((productGroupAlgebraProjection k G i).comp (productGroupAlgebraInclusion k G i)) a = a
  rw [productGroupAlgebraProjection, productGroupAlgebraInclusion,
    ← MonoidAlgebra.mapDomainBialgHom_comp, h, MonoidAlgebra.mapDomainBialgHom_id]
  rfl

omit [Fintype ι] in
private theorem productGroupAlgebraInclusion_of (i : ι) (g : G i) :
    productGroupAlgebraInclusion k G i (MonoidAlgebra.of k (G i) g) =
      MonoidAlgebra.of k (∀ j, G j) (Pi.mulSingle i g) := by
  change MonoidAlgebra.mapDomain (MonoidHom.mulSingle G i) (MonoidAlgebra.single g (1 : k)) =
    MonoidAlgebra.single (Pi.mulSingle i g) 1
  rw [MonoidAlgebra.mapDomain_single]
  rfl

set_option maxHeartbeats 600000 in
/-- The product group algebra is the finite tensor product of the factor
group algebras via their coordinate inclusions. -/
private theorem finiteTensorLift_groupAlgebras_bijective :
    Function.Bijective (finiteTensorLift fun i =>
      (productGroupAlgebraInclusion k G i : MonoidAlgebra k (G i) →ₐ[k] MonoidAlgebra k (∀ j, G j))) := by
  let A := ⨂[k] i, MonoidAlgebra k (G i)
  let H := MonoidAlgebra k (∀ i, G i)
  let inc (i : ι) : MonoidAlgebra k (G i) →ₐ[k] H := productGroupAlgebraInclusion k G i
  let f : A →ₐ[k] H := finiteTensorLift inc
  change Function.Bijective f
  have hFactor (i : ι) (a : MonoidAlgebra k (G i)) :
      f (PiTensorProduct.singleAlgHom (R := k) (A := fun j => MonoidAlgebra k (G j)) i a) = inc i a := by
    exact finiteTensorLift_single (R := k) (A := fun j => MonoidAlgebra k (G j)) inc i a
  let F (i : ι) : G i →* A :=
    (PiTensorProduct.singleAlgHom (R := k) (A := fun j => MonoidAlgebra k (G j)) i).toMonoidHom.comp
      (MonoidAlgebra.of k (G i))
  let ψ := (Pi.monoidHomMulEquiv G A).symm F
  let g : H →ₐ[k] A := MonoidAlgebra.lift k (∀ i, G i) A ψ
  have hψ (i : ι) (x : G i) : ψ (Pi.mulSingle i x) = F i x := by
    have he := (Pi.monoidHomMulEquiv G A).apply_symm_apply F
    exact DFunLike.congr_fun (congrFun he i) x
  have hg (i : ι) (x : G i) :
      g (inc i (MonoidAlgebra.of k (G i) x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun j => MonoidAlgebra k (G j)) i
        (MonoidAlgebra.of k (G i) x) := by
    have hInc : inc i (MonoidAlgebra.of k (G i) x) =
      MonoidAlgebra.of k (∀ j, G j) (Pi.mulSingle i x) := productGroupAlgebraInclusion_of k G i x
    rw [hInc]
    change MonoidAlgebra.lift k (∀ j, G j) A ψ
      (MonoidAlgebra.of k (∀ j, G j) (Pi.mulSingle i x)) = _
    rw [MonoidAlgebra.lift_of, hψ]
    rfl
  have hfg : f.comp g = AlgHom.id k H := by
    apply MonoidAlgebra.algHom_ext'
    apply MonoidHom.functions_ext'
    intro i
    apply MonoidHom.ext
    intro x
    change f (g (MonoidAlgebra.of k (∀ j, G j) (Pi.mulSingle i x))) =
      MonoidAlgebra.of k (∀ j, G j) (Pi.mulSingle i x)
    let a := MonoidAlgebra.of k (G i) x
    let b := inc i a
    let c := PiTensorProduct.singleAlgHom (R := k) (A := fun j => MonoidAlgebra k (G j)) i a
    have hb : b = MonoidAlgebra.of k (∀ j, G j) (Pi.mulSingle i x) :=
      productGroupAlgebraInclusion_of k G i x
    have hf : f c = b := hFactor i a
    exact (congrArg (fun y : H => f (g y)) hb.symm).trans ((congrArg f (hg i x)).trans (hf.trans hb))
  have hgf : g.comp f = AlgHom.id k A := by
    apply PiTensorProduct.algHom_ext (R := k) (A := fun j => MonoidAlgebra k (G j))
    intro i
    apply MonoidAlgebra.algHom_ext
    intro x
    change g (f (PiTensorProduct.singleAlgHom (R := k) (A := fun j => MonoidAlgebra k (G j)) i
      (MonoidAlgebra.of k (G i) x))) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun j => MonoidAlgebra k (G j)) i
        (MonoidAlgebra.of k (G i) x)
    have hf := hFactor i (MonoidAlgebra.of k (G i) x)
    exact (congrArg g hf).trans (hg i x)
  exact (AlgEquiv.ofAlgHom f g hfg hgf).bijective

end Product

/-- The coordinate Hopf algebra of the product of the prescribed μ groups. -/
abbrev MuProductCoordinateAlgebra (k : Type*) [CommRing k] {ι : Type*} (n : ι → ℕ) :=
  MonoidAlgebra k (∀ i, Multiplicative (ZMod (n i)))

/-- A single bialgebra equivalence to the product model supplies the split
cyclic inclusions, their retractions, and the tensor comparison. -/
theorem exists_split_cyclic_presentation {ι k H : Type*} [Fintype ι] [CommRing k]
    [CommRing H] [Bialgebra k H] (n : ι → ℕ) (e : H ≃ₐc[k] MuProductCoordinateAlgebra k n) :
    ∃ (j : ∀ i, MuCoordinateAlgebra k (n i) →ₐc[k] H)
      (r : ∀ i, H →ₐc[k] MuCoordinateAlgebra k (n i)),
      (∀ i, Function.LeftInverse (r i) (j i)) ∧
      Function.Bijective (finiteTensorLift (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H))) := by
  classical
  let G := fun i => Multiplicative (ZMod (n i))
  let j (i : ι) : MuCoordinateAlgebra k (n i) →ₐc[k] H :=
    e.symm.toBialgHom.comp (productGroupAlgebraInclusion k G i)
  let r (i : ι) : H →ₐc[k] MuCoordinateAlgebra k (n i) :=
    (productGroupAlgebraProjection k G i).comp e.toBialgHom
  refine ⟨j, r, ?_, ?_⟩
  · intro i x
    change productGroupAlgebraProjection k G i
      (e (e.symm (productGroupAlgebraInclusion k G i x))) = x
    have he : e (e.symm (productGroupAlgebraInclusion k G i x)) =
        productGroupAlgebraInclusion k G i x := e.toAlgEquiv.apply_symm_apply _
    exact (congrArg (productGroupAlgebraProjection k G i) he).trans (productGroupAlgebra_split k G i x)
  · let b : MuProductCoordinateAlgebra k n →ₐ[k] H := e.symm.toAlgEquiv.toAlgHom
    let inc (i : ι) : MuCoordinateAlgebra k (n i) →ₐ[k] MuProductCoordinateAlgebra k n :=
      productGroupAlgebraInclusion k G i
    have hMap : finiteTensorLift (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H)) =
        b.comp (finiteTensorLift inc) := by
      apply PiTensorProduct.algHom_ext (R := k) (A := fun i => MuCoordinateAlgebra k (n i))
      intro i
      apply AlgHom.ext
      intro x
      change finiteTensorLift (fun i => (j i : MuCoordinateAlgebra k (n i) →ₐ[k] H))
        (PiTensorProduct.singleAlgHom (R := k) i x) =
        b (finiteTensorLift inc (PiTensorProduct.singleAlgHom (R := k) i x))
      rw [finiteTensorLift_single, finiteTensorLift_single]
      rfl
    rw [hMap]
    exact e.symm.bijective.comp (finiteTensorLift_groupAlgebras_bijective k G)

namespace TateDisk

open NNReal Polynomial WideE

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

set_option synthInstance.maxHeartbeats 90000 in
/-- A torsor with the product μ group presentation has a section under
the fixed-radius tame cover of a common multiple of the cyclic orders. -/
theorem exists_section_under_powerCover_of_product_mu
    (L₀ L₁ : Type*) [CommRing L₀] [CommRing L₁]
    [Algebra (TateDisk K (r ^ m)) L₀] [Algebra (TateDisk K r) L₁]
    [IsLocalization.Away (coordinate (K := K) (r ^ m)) L₀]
    [IsLocalization.Away (coordinate (K := K) r) L₁]
    {ι H S : Type*} [Fintype ι] [CommRing S] [CommRing H] [Algebra K L₀[X]]
    [Algebra K S] [Algebra L₀[X] S] [IsScalarTower K L₀[X] S] [HopfAlgebra K H]
    (T : AffineHopfTorsor K L₀[X] S H) (n : ι → ℕ)
    (e : H ≃ₐc[K] MuProductCoordinateAlgebra K n)
    (hm : 0 < m) (htame : ¬ p ∣ m) (hn : ∀ i, n i ∣ m) :
    ∃ s : S →+* L₁[X], s.comp (algebraMap L₀[X] S) =
      Polynomial.mapRingHom (laurentExpand (K := K) r m L₀ L₁ hm) := by
  obtain ⟨j, p₀, hSplit, hGroup⟩ := exists_split_cyclic_presentation n e
  exact exists_section_under_powerCover_of_split_cyclic_group L₀ L₁ T n j p₀ hSplit hGroup hm htame hn

end TateDisk

end EValuesFactorization
