import WideE.TorsorBaseChange
import Mathlib.RingTheory.Bialgebra.Hom

/-! Differential maps over a common base induce maps on the genuine
Picard–Vessiot constant Hopf algebras. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct
open StrictEUnit

attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

section Differential

variable {k Q S T : Type*} [Field k] [CommRing Q] [CommRing S] [CommRing T]
  [Algebra k Q] [Algebra k S] [Algebra k T] [Algebra Q S] [Algebra Q T]
  [IsScalarTower k Q S] [IsScalarTower k Q T]
  (dQ : Derivation k Q Q) (dS : Derivation k S S) (dT : Derivation k T T)
  (hS : ∀ q, dS (algebraMap Q S q) = algebraMap Q S (dQ q))
  (hT : ∀ q, dT (algebraMap Q T q) = algebraMap Q T (dQ q))
  (f : S →ₐ[Q] T) (hf : ∀ s, dT (f s) = f (dS s))

local notation "H" => pvConstantAlgebra dQ dS hS
local notation "J" => pvConstantAlgebra dQ dT hT
local notation "F" => Algebra.TensorProduct.map f f

include hf in
private theorem pvTensorMap_differential (z : S ⊗[Q] S) :
    relativeTensorDerivation dQ dT hT (F z) =
      F (relativeTensorDerivation dQ dS hS z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s t =>
    simp only [Algebra.TensorProduct.map_tmul, relativeTensorDerivation_tmul, map_add, hf]

/-- The map of relative tensor squares restricts to their differential constants. -/
def pvConstantMap : H →ₐ[k] J :=
  (((F).restrictScalars k).comp (H).val).codRestrict J (by
    intro x
    change relativeTensorDerivation dQ dT hT (F (x : S ⊗[Q] S)) = 0
    rw [pvTensorMap_differential dQ dS dT hS hT f hf, x.property, map_zero])

local notation "j" => pvConstantMap dQ dS dT hS hT f hf

@[simp]
theorem pvConstantMap_coe (x : H) : (j x : T ⊗[Q] T) = F (x : S ⊗[Q] S) := rfl

/-- Flat stages with injective inclusion have injective transition maps on
their constant coordinates. -/
theorem pvConstantMap_injective [Module.Flat Q S] [Module.Flat Q T]
    (hi : Function.Injective f) : Function.Injective j := by
  let g : (S ⊗[Q] S) →ₐ[Q] (T ⊗[Q] T) := F
  have hg : g.toLinearMap = TensorProduct.map f.toLinearMap f.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have hgi : Function.Injective g := by
    change Function.Injective g.toLinearMap
    rw [hg]
    exact TensorProduct.map_injective_of_flat_flat _ _ hi hi
  intro x y hxy
  exact Subtype.ext (hgi (congrArg Subtype.val hxy))

theorem pvConstantMultiplication_natural (z : S ⊗[k] H) :
    pvConstantMultiplication dQ dT hT (Algebra.TensorProduct.map (f.restrictScalars k) j z) =
      F (pvConstantMultiplication dQ dS hS z) := by
  let lhs := ((pvConstantMultiplication dQ dT hT).restrictScalars k).comp
    (Algebra.TensorProduct.map (f.restrictScalars k) j)
  let rhs := ((F).restrictScalars k).comp ((pvConstantMultiplication dQ dS hS).restrictScalars k)
  have he : lhs = rhs := Algebra.TensorProduct.ext' fun s x => by
    change pvConstantMultiplication dQ dT hT (f s ⊗ₜ[k] j x) =
      F (pvConstantMultiplication dQ dS hS (s ⊗ₜ[k] x))
    simp only [Algebra.TensorProduct.map_tmul, pvConstantMultiplication_tmul, pvConstantMap_coe,
      map_mul, map_one]
  exact DFunLike.congr_fun he z

variable (eS : Function.Bijective (pvConstantMultiplication dQ dS hS))
  (eT : Function.Bijective (pvConstantMultiplication dQ dT hT))

local notation "cS" => AlgEquiv.ofBijective (pvConstantMultiplication dQ dS hS) eS
local notation "cT" => AlgEquiv.ofBijective (pvConstantMultiplication dQ dT hT) eT

/-- The transition on constants intertwines the canonical torsor coactions. -/
theorem pvConstantMap_coaction :
    (inverseMultiplicationCoaction cT).comp f =
      (Algebra.TensorProduct.map f j).comp (inverseMultiplicationCoaction cS) := by
  apply AlgHom.ext
  intro s
  apply (cT).injective
  change cT ((cT).symm ((1 : T) ⊗ₜ[Q] f s)) =
    cT (Algebra.TensorProduct.map f j ((cS).symm ((1 : S) ⊗ₜ[Q] s)))
  rw [AlgEquiv.apply_symm_apply]
  change _ = pvConstantMultiplication dQ dT hT
    (Algebra.TensorProduct.map (f.restrictScalars k) j ((cS).symm ((1 : S) ⊗ₜ[Q] s)))
  rw [pvConstantMultiplication_natural]
  change _ = F (cS ((cS).symm ((1 : S) ⊗ₜ[Q] s)))
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul, map_one]

private theorem pvTripleChart_natural (z : S ⊗[k] (H ⊗[k] H)) :
    pvTripleChart cT
        (Algebra.TensorProduct.map (f.restrictScalars k) (Algebra.TensorProduct.map j j) z) =
      Algebra.TensorProduct.map f F (pvTripleChart cS z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul h g =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, pvTripleChart_tmul]
      have he := pvConstantMultiplication_natural dQ dS dT hS hT f hf (s ⊗ₜ[k] h)
      change cT (f s ⊗ₜ[k] j h) = F (cS (s ⊗ₜ[k] h)) at he
      rw [he]
      generalize cS (s ⊗ₜ[k] h) = x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, mixedAlgebraAssoc_tmul,
          AlgHom.id_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_algHom]
        exact congrArg (fun y : T ⊗[Q] T => f a ⊗ₜ[Q] y)
          (pvConstantMultiplication_natural dQ dS dT hS hT f hf (b ⊗ₜ[k] g))

private theorem pvMiddleInsertion_natural (z : S ⊗[Q] S) :
    pvMiddleInsertion (k := k) (F z) =
      Algebra.TensorProduct.map f F (pvMiddleInsertion (k := k) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [Algebra.TensorProduct.map_tmul, pvMiddleInsertion_tmul, map_one]

variable [Nontrivial S] [Nontrivial T]
  (hCS : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s)
  (hCT : ∀ t, dT t = 0 → ∃ c : k, algebraMap k T c = t)

local notation "ΔS" => pvConstantComultiplication dQ dS hS eS hCS
local notation "ΔT" => pvConstantComultiplication dQ dT hT eT hCT
local notation "εS" => candidateCounit dQ dS hS hCS
local notation "εT" => candidateCounit dQ dT hT hCT

private theorem pvConstantMap_comul (x : H) :
    Algebra.TensorProduct.map j j (ΔS x) = ΔT (j x) := by
  apply (Algebra.TensorProduct.includeRight_injective (algebraMap k T).injective :
    Function.Injective (Algebra.TensorProduct.includeRight : (J ⊗[k] J) →ₐ[k] T ⊗[k] (J ⊗[k] J)))
  apply (pvTripleChart cT).injective
  change pvTripleChart cT ((1 : T) ⊗ₜ[k] Algebra.TensorProduct.map j j (ΔS x)) =
    pvTripleChart cT ((1 : T) ⊗ₜ[k] ΔT (j x))
  have h := pvTripleChart_natural dQ dS dT hS hT f hf eS eT ((1 : S) ⊗ₜ[k] ΔS x)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, map_one,
    pvConstantComultiplication_spec] at h
  rw [h, pvConstantComultiplication_spec, pvConstantMap_coe, pvMiddleInsertion_natural]

omit [Nontrivial S] [Nontrivial T] in
private theorem pvDiagonalTensorMul_natural (z : S ⊗[Q] S) :
    diagonalTensorMul (F z) = f (diagonalTensorMul z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change f a * f b = f (a * b)
    exact (f.map_mul a b).symm

private theorem pvConstantMap_counit (x : H) : εT (j x) = εS x := by
  apply (algebraMap k T).injective
  rw [candidateCounit_scalar, pvConstantMap_coe, pvDiagonalTensorMul_natural,
    ← candidateCounit_scalar dQ dS hS hCS x]
  exact (f.restrictScalars k).commutes (εS x)

/-- The differential transition intertwines comultiplication and counit of
the actual PV constant Hopf algebras. -/
def pvConstantBialgMap :
    letI := pvConstantHopfAlgebra dQ dS hS eS hCS
    letI := pvConstantHopfAlgebra dQ dT hT eT hCT
    H →ₐc[k] J := by
  letI := pvConstantHopfAlgebra dQ dS hS eS hCS
  letI := pvConstantHopfAlgebra dQ dT hT eT hCT
  exact BialgHom.ofAlgHom j (LinearMap.ext (pvConstantMap_counit dQ dS dT hS hT f hf hCS hCT))
    (LinearMap.ext (pvConstantMap_comul dQ dS dT hS hT f hf eS eT hCS hCT))

/-- The restriction map of affine PV groups is dominant for an injective map
of faithfully flat differential stages over their common base. -/
theorem pvConstantBialgMap_injective [Module.FaithfullyFlat Q S] [Module.FaithfullyFlat Q T]
    (hi : Function.Injective f) :
    Function.Injective (pvConstantBialgMap dQ dS dT hS hT f hf eS eT hCS hCT) :=
  pvConstantMap_injective dQ dS dT hS hT f hf hi

end Differential

section BaseChange

variable {k Q A S T H J : Type*}
  [CommRing k] [CommRing Q] [CommRing A] [CommRing S] [CommRing T] [CommRing H] [CommRing J]
  [Algebra k Q] [Algebra k A] [Algebra k S] [Algebra k T] [Algebra k H] [Algebra k J]
  [Algebra Q A] [Algebra Q S] [Algebra Q T]
  [IsScalarTower k Q A] [IsScalarTower k Q S] [IsScalarTower k Q T]

/-- An injective stage transition remains injective after flat extension of the base. -/
theorem pvBaseChangeMap_injective [Module.Flat Q A] (f : S →ₐ[Q] T)
    (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id A A) f) := by
  let g := Algebra.TensorProduct.map (AlgHom.id A A) f
  have hg : (g.restrictScalars Q).toLinearMap = f.toLinearMap.lTensor A :=
    TensorProduct.ext' fun _ _ => rfl
  change Function.Injective (g.restrictScalars Q).toLinearMap
  rw [hg]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hf

/-- Extending the base of two equivariant stages preserves the same map on their
constant group coordinates. -/
theorem coactionBaseChange_natural
    (ρ : S →ₐ[Q] S ⊗[k] H) (σ : T →ₐ[Q] T ⊗[k] J)
    (f : S →ₐ[Q] T) (j : H →ₐ[k] J)
    (h : σ.comp f = (Algebra.TensorProduct.map f j).comp ρ) :
    (WideE.coactionBaseChange (A := A) σ).comp (Algebra.TensorProduct.map (AlgHom.id A A) f) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id A A) f) j).comp
        (WideE.coactionBaseChange (A := A) ρ) := by
  let fA := Algebra.TensorProduct.map (AlgHom.id A A) f
  let aS := fiberMixedAssoc (k := k) (B := Q) (A := A) (R := S) (H := H)
  let aT := fiberMixedAssoc (k := k) (B := Q) (A := A) (R := T) (H := J)
  have hTensor (a : A) (z : S ⊗[k] H) :
      aT.symm (a ⊗ₜ[Q] Algebra.TensorProduct.map f j z) =
        Algebra.TensorProduct.map fA j (aS.symm (a ⊗ₜ[Q] z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul s t => rfl
  apply Algebra.TensorProduct.ext'
  intro a s
  change aT.symm (a ⊗ₜ[Q] σ (f s)) =
    Algebra.TensorProduct.map fA j (aS.symm (a ⊗ₜ[Q] ρ s))
  rw [show σ (f s) = (Algebra.TensorProduct.map f j) (ρ s) from DFunLike.congr_fun h s]
  exact hTensor a (ρ s)

end BaseChange

end

end EValuesFactorization
