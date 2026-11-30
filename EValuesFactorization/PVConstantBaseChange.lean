import WideE.TorsorBaseChange
import Mathlib.RingTheory.Bialgebra.Equiv

/-! Constant coordinates of differential torsor charts and their base changes. -/

noncomputable section

open scoped TensorProduct
open StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 75000

section DifferentialChart

variable {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [Nontrivial S]
  [Algebra k B] [Algebra k S] [Algebra k H] [Algebra B S] [IsScalarTower k B S]
  (dB : Derivation k B B) (dS : Derivation k S S)
  (hS : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
  (e : (S ⊗[k] H) ≃ₐ[S] S ⊗[B] S)
  (he : ∀ z, relativeTensorDerivation dB dS hS (e z) = e (tensorDerivation dS z))
  (hC : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s)

local notation "C" => pvConstantAlgebra dB dS hS

private def pvConstantChartInclusion : H →ₐ[k] C :=
  ((e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight).codRestrict C
    (fun h => by
      change relativeTensorDerivation dB dS hS (e ((1 : S) ⊗ₜ[k] h)) = 0
      rw [he, tensorDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, map_zero])

/-- The constants in the relative tensor square are the right factor in any
differential chart. -/
def pvConstantChartEquiv : H ≃ₐ[k] C :=
  AlgEquiv.ofBijective (pvConstantChartInclusion dB dS hS e he) ⟨by
    intro x y hxy
    apply (Algebra.TensorProduct.includeRight_injective (algebraMap k S).injective :
      Function.Injective (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H))
    exact e.injective (congrArg Subtype.val hxy), by
    intro x
    have hz : tensorDerivation dS (e.symm (x : S ⊗[B] S)) = 0 := by
      apply e.injective
      have hd := he (e.symm (x : S ⊗[B] S))
      rw [AlgEquiv.apply_symm_apply] at hd
      rw [← hd, x.property, map_zero]
    obtain ⟨h, hh⟩ := (tensorDerivation_constants dS hC _).mp hz
    exact ⟨h, Subtype.ext ((congrArg e hh).trans (e.apply_symm_apply _))⟩⟩

local notation "g" => pvConstantChartEquiv dB dS hS e he hC

@[simp] theorem pvConstantChartEquiv_coe (h : H) :
    (g h : S ⊗[B] S) = e ((1 : S) ⊗ₜ[k] h) := rfl

/-- Multiplication by actual constants recovers the original differential chart. -/
theorem pvConstantChartEquiv_multiplication (z : S ⊗[k] H) :
    pvConstantMultiplication dB dS hS
      (Algebra.TensorProduct.map (AlgHom.id S S) (g).toAlgHom z) = e z := by
  let M := (pvConstantMultiplication dB dS hS).comp
    (Algebra.TensorProduct.map (AlgHom.id S S) (g).toAlgHom)
  have heq : M = e.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro s h
    change pvConstantMultiplication dB dS hS
      (Algebra.TensorProduct.map (AlgHom.id S S) (g).toAlgHom (s ⊗ₜ[k] h)) = e (s ⊗ₜ[k] h)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, pvConstantMultiplication_tmul]
    change (s ⊗ₜ[B] (1 : S)) * e ((1 : S) ⊗ₜ[k] h) = e (s ⊗ₜ[k] h)
    rw [← show e (s ⊗ₜ[k] (1 : H)) = s ⊗ₜ[B] (1 : S) from e.commutes s,
      ← TypedMaps.algEquiv_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact DFunLike.congr_fun heq z

include he hC in
/-- A differential chart with exact constants provides the genuine PV
constant-multiplication isomorphism. -/
theorem pvConstantMultiplication_bijective_of_chart :
    Function.Bijective (pvConstantMultiplication dB dS hS) := by
  let a := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) g
  have h : (fun z => pvConstantMultiplication dB dS hS z) = fun z => e (a.symm z) := by
    funext z
    have hz := pvConstantChartEquiv_multiplication dB dS hS e he hC (a.symm z)
    change pvConstantMultiplication dB dS hS (a (a.symm z)) = e (a.symm z) at hz
    rwa [AlgEquiv.apply_symm_apply] at hz
  change Function.Bijective (fun z => pvConstantMultiplication dB dS hS z)
  rw [h]
  exact e.bijective.comp a.symm.bijective

end DifferentialChart

section DifferentialTorsor

variable {k B S H : Type*} [CommRing k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]
  (X : WideE.AffineHopfTorsor k B S H)
  (dB : Derivation k B B) (dS : Derivation k S S)
  (hS : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
  (hX : ∀ s, tensorDerivation dS (X.coaction s) = X.coaction (dS s))

include hX in
/-- A differential coaction gives a differential multiplication chart. -/
theorem affineTorsorChart_differential (z : S ⊗[k] H) :
    relativeTensorDerivation dB dS hS (X.chart z) = X.chart (tensorDerivation dS z) := by
  have hInv (x : S ⊗[B] S) :
      tensorDerivation dS (X.chart.symm x) = X.chart.symm (relativeTensorDerivation dB dS hS x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [TypedMaps.algEquiv_zero, map_zero]
    | add u v hu hv => simp only [TypedMaps.algEquiv_add, map_add, hu, hv]
    | tmul s t =>
      rw [X.chart_symm_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hX, tensorDerivation_tmul,
        relativeTensorDerivation_tmul, TypedMaps.algEquiv_add, X.chart_symm_apply, X.chart_symm_apply]
      ring
  apply X.chart.symm.injective
  rw [AlgEquiv.symm_apply_apply, ← hInv, AlgEquiv.symm_apply_apply]

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  (dA : Derivation k A A) (hA : ∀ b, dA (algebraMap B A b) = algebraMap B A (dB b))

local notation "P" => A ⊗[B] S

/-- The derivation on the new total algebra is the relative Leibniz derivation. -/
def pvBaseChangeDerivation : Derivation k P P :=
  mixedRelativeTensorDerivation dB dA dS hA hS

local notation "dP" => pvBaseChangeDerivation dB dS hS dA hA

theorem pvBaseChangeDerivation_algebraMap (a : A) :
    dP (algebraMap A P a) = algebraMap A P (dA a) := by
  change mixedRelativeTensorDerivation dB dA dS hA hS (a ⊗ₜ[B] (1 : S)) = dA a ⊗ₜ[B] (1 : S)
  rw [mixedRelativeTensorDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]

include hX in
/-- The base-changed torsor retains the differential action of the same group. -/
theorem affineTorsorBaseChange_coaction_differential (z : P) :
    tensorDerivation dP ((X.baseChange (A := A)).coaction z) =
      (X.baseChange (A := A)).coaction (dP z) := by
  let b := fiberMixedAssoc (k := k) (B := B) (A := A) (R := S) (H := H)
  have hRegroup (a : A) (x : S ⊗[k] H) :
      tensorDerivation dP (b.symm (a ⊗ₜ[B] x)) =
        b.symm (dA a ⊗ₜ[B] x) + b.symm (a ⊗ₜ[B] tensorDerivation dS x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, TypedMaps.algEquiv_zero, map_zero, add_zero]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, TypedMaps.algEquiv_add, map_add, hx, hy]
      abel
    | tmul s h =>
      change tensorDerivation dP ((a ⊗ₜ[B] s) ⊗ₜ[k] h) =
        (dA a ⊗ₜ[B] s) ⊗ₜ[k] h + b.symm (a ⊗ₜ[B] tensorDerivation dS (s ⊗ₜ[k] h))
      simp only [tensorDerivation_tmul, pvBaseChangeDerivation, mixedRelativeTensorDerivation_tmul,
        TensorProduct.add_tmul]
      rfl
  induction z using TensorProduct.induction_on with
  | zero => simp only [TypedMaps.algHom_zero, map_zero]
  | add x y hx hy => simp only [TypedMaps.algHom_add, map_add, hx, hy]
  | tmul a s =>
    change tensorDerivation dP (b.symm (a ⊗ₜ[B] X.coaction s)) =
      (X.baseChange (A := A)).coaction (mixedRelativeTensorDerivation dB dA dS hA hS (a ⊗ₜ[B] s))
    rw [hRegroup, hX, mixedRelativeTensorDerivation_tmul, TypedMaps.algHom_add,
      WideE.AffineHopfTorsor.baseChange_coaction_tmul, WideE.AffineHopfTorsor.baseChange_coaction_tmul]

end DifferentialTorsor

section GroupComparison

variable {k B S H J : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [CommRing J]
  [Nontrivial S] [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  [HopfAlgebra k H] [HopfAlgebra k J]
  (X : WideE.AffineHopfTorsor k B S H) (Y : WideE.AffineHopfTorsor k B S J)

/-- The coaction of a torsor detects equality of maps out of its group coordinates. -/
theorem affineTorsor_groupMap_ext {D : Type*} [CommRing D] [Algebra k D]
    {a b : H →ₐ[k] D}
    (h : ∀ s, Algebra.TensorProduct.map (AlgHom.id S S) a (X.coaction s) =
      Algebra.TensorProduct.map (AlgHom.id S S) b (X.coaction s)) : a = b := by
  let ma := Algebra.TensorProduct.map (AlgHom.id S S) a
  let mb := Algebra.TensorProduct.map (AlgHom.id S S) b
  have he : ma.comp X.chart.symm.toAlgHom = mb.comp X.chart.symm.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro s t
    change ma (X.chart.symm (s ⊗ₜ[B] t)) = mb (X.chart.symm (s ⊗ₜ[B] t))
    rw [X.chart_symm_apply, TypedMaps.algHom_mul, TypedMaps.algHom_mul]
    change ma (s ⊗ₜ[k] (1 : H)) * ma (X.coaction t) =
      mb (s ⊗ₜ[k] (1 : H)) * mb (X.coaction t)
    rw [show ma (X.coaction t) = mb (X.coaction t) from h t]
    simp only [ma, mb, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  apply AlgHom.ext
  intro h
  apply (Algebra.TensorProduct.includeRight_injective (algebraMap k S).injective :
    Function.Injective (Algebra.TensorProduct.includeRight : D →ₐ[k] S ⊗[k] D))
  have hh := DFunLike.congr_fun he (X.chart ((1 : S) ⊗ₜ[k] h))
  change ma (X.chart.symm (X.chart ((1 : S) ⊗ₜ[k] h))) =
    mb (X.chart.symm (X.chart ((1 : S) ⊗ₜ[k] h))) at hh
  rw [AlgEquiv.symm_apply_apply] at hh
  simpa only [ma, mb, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using hh

omit [Nontrivial S] in
private theorem tensorCounit_eq {D : Type*} [CommRing D] [Bialgebra k D] (z : S ⊗[k] D) :
    Algebra.TensorProduct.map (AlgHom.id S S) (Bialgebra.counitAlgHom k D) z =
      WideE.coactionCounit z ⊗ₜ[k] (1 : k) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [TypedMaps.algHom_zero, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [TypedMaps.algHom_add, TensorProduct.add_tmul, hx, hy]
  | tmul s h =>
    let c := Bialgebra.counitAlgHom k D h
    change s ⊗ₜ[k] c = (s * algebraMap k S c) ⊗ₜ[k] (1 : k)
    have hk : c • (1 : k) = c := by rw [smul_eq_mul, mul_one]
    have hs : c • s = s * algebraMap k S c := by rw [Algebra.smul_def, mul_comm]
    simpa only [hk, hs] using (TensorProduct.smul_tmul (R := k) c s (1 : k)).symm

variable (j : H →ₐ[k] J)
  (hj : ∀ s, Y.coaction s = Algebra.TensorProduct.map (AlgHom.id S S) j (X.coaction s))

include hj in
private theorem affineTorsorGroupMap_counit :
    (Bialgebra.counitAlgHom k J).comp j = Bialgebra.counitAlgHom k H := by
  apply affineTorsor_groupMap_ext X
  intro s
  have hMap : (Algebra.TensorProduct.map (AlgHom.id S S) (Bialgebra.counitAlgHom k J)).comp
      (Algebra.TensorProduct.map (AlgHom.id S S) j) =
        Algebra.TensorProduct.map (AlgHom.id S S) ((Bialgebra.counitAlgHom k J).comp j) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hPoint := hj s
  rw [← hMap, AlgHom.comp_apply, ← hPoint, tensorCounit_eq, tensorCounit_eq, X.counital, Y.counital]

include hj in
private theorem affineTorsorGroupMap_comul :
    (Algebra.TensorProduct.map j j).comp (Bialgebra.comulAlgHom k H) =
      (Bialgebra.comulAlgHom k J).comp j := by
  let h := X.coaction.restrictScalars k
  let g := Y.coaction.restrictScalars k
  let m := Algebra.TensorProduct.map (AlgHom.id k S) j
  let m₂ := Algebra.TensorProduct.map (AlgHom.id k S) (Algebra.TensorProduct.map j j)
  let a := Algebra.TensorProduct.assoc k S H H
  let b := Algebra.TensorProduct.assoc k S J J
  have hRestrict : g = m.comp h := AlgHom.ext hj
  have hMap : (Algebra.TensorProduct.map g (AlgHom.id k J)).comp m =
      (Algebra.TensorProduct.map m j).comp (Algebra.TensorProduct.map h (AlgHom.id k H)) := by
    change (Algebra.TensorProduct.map g (AlgHom.id k J)).comp
        (Algebra.TensorProduct.map (AlgHom.id k S) j) = _
    simp only [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id, hRestrict]
  have hAssoc : b.toAlgHom.comp (Algebra.TensorProduct.map m j) = m₂.comp a.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro z x
    induction z using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, TypedMaps.algHom_zero]
    | add z w hz hw => simp only [TensorProduct.add_tmul, TypedMaps.algHom_add, hz, hw]
    | tmul s y => rfl
  apply affineTorsor_groupMap_ext X
  intro s
  have hs : m (X.coaction s) = Y.coaction s := (DFunLike.congr_fun hRestrict s).symm
  let ΔH := Bialgebra.comulAlgHom k H
  let ΔJ := Bialgebra.comulAlgHom k J
  calc
    _ = m₂ (Algebra.TensorProduct.map (AlgHom.id S S) ΔH (X.coaction s)) := by
      change _ = (m₂.comp (Algebra.TensorProduct.map (AlgHom.id k S) ΔH)) (X.coaction s)
      rw [show m₂ = Algebra.TensorProduct.map (AlgHom.id k S) (Algebra.TensorProduct.map j j)
          from rfl, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
      rfl
    _ = m₂ (a (Algebra.TensorProduct.map h (AlgHom.id k H) (X.coaction s))) :=
      congrArg m₂ (X.coassociative s).symm
    _ = b (Algebra.TensorProduct.map m j
        (Algebra.TensorProduct.map h (AlgHom.id k H) (X.coaction s))) :=
      (DFunLike.congr_fun hAssoc _).symm
    _ = b (Algebra.TensorProduct.map g (AlgHom.id k J) (Y.coaction s)) := by
      have hx := DFunLike.congr_fun hMap (X.coaction s)
      change Algebra.TensorProduct.map g (AlgHom.id k J) (m (X.coaction s)) =
        Algebra.TensorProduct.map m j
          (Algebra.TensorProduct.map h (AlgHom.id k H) (X.coaction s)) at hx
      rw [← hx, hs]
    _ = Algebra.TensorProduct.map (AlgHom.id S S) ΔJ (Y.coaction s) :=
      Y.coassociative s
    _ = _ := by
      change (Algebra.TensorProduct.map (AlgHom.id k S) ΔJ) (Y.coaction s) = _
      rw [← hs]
      change ((Algebra.TensorProduct.map (AlgHom.id k S) ΔJ).comp m) (X.coaction s) = _
      rw [show m = Algebra.TensorProduct.map (AlgHom.id k S) j from rfl,
        ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
      rfl

/-- An equivariant algebra equivalence of the group coordinates of two torsor
charts over the same total algebra respects the bialgebra operations. -/
def affineTorsorGroupEquivOfCoaction (e : H ≃ₐ[k] J)
    (he : ∀ s, Y.coaction s = Algebra.TensorProduct.map (AlgHom.id S S) e.toAlgHom (X.coaction s)) :
    H ≃ₐc[k] J := by
  let c : H ≃ₗc[k] J :=
    { e.toLinearEquiv with
      counit_comp := LinearMap.ext (fun x =>
        DFunLike.congr_fun (affineTorsorGroupMap_counit X Y e.toAlgHom he) x)
      map_comp_comul := LinearMap.ext (fun x =>
        DFunLike.congr_fun (affineTorsorGroupMap_comul X Y e.toAlgHom he) x) }
  exact { c, e.toMulEquiv with }

end GroupComparison

section HopfConstants

variable {k B S H : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H]
  [Nontrivial S] [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]
  (X : WideE.AffineHopfTorsor k B S H)
  (dB : Derivation k B B) (dS : Derivation k S S)
  (hS : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
  (hX : ∀ s, tensorDerivation dS (X.coaction s) = X.coaction (dS s))
  (hC : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s)

local notation "C" => pvConstantAlgebra dB dS hS
local notation "hChart" => affineTorsorChart_differential X dB dS hS hX
local notation "hMul" => pvConstantMultiplication_bijective_of_chart dB dS hS X.chart hChart hC
local notation "g" => pvConstantChartEquiv dB dS hS X.chart hChart hC

/-- The standard PV Hopf structure recovered from a differential torsor. -/
def pvConstantHopfStructureOfTorsor : HopfAlgebra k C :=
  pvConstantHopfAlgebra dB dS hS hMul hC

/-- A differential torsor with exact constants has its given group as the
genuine Hopf algebra of differential constants. -/
def pvConstantHopfEquivOfTorsor :
    letI := pvConstantHopfStructureOfTorsor X dB dS hS hX hC
    H ≃ₐc[k] C := by
  letI := pvConstantHopfStructureOfTorsor X dB dS hS hX hC
  let e := AlgEquiv.ofBijective (pvConstantMultiplication dB dS hS) hMul
  let Y : WideE.AffineHopfTorsor k B S C :=
    { coaction := inverseMultiplicationCoaction e
      coassociative := inverseMultiplicationCoaction_coassoc dB dS hS hMul hC
      counital := candidateCounit_identity dB dS hS hC hMul
      canonical_bijective := relativeCandidateCanonical_bijective e
      faithfullyFlat := X.faithfullyFlat
      group_finiteType := Algebra.FiniteType.of_surjective X.group_finiteType (g).toAlgHom (g).surjective }
  apply affineTorsorGroupEquivOfCoaction X Y g
  intro s
  apply e.injective
  change e (e.symm ((1 : S) ⊗ₜ[B] s)) =
    e (Algebra.TensorProduct.map (AlgHom.id S S) (g).toAlgHom (X.coaction s))
  rw [AlgEquiv.apply_symm_apply]
  change _ = pvConstantMultiplication dB dS hS
    (Algebra.TensorProduct.map (AlgHom.id S S) (g).toAlgHom (X.coaction s))
  rw [pvConstantChartEquiv_multiplication, ← WideE.AffineHopfTorsor.inverseMultiplicationCoaction_chart X]
  exact (X.chart.apply_symm_apply ((1 : S) ⊗ₜ[B] s)).symm

@[simp] theorem pvConstantHopfEquivOfTorsor_coe (h : H) :
    ((pvConstantHopfEquivOfTorsor X dB dS hS hX hC) h : S ⊗[B] S) =
      X.chart ((1 : S) ⊗ₜ[k] h) := rfl

end HopfConstants

section BaseChangeCoordinates

variable {k B A S H : Type*} [Field k] [CommRing B] [CommRing A] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k A] [Algebra k S] [Algebra B A] [Algebra B S]
  [IsScalarTower k B A] [IsScalarTower k B S] [HopfAlgebra k H]
  (X : WideE.AffineHopfTorsor k B S H)

local notation "P" => A ⊗[B] S

/-- The constant coordinate after base change is the tensor extension of its
original class in the relative tensor square. -/
theorem affineTorsorBaseChange_chart_includeRight (h : H) :
    (X.baseChange (A := A)).chart ((1 : P) ⊗ₜ[k] h) =
      (algebraTensorBaseChangeEquiv (k := B) A S S).symm
        ((1 : A) ⊗ₜ[B] X.chart ((1 : S) ⊗ₜ[k] h)) := by
  rw [WideE.AffineHopfTorsor.baseChange_chart]
  rfl

end BaseChangeCoordinates

set_option maxHeartbeats 1200000 in
/-- A differential base change with exact constants has the same PV Hopf
algebra. Its constant classes are the original classes extended by scalars. -/
theorem exists_pvConstantHopfEquiv_baseChange
    {k B A S H : Type*} [Field k] [CommRing B] [CommRing A] [CommRing S] [CommRing H]
    [Algebra k B] [Algebra k A] [Algebra k S] [Algebra B A] [Algebra B S]
    [IsScalarTower k B A] [IsScalarTower k B S] [HopfAlgebra k H] [Nontrivial (A ⊗[B] S)]
    (X : WideE.AffineHopfTorsor k B S H)
    (dB : Derivation k B B) (dS : Derivation k S S) (dA : Derivation k A A)
    (hS : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
    (hA : ∀ b, dA (algebraMap B A b) = algebraMap B A (dB b))
    (hX : ∀ s, tensorDerivation dS (X.coaction s) = X.coaction (dS s))
    (hC : ∀ p : A ⊗[B] S, pvBaseChangeDerivation dB dS hS dA hA p = 0 →
      ∃ c : k, algebraMap k (A ⊗[B] S) c = p) :
    let dP := pvBaseChangeDerivation dB dS hS dA hA
    let hP := pvBaseChangeDerivation_algebraMap dB dS hS dA hA
    ∃ hM : Function.Bijective (pvConstantMultiplication dA dP hP),
      letI := pvConstantHopfAlgebra dA dP hP hM hC
      ∃ e : H ≃ₐc[k] pvConstantAlgebra dA dP hP, ∀ h : H,
        (e h : (A ⊗[B] S) ⊗[A] (A ⊗[B] S)) =
          (algebraTensorBaseChangeEquiv (k := B) A S S).symm
            ((1 : A) ⊗ₜ[B] X.chart ((1 : S) ⊗ₜ[k] h)) := by
  let P := A ⊗[B] S
  let Y : WideE.AffineHopfTorsor k A P H := X.baseChange (A := A)
  let dP : Derivation k P P := pvBaseChangeDerivation dB dS hS dA hA
  have hP : ∀ a, dP (algebraMap A P a) = algebraMap A P (dA a) :=
    pvBaseChangeDerivation_algebraMap dB dS hS dA hA
  have hY : ∀ p : P, tensorDerivation dP (Y.coaction p) = Y.coaction (dP p) :=
    affineTorsorBaseChange_coaction_differential X dB dS hS hX dA hA
  have hD : ∀ z : P ⊗[k] H, relativeTensorDerivation dA dP hP (Y.chart z) =
      Y.chart (tensorDerivation dP z) := affineTorsorChart_differential Y dA dP hP hY
  have hM := pvConstantMultiplication_bijective_of_chart dA dP hP Y.chart hD hC
  refine ⟨hM, ?_⟩
  let e := pvConstantHopfEquivOfTorsor Y dA dP hP hY hC
  refine ⟨e, fun h => ?_⟩
  exact (pvConstantHopfEquivOfTorsor_coe Y dA dP hP hY hC h).trans
    (affineTorsorBaseChange_chart_includeRight (A := A) X h)

end EValuesFactorization
