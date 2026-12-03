import EValuesFactorization.CoverGroupCoordinates

/-! The stage inclusion induces a canonical transition on the torsor coordinates. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 85000

private theorem coverTensor_split {k S H : Type*} [CommRing k] [CommRing S] [CommRing H]
    [Algebra k S] [Algebra k H] (a : S) (h : H) :
    (a ⊗ₜ[k] h) = (a ⊗ₜ[k] (1 : H)) * ((1 : S) ⊗ₜ[k] h) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem coverTorsorChart_coaction
    {k Q S H : Type*} [CommRing k] [CommRing Q] [CommRing S] [CommRing H]
    [Algebra k Q] [Algebra k S] [Algebra Q S] [IsScalarTower k Q S] [HopfAlgebra k H]
    (X : AffineHopfTorsor k Q S H) (x : S) :
    X.chart (X.coaction x) = (1 : S) ⊗ₜ[Q] x := by
  apply X.chart.symm.injective
  rw [AlgEquiv.symm_apply_apply, X.chart_symm_apply,
    show (1 : S) ⊗ₜ[k] (1 : H) = 1 from rfl, one_mul]

set_option maxHeartbeats 1300000 in
/-- Compatibility on the right-hand constants of the torsor charts
determines the exact coaction comparison. -/
theorem coverTorsorCoaction_natural_of_chart
    {k Q S T H J : Type*} [CommRing k] [CommRing Q] [CommRing S] [CommRing T]
    [CommRing H] [CommRing J] [Algebra k Q] [Algebra k S] [Algebra k T]
    [Algebra Q S] [Algebra Q T] [IsScalarTower k Q S] [IsScalarTower k Q T]
    [HopfAlgebra k H] [HopfAlgebra k J]
    (X : AffineHopfTorsor k Q S H) (Y : AffineHopfTorsor k Q T J)
    (f : S →ₐ[Q] T) (j : H →ₐc[k] J)
    (hChart : ∀ a : H, Algebra.TensorProduct.map f f (X.chart ((1 : S) ⊗ₜ[k] a)) =
      Y.chart ((1 : T) ⊗ₜ[k] j a)) :
    ∀ x, Y.coaction (f x) =
      Algebra.TensorProduct.map (f.restrictScalars k) (j : H →ₐ[k] J) (X.coaction x) := by
  let F : (S ⊗[Q] S) →ₐ[Q] (T ⊗[Q] T) := Algebra.TensorProduct.map f f
  let G : (S ⊗[k] H) →ₐ[k] (T ⊗[k] J) :=
    Algebra.TensorProduct.map (f.restrictScalars k) (j : H →ₐ[k] J)
  let lhs : (S ⊗[k] H) →ₐ[k] (T ⊗[Q] T) :=
    (F.restrictScalars k).comp (X.chart.restrictScalars k).toAlgHom
  let rhs : (S ⊗[k] H) →ₐ[k] (T ⊗[Q] T) :=
    (Y.chart.restrictScalars k).toAlgHom.comp G
  have hAlg : lhs = rhs := by
    apply Algebra.TensorProduct.ext'
    intro a h
    change F (X.chart (a ⊗ₜ[k] h)) = Y.chart (f a ⊗ₜ[k] j h)
    have hXLeft : X.chart (a ⊗ₜ[k] (1 : H)) = a ⊗ₜ[Q] (1 : S) := X.chart.commutes a
    have hYLeft : Y.chart (f a ⊗ₜ[k] (1 : J)) = f a ⊗ₜ[Q] (1 : T) := Y.chart.commutes (f a)
    calc
      F (X.chart (a ⊗ₜ[k] h)) =
          F (X.chart (a ⊗ₜ[k] (1 : H)) * X.chart ((1 : S) ⊗ₜ[k] h)) :=
        congrArg F ((congrArg X.chart (coverTensor_split (k := k) a h)).trans
          (map_mul X.chart (a ⊗ₜ[k] (1 : H)) ((1 : S) ⊗ₜ[k] h)))
      _ = (f a ⊗ₜ[Q] (1 : T)) * Y.chart ((1 : T) ⊗ₜ[k] j h) := by
        rw [map_mul F, hXLeft]
        change (f a ⊗ₜ[Q] f 1) * F (X.chart ((1 : S) ⊗ₜ[k] h)) = _
        rw [map_one f, hChart h]
      _ = Y.chart (f a ⊗ₜ[k] j h) := by
        rw [← hYLeft]
        exact (map_mul Y.chart (f a ⊗ₜ[k] (1 : J)) ((1 : T) ⊗ₜ[k] j h)).symm.trans
          (congrArg Y.chart (coverTensor_split (k := k) (f a) (j h)).symm)
  intro x
  apply Y.chart.injective
  have h := AlgHom.congr_fun hAlg (X.coaction x)
  change F (X.chart (X.coaction x)) = Y.chart (G (X.coaction x)) at h
  rw [coverTorsorChart_coaction X] at h
  rw [coverTorsorChart_coaction Y]
  exact (by simpa only [F, Algebra.TensorProduct.map_tmul, map_one] using h)

set_option maxHeartbeats 1600000 in
/-- The given differential stage inclusion induces one injective Hopf
transition. Its restriction on each torsor chart is the literal tensor map. -/
theorem exists_coverStageCoordinateTransition
    {k Q S T H J : Type} [Field k] [CommRing Q] [CommRing S] [CommRing T]
    [Nontrivial S] [Nontrivial T] [CommRing H] [CommRing J] [Algebra k Q] [Algebra k S] [Algebra k T]
    [Algebra Q S] [Algebra Q T] [IsScalarTower k Q S] [IsScalarTower k Q T]
    [HopfAlgebra k H] [HopfAlgebra k J]
    (X : AffineHopfTorsor k Q S H) (Y : AffineHopfTorsor k Q T J)
    (dQ : Derivation k Q Q) (dS : Derivation k S S) (dT : Derivation k T T)
    (hS : ∀ x, dS (algebraMap Q S x) = algebraMap Q S (dQ x))
    (hT : ∀ x, dT (algebraMap Q T x) = algebraMap Q T (dQ x))
    (hX : ∀ x, tensorDerivation dS (X.coaction x) = X.coaction (dS x))
    (hY : ∀ x, tensorDerivation dT (Y.coaction x) = Y.coaction (dT x))
    (cT : ∀ x, dT x = 0 → ∃ c : k, algebraMap k T c = x)
    (f : S →ₐ[Q] T) (hf : Function.Injective f) (hDiff : ∀ x, dT (f x) = f (dS x)) :
    ∃ j : H →ₐc[k] J, Function.Injective j ∧
      (∀ a : H, Algebra.TensorProduct.map f f (X.chart ((1 : S) ⊗ₜ[k] a)) =
        Y.chart ((1 : T) ⊗ₜ[k] j a)) ∧
      ∀ x, Y.coaction (f x) =
        Algebra.TensorProduct.map (f.restrictScalars k) (j : H →ₐ[k] J) (X.coaction x) := by
  letI : Module.FaithfullyFlat Q T := Y.faithfullyFlat
  let m : Function.Bijective (pvConstantMultiplication dQ dT hT) :=
    pvConstantMultiplication_bijective_of_chart dQ dT hT Y.chart
      (affineTorsorChart_differential Y dQ dT hT hY) cT
  letI := pvConstantHopfStructureOfTorsor Y dQ dT hT hY cT
  let e := pvConstantHopfEquivOfTorsor Y dQ dT hT hY cT
  obtain ⟨j, hj, hjChart⟩ := exists_coverHopfToPVConstants
    (k := k) (B := Q) (A := S) (V := T) (H := H) X dQ dS dT hS hT hX m cT f hf hDiff
  let t := e.symm.toBialgHom.comp j
  have hChart (a : H) : Algebra.TensorProduct.map f f (X.chart ((1 : S) ⊗ₜ[k] a)) =
      Y.chart ((1 : T) ⊗ₜ[k] t a) := calc
    _ = (j a : T ⊗[Q] T) := (hjChart a).symm
    _ = (e (t a) : T ⊗[Q] T) :=
      congrArg Subtype.val (e.toAlgEquiv.apply_symm_apply (j a)).symm
    _ = _ := pvConstantHopfEquivOfTorsor_coe Y dQ dT hT hY cT (t a)
  exact ⟨t, e.symm.injective.comp hj, hChart, coverTorsorCoaction_natural_of_chart X Y f t hChart⟩

/-- Two comparisons on the same tensor-square chart agree. This lets a
previously marked stage transition be used in the cover square. -/
theorem coverStageCoordinateTransition_eq_of_chart
    {k Q S T H J : Type*} [Field k] [CommRing Q] [CommRing S] [CommRing T] [Nontrivial T]
    [CommRing H] [CommRing J] [Algebra k Q] [Algebra k S] [Algebra k T]
    [Algebra Q S] [Algebra Q T] [IsScalarTower k Q S] [IsScalarTower k Q T]
    [HopfAlgebra k H] [HopfAlgebra k J]
    (X : AffineHopfTorsor k Q S H) (Y : AffineHopfTorsor k Q T J)
    (f : S →ₐ[Q] T) (g j : H →ₐc[k] J)
    (hg : ∀ a : H, Algebra.TensorProduct.map f f (X.chart ((1 : S) ⊗ₜ[k] a)) =
      Y.chart ((1 : T) ⊗ₜ[k] g a))
    (hj : ∀ a : H, Algebra.TensorProduct.map f f (X.chart ((1 : S) ⊗ₜ[k] a)) =
      Y.chart ((1 : T) ⊗ₜ[k] j a)) :
    g = j := by
  apply BialgHom.ext
  intro a
  apply (Algebra.TensorProduct.includeRight_injective (algebraMap k T).injective :
    Function.Injective (Algebra.TensorProduct.includeRight : J →ₐ[k] T ⊗[k] J))
  apply Y.chart.injective
  exact (hg a).symm.trans (hj a)

end EValuesFactorization
