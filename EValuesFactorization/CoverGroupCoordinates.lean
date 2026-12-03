import EValuesFactorization.PVConstantBaseChange
import EValuesFactorization.PVTransition

/-! Maps on the group coordinates of realized differential covers. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct

/-- An equivariant map of torsors transports the group coordinates in their
relative tensor-square charts. -/
theorem coverTorsorChart_natural
    {k B A V H J : Type*} [CommRing k] [CommRing B] [CommRing A] [CommRing V]
    [CommRing H] [CommRing J] [Algebra k B] [Algebra k A] [Algebra k V]
    [Algebra B A] [Algebra B V] [IsScalarTower k B A] [IsScalarTower k B V]
    [HopfAlgebra k H] [HopfAlgebra k J]
    (X : WideE.AffineHopfTorsor k B A H) (Y : WideE.AffineHopfTorsor k B V J)
    (f : A →ₐ[B] V) (j : H →ₐc[k] J)
    (hf : ∀ a, Y.coaction (f a) =
      Algebra.TensorProduct.map (f.restrictScalars k) (j : H →ₐ[k] J) (X.coaction a))
    (h : H) :
    Algebra.TensorProduct.map f f (X.chart ((1 : A) ⊗ₜ[k] h)) =
      Y.chart ((1 : V) ⊗ₜ[k] j h) := by
  let g := Algebra.TensorProduct.map (f.restrictScalars k) (j : H →ₐ[k] J)
  have hNatural (x : A ⊗[B] A) :
      Y.chart.symm (Algebra.TensorProduct.map f f x) = g (X.chart.symm x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
        rw [Algebra.TensorProduct.map_tmul, Y.chart_symm_apply, X.chart_symm_apply, hf, map_mul]
        congr 1
        change (f a) ⊗ₜ[k] (1 : J) = g (a ⊗ₜ[k] (1 : H))
        dsimp only [g]
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.restrictScalars_apply]
  apply Y.chart.symm.injective
  rw [hNatural, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  dsimp only [g]
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- The coordinate comparison of a differential cover embedding is induced by
the actual map on the relative tensor square. -/
theorem exists_coverHopfToPVConstants
    {k B A V H : Type} [Field k] [CommRing B] [CommRing A] [CommRing V] [CommRing H]
    [Nontrivial A] [Nontrivial V] [Algebra k B] [Algebra k A] [Algebra k V]
    [Algebra B A] [Algebra B V] [IsScalarTower k B A] [IsScalarTower k B V]
    [HopfAlgebra k H] [Module.FaithfullyFlat B V]
    (X : WideE.AffineHopfTorsor k B A H) (δ : Derivation k B B)
    (D : Derivation k A A) (d : Derivation k V V)
    (hD : ∀ b, D (algebraMap B A b) = algebraMap B A (δ b))
    (hd : ∀ b, d (algebraMap B V b) = algebraMap B V (δ b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (mV : Function.Bijective (pvConstantMultiplication δ d hd))
    (cV : ∀ v, d v = 0 → ∃ c : k, algebraMap k V c = v)
    (f : A →ₐ[B] V) (hf : Function.Injective f) (hF : ∀ a, d (f a) = f (D a)) :
    letI := pvConstantHopfAlgebra δ d hd mV cV
    ∃ j : H →ₐc[k] pvConstantAlgebra δ d hd, Function.Injective j ∧
      ∀ h : H, (j h : V ⊗[B] V) = Algebra.TensorProduct.map f f (X.chart ((1 : A) ⊗ₜ[k] h)) := by
  letI : Module.FaithfullyFlat B A := X.faithfullyFlat
  letI := pvConstantHopfAlgebra δ d hd mV cV
  have hC (a : A) (ha : D a = 0) : ∃ c : k, algebraMap k A c = a := by
    obtain ⟨c, hc⟩ := cV (f a) (by rw [hF, ha, map_zero])
    exact ⟨c, hf (((f.restrictScalars k).commutes c).trans hc)⟩
  let mA := pvConstantMultiplication_bijective_of_chart δ D hD X.chart
    (affineTorsorChart_differential X δ D hD hX) hC
  letI := pvConstantHopfStructureOfTorsor X δ D hD hX hC
  let eA := pvConstantHopfEquivOfTorsor X δ D hD hX hC
  let g := pvConstantBialgMap δ D d hD hd f hF mA mV hC cV
  have hg := pvConstantBialgMap_injective δ D d hD hd f hF mA mV hC cV hf
  refine ⟨g.comp eA.toBialgHom, hg.comp eA.injective, fun a => ?_⟩
  change (pvConstantMap δ D d hD hd f hF (eA a) : V ⊗[B] V) = _
  rw [pvConstantMap_coe, pvConstantHopfEquivOfTorsor_coe]

/-- If the lower and upper torsor evaluations commute, their ambient PV
coordinate embeddings commute over the lower group coordinates. -/
theorem coverHopfToPVConstants_over
    {k B A U V H J : Type*} [Field k] [CommRing B] [CommRing A] [CommRing U]
    [CommRing V] [CommRing H] [CommRing J] [Algebra k B] [Algebra k A]
    [Algebra k U] [Algebra k V] [Algebra B A] [Algebra B U] [Algebra B V]
    [IsScalarTower k B A] [IsScalarTower k B U] [IsScalarTower k B V]
    [HopfAlgebra k H] [HopfAlgebra k J]
    (X : WideE.AffineHopfTorsor k B A H) (Y : WideE.AffineHopfTorsor k B U J)
    (f : A →ₐ[B] U) (j : H →ₐc[k] J)
    (hf : ∀ a, Y.coaction (f a) =
      Algebra.TensorProduct.map (f.restrictScalars k) (j : H →ₐ[k] J) (X.coaction a))
    (g : U →ₐ[B] V) (dB : Derivation k B B) (dV : Derivation k V V)
    (hd : ∀ b, dV (algebraMap B V b) = algebraMap B V (dB b))
    (u : H → pvConstantAlgebra dB dV hd) (v : J → pvConstantAlgebra dB dV hd)
    (hu : ∀ h : H, (u h : V ⊗[B] V) =
      Algebra.TensorProduct.map (g.comp f) (g.comp f) (X.chart ((1 : A) ⊗ₜ[k] h)))
    (hv : ∀ a : J, (v a : V ⊗[B] V) =
      Algebra.TensorProduct.map g g (Y.chart ((1 : U) ⊗ₜ[k] a))) :
    ∀ h, u h = v (j h) := by
  intro h
  apply Subtype.ext
  rw [hu, hv, ← coverTorsorChart_natural X Y f j hf h]
  have hMap : Algebra.TensorProduct.map (g.comp f) (g.comp f) =
      (Algebra.TensorProduct.map g g).comp (Algebra.TensorProduct.map f f) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply]
  rw [hMap, AlgHom.comp_apply]

end

end EValuesFactorization
