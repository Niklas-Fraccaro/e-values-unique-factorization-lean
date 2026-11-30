import WideE.GaloisKernelReduction

/-! Translation by a section gives the kernel tensor factor in Proposition 5. -/

namespace EValuesFactorization

open scoped TensorProduct
open WideE

noncomputable section

section Postcomposition

variable {k H U V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing U] [CommRing V] [Algebra k U] [Algebra k V]

private def tensorHopfPointPostcompose (f : U →ₐ[k] V) :
    letI := hopfPointGroup (k := k) (H := H) (A := U)
    letI := hopfPointGroup (k := k) (H := H) (A := V)
    (H →ₐ[k] U) →* (H →ₐ[k] V) := by
  letI : Group (H →ₐ[k] U) := hopfPointGroup
  letI : Group (H →ₐ[k] V) := hopfPointGroup
  exact
    { toFun := fun p => f.comp p
      map_one' := hopfPointOne_postcompose f
      map_mul' := hopfPointMul_postcompose f }

end Postcomposition

section TensorExt

variable {R B S : Type*} [CommRing R] [CommRing B] [CommRing S]
  [Algebra R B] [Algebra R S]

private theorem tensorEnd_eq_id (f : (B ⊗[R] S) →ₐ[B] B ⊗[R] S)
    (h : ∀ x : S, f ((1 : B) ⊗ₜ[R] x) = (1 : B) ⊗ₜ[R] x) :
    f = AlgHom.id B (B ⊗[R] S) :=
  Algebra.TensorProduct.ext (AlgHom.ext fun b => f.commutes b) (AlgHom.ext h)

end TensorExt

section Split

variable {k Q H B : Type*} [CommRing k] [CommRing Q] [CommRing H] [CommRing B]
  [HopfAlgebra k Q] [HopfAlgebra k H] [Algebra k B]

/-- The pullback of an affine group along a map to its quotient is the product of
the base with the kernel whenever the map lifts to the group. -/
def splitHopfTensor (j : Q →ₐc[k] H) (s : H →ₐ[k] B) :
    letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := (s.comp (j : Q →ₐ[k] H)).toRingHom.toAlgebra
    (B ⊗[Q] H) ≃ₐ[B] B ⊗[k] (H ⧸ hopfKernelIdeal j) := by
  let j₀ : Q →ₐ[k] H := j
  letI : Algebra Q H := j₀.toRingHom.toAlgebra
  letI : Algebra Q B := (s.comp j₀).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom j₀
  letI : IsScalarTower k Q B := IsScalarTower.of_algHom (s.comp j₀)
  let K := H ⧸ hopfKernelIdeal j
  let F := B ⊗[Q] H
  let P := B ⊗[k] K
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  let π := (hopfKernelIdeal_isHopf j).quotientBialgHom
  let π₀ : H →ₐ[k] K := π
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let u : H →ₐ[k] F :=
    (Algebra.TensorProduct.includeRight : H →ₐ[Q] F).restrictScalars k
  let w : K →ₐ[k] P := Algebra.TensorProduct.includeRight
  let tF := (IsScalarTower.toAlgHom k B F).comp s
  let tP := (IsScalarTower.toAlgHom k B P).comp s
  letI := hopfPointGroup (k := k) (H := H) (A := F)
  letI := hopfPointGroup (k := k) (H := Q) (A := F)
  letI := hopfPointGroup (k := k) (H := H) (A := P)
  letI := hopfPointGroup (k := k) (H := Q) (A := P)
  let pF := hopfPointPrecompose (A := F) j
  let pP := hopfPointPrecompose (A := P) j
  have hu : pF u = pF tF := by
    apply AlgHom.ext
    intro q
    change (1 : B) ⊗ₜ[Q] j₀ q = s (j₀ q) ⊗ₜ[Q] (1 : H)
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul q (1 : B) (1 : H)).symm
  have hKernel : pF (u * tF⁻¹) = 1 := by rw [map_mul, map_inv, hu, mul_inv_cancel]
  have hvExists := exists_hopfPoint_in_kernel_of_trivial_image j π hπ
    (show RingHom.ker π₀.toRingHom = hopfKernelIdeal j from Ideal.mk_ker)
    (u * tF⁻¹) hKernel
  let v := hvExists.choose
  have hv : v.comp π₀ = u * tF⁻¹ := hvExists.choose_spec
  have hw : pP (w.comp π₀) = 1 :=
    (congrArg (fun a => w.comp a) (hopfKernel_mk_precompose j)).trans
      (hopfPointOne_postcompose w)
  let x : H →ₐ[k] P := w.comp π₀ * tP
  have hx : pP x = pP tP := by
    change pP (w.comp π₀ * tP) = pP tP
    rw [map_mul, hw, one_mul]
  let xQ : H →ₐ[Q] P :=
    { x.toRingHom with
      commutes' := fun q => (DFunLike.congr_fun hx q).trans
        (IsScalarTower.algebraMap_apply Q B P q).symm }
  let f : F →ₐ[B] P :=
    Algebra.TensorProduct.lift (Algebra.ofId B P) xQ (fun _ _ => Commute.all _ _)
  let g : P →ₐ[B] F :=
    Algebra.TensorProduct.lift (Algebra.ofId B F) v (fun _ _ => Commute.all _ _)
  let fPost := tensorHopfPointPostcompose (H := H) (f.restrictScalars k)
  let gPost := tensorHopfPointPostcompose (H := H) (g.restrictScalars k)
  have hfu : fPost u = x := AlgHom.ext fun a => by
    change f ((1 : B) ⊗ₜ[Q] a) = x a
    rw [show f ((1 : B) ⊗ₜ[Q] a) = algebraMap B P 1 * x a from rfl, map_one, one_mul]
  have hgw : (g.restrictScalars k).comp w = v := AlgHom.ext fun a => by
    change g ((1 : B) ⊗ₜ[k] a) = v a
    rw [show g ((1 : B) ⊗ₜ[k] a) = algebraMap B F 1 * v a from rfl, map_one, one_mul]
  have hfScalar : fPost tF = tP := AlgHom.ext fun a => f.commutes (s a)
  have hgScalar : gPost tP = tF := AlgHom.ext fun a => g.commutes (s a)
  have hLeft : gPost (fPost u) = u := by
    rw [hfu]
    change gPost (w.comp π₀ * tP) = u
    rw [map_mul, hgScalar, show gPost (w.comp π₀) = v.comp π₀ from
      congrArg (fun a => a.comp π₀) hgw, hv]
    exact inv_mul_cancel_right u tF
  have hfKernel : fPost (v.comp π₀) = w.comp π₀ := by
    rw [hv, map_mul, map_inv, hfu, hfScalar]
    change (w.comp π₀ * tP) * tP⁻¹ = w.comp π₀
    exact mul_inv_cancel_right (w.comp π₀) tP
  have hfv : (f.restrictScalars k).comp v = w := by
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := hπ z
    exact DFunLike.congr_fun hfKernel a
  have hRight : (f.restrictScalars k).comp ((g.restrictScalars k).comp w) = w := by
    rw [hgw]
    exact hfv
  exact AlgEquiv.ofAlgHom f g
    (tensorEnd_eq_id (f.comp g) fun z => DFunLike.congr_fun hRight z)
    (tensorEnd_eq_id (g.comp f) fun a => DFunLike.congr_fun hLeft a)

/-- On the right coordinate algebra the chart is multiplication of the kernel
point by the section point. -/
theorem splitHopfTensor_apply_tmul (j : Q →ₐc[k] H) (s : H →ₐ[k] B) (b : B) (h : H) :
    letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := (s.comp (j : Q →ₐ[k] H)).toRingHom.toAlgebra
    let K := H ⧸ hopfKernelIdeal j
    let P := B ⊗[k] K
    let w : K →ₐ[k] P := Algebra.TensorProduct.includeRight
    let t := (IsScalarTower.toAlgHom k B P).comp s
    splitHopfTensor j s (b ⊗ₜ[Q] h) =
      algebraMap B P b * hopfPointMul (w.comp (Ideal.Quotient.mkₐ k (hopfKernelIdeal j))) t h :=
  rfl

/-- A section of the group quotient itself gives a tensor decomposition of the
total group's coordinate algebra over the quotient coordinates. -/
def splitHopfTensorOfRetraction (j : Q →ₐc[k] H) (s : H →ₐ[k] Q)
    (hs : s.comp (j : Q →ₐ[k] H) = AlgHom.id k Q) :
    letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
    H ≃ₐ[Q] Q ⊗[k] (H ⧸ hopfKernelIdeal j) := by
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  have e := splitHopfTensor j s
  rw [hs] at e
  exact (Algebra.TensorProduct.lid Q H).symm.trans e

/-- The charts of compatible sections agree on the original right coordinates
under the induced map of kernel coordinates. -/
theorem splitHopfTensor_natural_on_stage
    {Q' H' : Type*} [CommRing Q'] [CommRing H'] [HopfAlgebra k Q'] [HopfAlgebra k H']
    (j : Q →ₐc[k] H) (s : H →ₐ[k] B) (j' : Q' →ₐc[k] H') (s' : H' →ₐ[k] B)
    (a : H →ₐc[k] H') (κ : (H ⧸ hopfKernelIdeal j) →ₐ[k] (H' ⧸ hopfKernelIdeal j'))
    (hκ : κ.comp (Ideal.Quotient.mkₐ k (hopfKernelIdeal j)) =
      (Ideal.Quotient.mkₐ k (hopfKernelIdeal j')).comp (a : H →ₐ[k] H'))
    (hs : s'.comp (a : H →ₐ[k] H') = s) (h : H) :
    letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : Algebra Q B := (s.comp (j : Q →ₐ[k] H)).toRingHom.toAlgebra
    letI : Algebra Q' H' := (j' : Q' →ₐ[k] H').toRingHom.toAlgebra
    letI : Algebra Q' B := (s'.comp (j' : Q' →ₐ[k] H')).toRingHom.toAlgebra
    Algebra.TensorProduct.map (AlgHom.id B B) κ (splitHopfTensor j s ((1 : B) ⊗ₜ[Q] h)) =
      splitHopfTensor j' s' ((1 : B) ⊗ₜ[Q'] (a h)) := by
  letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : Algebra Q B := (s.comp (j : Q →ₐ[k] H)).toRingHom.toAlgebra
  letI : Algebra Q' H' := (j' : Q' →ₐ[k] H').toRingHom.toAlgebra
  letI : Algebra Q' B := (s'.comp (j' : Q' →ₐ[k] H')).toRingHom.toAlgebra
  let K := H ⧸ hopfKernelIdeal j
  let K' := H' ⧸ hopfKernelIdeal j'
  let P := B ⊗[k] K
  let P' := B ⊗[k] K'
  let π : H →ₐ[k] K := Ideal.Quotient.mkₐ k (hopfKernelIdeal j)
  let π' : H' →ₐ[k] K' := Ideal.Quotient.mkₐ k (hopfKernelIdeal j')
  let w : K →ₐ[k] P := Algebra.TensorProduct.includeRight
  let w' : K' →ₐ[k] P' := Algebra.TensorProduct.includeRight
  let t := (IsScalarTower.toAlgHom k B P).comp s
  let t' := (IsScalarTower.toAlgHom k B P').comp s'
  let a₀ : H →ₐ[k] H' := a
  let f : P →ₐ[B] P' := Algebra.TensorProduct.map (AlgHom.id B B) κ
  let f₀ := f.restrictScalars k
  have hw : f₀.comp w = w'.comp κ := AlgHom.ext fun x =>
    Algebra.TensorProduct.map_tmul (AlgHom.id B B) κ 1 x
  have hwπ : f₀.comp (w.comp π) = (w'.comp π').comp a₀ := calc
    _ = (f₀.comp w).comp π := rfl
    _ = w'.comp (κ.comp π) := congrArg (fun g => g.comp π) hw
    _ = _ := congrArg (fun g => w'.comp g) hκ
  have ht : f₀.comp t = t'.comp a₀ := by
    apply AlgHom.ext
    intro x
    change f (algebraMap B P (s x)) = algebraMap B P' (s' (a₀ x))
    rw [f.commutes, show s' (a₀ x) = s x from DFunLike.congr_fun hs x]
  have hm : f₀.comp (hopfPointMul (w.comp π) t) = (hopfPointMul (w'.comp π') t').comp a₀ := by
    rw [hopfPointMul_postcompose, hwπ, ht]
    letI := hopfPointGroup (k := k) (H := H) (A := P')
    letI := hopfPointGroup (k := k) (H := H') (A := P')
    exact (map_mul (hopfPointPrecompose (A := P') a) (w'.comp π') t').symm
  change f (splitHopfTensor j s ((1 : B) ⊗ₜ[Q] h)) =
    splitHopfTensor j' s' ((1 : B) ⊗ₜ[Q'] a h)
  rw [splitHopfTensor_apply_tmul, splitHopfTensor_apply_tmul, map_one, one_mul, map_one, one_mul]
  exact DFunLike.congr_fun hm h

section Transition

variable {Q' H' : Type*} [CommRing Q'] [CommRing H'] [HopfAlgebra k Q'] [HopfAlgebra k H']
  (j : Q →ₐc[k] H) (j' : Q' →ₐc[k] H')
  (a : H →ₐc[k] H') (b : Q →ₐc[k] Q')
  (hab : (a : H →ₐ[k] H').comp (j : Q →ₐ[k] H) = (j' : Q' →ₐ[k] H').comp (b : Q →ₐ[k] Q'))

/-- Commuting transition maps of group quotients induce a map on identity fibers. -/
def hopfKernelTransition : (H ⧸ hopfKernelIdeal j) →ₐ[k] (H' ⧸ hopfKernelIdeal j') :=
  Ideal.quotientMapₐ (hopfKernelIdeal j') (a : H →ₐ[k] H') (by
    change Ideal.map (j : Q →ₐ[k] H).toRingHom _ ≤ _
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change a (j q) ∈ hopfKernelIdeal j'
    rw [show a (j q) = j' (b q) from DFunLike.congr_fun hab q]
    apply Ideal.mem_map_of_mem (j' : Q' →ₐ[k] H').toRingHom
    change Bialgebra.counitAlgHom k Q' (b q) = 0
    exact (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp b) q).trans hq)

theorem hopfKernelTransition_comp :
    (hopfKernelTransition j j' a b hab).comp (Ideal.Quotient.mkₐ k (hopfKernelIdeal j)) =
      (Ideal.Quotient.mkₐ k (hopfKernelIdeal j')).comp (a : H →ₐ[k] H') :=
  AlgHom.ext fun _ => rfl

end Transition

end Split

end

end EValuesFactorization
