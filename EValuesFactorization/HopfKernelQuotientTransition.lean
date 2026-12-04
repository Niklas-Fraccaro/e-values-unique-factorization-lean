import EValuesFactorization.HopfKernelMap

/-! Quotienting the ambient and base Hopf algebras by a common preliminary
fiber can preserve the original identity fiber. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k Q H S J : Type u} [Field k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing H] [HopfAlgebra k H]
  [CommRing S] [HopfAlgebra k S] [CommRing J] [HopfAlgebra k J]

/-- In a quotient square, the map of identity fibers is bijective when the
ambient quotient kills only elements of the original identity-fiber ideal. -/
theorem hopfKernelMap_bijective_of_surjective_quotients
    (q : Q →ₐc[k] H) (q' : S →ₐc[k] J) (i : H →ₐc[k] J) (r : Q →ₐc[k] S)
    (hSquare : i.comp q = q'.comp r) (hi : Surjective i) (hr : Surjective r)
    (hKer : RingHom.ker (i : H →ₐ[k] J).toRingHom ≤ hopfKernelIdeal q) :
    letI := (hopfKernelIdeal_isHopf q).quotientHopf
    letI := (hopfKernelIdeal_isHopf q').quotientHopf
    Bijective (hopfKernelMap q q' i r hSquare) := by
  letI := (hopfKernelIdeal_isHopf q).quotientHopf
  letI := (hopfKernelIdeal_isHopf q').quotientHopf
  let εQ := (Bialgebra.counitAlgHom k Q).toRingHom
  let εS := (Bialgebra.counitAlgHom k S).toRingHom
  let r₀ := (r : Q →ₐ[k] S).toRingHom
  let i₀ := (i : H →ₐ[k] J).toRingHom
  have hAug : (RingHom.ker εS).comap r₀ = RingHom.ker εQ := by
    ext x
    change Coalgebra.counit (R := k) (r x) = 0 ↔ Coalgebra.counit (R := k) x = 0
    rw [CoalgHomClass.counit_comp_apply (R := k) r x]
  have hMap : (hopfKernelIdeal q).map i₀ = hopfKernelIdeal q' := by
    have hRing := congrArg (fun f : Q →ₐc[k] J => (f : Q →ₐ[k] J).toRingHom) hSquare
    change i₀.comp (q : Q →ₐ[k] H).toRingHom = (q' : S →ₐ[k] J).toRingHom.comp r₀ at hRing
    change ((RingHom.ker εQ).map (q : Q →ₐ[k] H).toRingHom).map i₀ =
      (RingHom.ker εS).map (q' : S →ₐ[k] J).toRingHom
    rw [Ideal.map_map, hRing, ← Ideal.map_map, ← hAug, Ideal.map_comap_of_surjective r₀ hr]
  refine ⟨(hopfKernelMap_injective_iff q q' i r hSquare).mpr ?_, ?_⟩
  · rw [← hMap, Ideal.comap_map_of_surjective i₀ hi]
    exact sup_eq_left.mpr hKer
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal q') y
    obtain ⟨z, rfl⟩ := hi x
    exact ⟨Ideal.Quotient.mkₐ k (hopfKernelIdeal q) z, rfl⟩

/-- Restricting both groups to the identity fibers of compatible character
maps retains exactly the kernel of the original quotient. -/
theorem hopfKernelMap_bijective_after_characterFiber
    {T : Type u} [CommRing T] [HopfAlgebra k T]
    (q : Q →ₐc[k] H) (c : T →ₐc[k] Q) (b : T →ₐc[k] H) (h : q.comp c = b) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    let πQ := (hopfKernelIdeal_isHopf c).quotientBialgHom
    let πH := (hopfKernelIdeal_isHopf b).quotientBialgHom
    ∀ (r : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (H ⧸ hopfKernelIdeal b)) (hr : πH.comp q = r.comp πQ),
      letI := (hopfKernelIdeal_isHopf q).quotientHopf
      letI := (hopfKernelIdeal_isHopf r).quotientHopf
      Bijective (hopfKernelMap q r πH πQ hr) := by
  letI := (hopfKernelIdeal_isHopf c).quotientHopf
  letI := (hopfKernelIdeal_isHopf b).quotientHopf
  let πQ := (hopfKernelIdeal_isHopf c).quotientBialgHom
  let πH := (hopfKernelIdeal_isHopf b).quotientBialgHom
  change ∀ (r : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (H ⧸ hopfKernelIdeal b)) (hr : πH.comp q = r.comp πQ),
    letI := (hopfKernelIdeal_isHopf q).quotientHopf
    letI := (hopfKernelIdeal_isHopf r).quotientHopf
    Bijective (hopfKernelMap q r πH πQ hr)
  intro r hr
  refine hopfKernelMap_bijective_of_surjective_quotients q r πH πQ hr
    (Ideal.Quotient.mkₐ_surjective k _) (Ideal.Quotient.mkₐ_surjective k _) ?_
  change RingHom.ker (Ideal.Quotient.mk (hopfKernelIdeal b)) ≤ hopfKernelIdeal q
  rw [Ideal.mk_ker]
  have he : (BialgHom.id k H).comp b = q.comp c := h.symm
  have hIncl := hopfKernelIdeal_map_le b q (BialgHom.id k H) c he
  change (hopfKernelIdeal b).map (RingHom.id H) ≤ hopfKernelIdeal q at hIncl
  rwa [Ideal.map_id] at hIncl

end

end EValuesFactorization
