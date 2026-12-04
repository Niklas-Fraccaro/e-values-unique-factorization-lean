import EValuesFactorization.HopfKernelQuotientTransition

/-! Dominant transitions of reductive quotients remain compatible after
restricting the original groups and their quotients to the character fibers. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k T T' Q Q' H H' : Type u} [Field k]
  [CommRing T] [HopfAlgebra k T] [CommRing T'] [HopfAlgebra k T']
  [CommRing Q] [HopfAlgebra k Q] [CommRing Q'] [HopfAlgebra k Q']
  [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

set_option maxHeartbeats 1700000 in
/-- The literal character fibers of an original quotient square still have
an injective quotient transition and an injective kernel transition. -/
theorem exists_dominantCharacterFiberQuotientTransition
    (q : Q →ₐc[k] H) (q' : Q' →ₐc[k] H') (hq' : Injective q')
    (b : T →ₐc[k] H) (b' : T' →ₐc[k] H')
    (c : T →ₐc[k] Q) (c' : T' →ₐc[k] Q') (hc : q.comp c = b) (hc' : q'.comp c' = b')
    (v : H →ₐc[k] H') (r : Q →ₐc[k] Q') (d : T →ₐc[k] T')
    (hQ : v.comp q = q'.comp r) (hB : v.comp b = b'.comp d)
    (hOld : letI := (hopfKernelIdeal_isHopf q).quotientHopf
      letI := (hopfKernelIdeal_isHopf q').quotientHopf
      Injective (hopfKernelMap q q' v r hQ)) :
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    letI := (hopfKernelIdeal_isHopf b').quotientHopf
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    letI := (hopfKernelIdeal_isHopf c').quotientHopf
    let i := hopfKernelMap b b' v d hB
    ∀ (p : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (H ⧸ hopfKernelIdeal b))
      (p' : (Q' ⧸ hopfKernelIdeal c') →ₐc[k] (H' ⧸ hopfKernelIdeal b')),
      p.comp (hopfKernelIdeal_isHopf c).quotientBialgHom =
        (hopfKernelIdeal_isHopf b).quotientBialgHom.comp q →
      p'.comp (hopfKernelIdeal_isHopf c').quotientBialgHom =
        (hopfKernelIdeal_isHopf b').quotientBialgHom.comp q' →
      Injective p → Injective i →
      ∃ (s : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (Q' ⧸ hopfKernelIdeal c'))
        (hs : i.comp p = p'.comp s),
        Injective s ∧
        s.comp (hopfKernelIdeal_isHopf c).quotientBialgHom =
          (hopfKernelIdeal_isHopf c').quotientBialgHom.comp r ∧
        letI := (hopfKernelIdeal_isHopf p).quotientHopf
        letI := (hopfKernelIdeal_isHopf p').quotientHopf
        Injective (hopfKernelMap p p' i s hs) := by
  letI := (hopfKernelIdeal_isHopf b).quotientHopf
  letI := (hopfKernelIdeal_isHopf b').quotientHopf
  letI := (hopfKernelIdeal_isHopf c).quotientHopf
  letI := (hopfKernelIdeal_isHopf c').quotientHopf
  let i := hopfKernelMap b b' v d hB
  change ∀ (p : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (H ⧸ hopfKernelIdeal b))
    (p' : (Q' ⧸ hopfKernelIdeal c') →ₐc[k] (H' ⧸ hopfKernelIdeal b')),
    p.comp (hopfKernelIdeal_isHopf c).quotientBialgHom =
      (hopfKernelIdeal_isHopf b).quotientBialgHom.comp q →
    p'.comp (hopfKernelIdeal_isHopf c').quotientBialgHom =
      (hopfKernelIdeal_isHopf b').quotientBialgHom.comp q' →
    Injective p → Injective i →
    ∃ (s : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (Q' ⧸ hopfKernelIdeal c'))
      (hs : i.comp p = p'.comp s),
      Injective s ∧
      s.comp (hopfKernelIdeal_isHopf c).quotientBialgHom =
        (hopfKernelIdeal_isHopf c').quotientBialgHom.comp r ∧
      letI := (hopfKernelIdeal_isHopf p).quotientHopf
      letI := (hopfKernelIdeal_isHopf p').quotientHopf
      Injective (hopfKernelMap p p' i s hs)
  intro p p' hp hp' hInjP hInjI
  have hC : r.comp c = c'.comp d := by
    have h : q'.comp (r.comp c) = q'.comp (c'.comp d) := by
      rw [← BialgHom.comp_assoc q' r c, ← hQ, BialgHom.comp_assoc v q c, hc, hB,
        ← BialgHom.comp_assoc q' c' d, hc']
    exact BialgHom.ext fun x => hq' (DFunLike.congr_fun h x)
  let s := hopfKernelMap c c' r d hC
  have hs : i.comp p = p'.comp s := by
    apply BialgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal c) x
    have h₁ := DFunLike.congr_fun hp y
    have h₂ := DFunLike.congr_fun hp' (r y)
    change i (p (Ideal.Quotient.mkₐ k (hopfKernelIdeal c) y)) =
      p' (Ideal.Quotient.mkₐ k (hopfKernelIdeal c') (r y))
    change p (Ideal.Quotient.mkₐ k (hopfKernelIdeal c) y) =
      Ideal.Quotient.mkₐ k (hopfKernelIdeal b) (q y) at h₁
    change p' (Ideal.Quotient.mkₐ k (hopfKernelIdeal c') (r y)) =
      Ideal.Quotient.mkₐ k (hopfKernelIdeal b') (q' (r y)) at h₂
    rw [h₁, h₂]
    exact congrArg (Ideal.Quotient.mkₐ k (hopfKernelIdeal b')) (DFunLike.congr_fun hQ y)
  have hInjS : Injective s :=
    Injective.of_comp (show Injective (p'.comp s) from hs ▸ hInjI.comp hInjP)
  letI := (hopfKernelIdeal_isHopf q).quotientHopf
  letI := (hopfKernelIdeal_isHopf q').quotientHopf
  letI := (hopfKernelIdeal_isHopf p).quotientHopf
  letI := (hopfKernelIdeal_isHopf p').quotientHopf
  let α := hopfKernelMap q p (hopfKernelIdeal_isHopf b).quotientBialgHom
    (hopfKernelIdeal_isHopf c).quotientBialgHom hp.symm
  let α' := hopfKernelMap q' p' (hopfKernelIdeal_isHopf b').quotientBialgHom
    (hopfKernelIdeal_isHopf c').quotientBialgHom hp'.symm
  let t := hopfKernelMap q q' v r hQ
  let t' := hopfKernelMap p p' i s hs
  have hα : Bijective α := hopfKernelMap_bijective_after_characterFiber q c b hc p hp.symm
  have hα' : Injective α' := (hopfKernelMap_bijective_after_characterFiber q' c' b' hc' p' hp'.symm).1
  have hNat : t'.comp α = α'.comp t := by
    apply BialgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal q) x
    rfl
  refine ⟨s, hs, hInjS, rfl, ?_⟩
  intro x y hxy
  obtain ⟨x, rfl⟩ := hα.2 x
  obtain ⟨y, rfl⟩ := hα.2 y
  exact congrArg α (hOld (hα' ((DFunLike.congr_fun hNat x).symm.trans
    (hxy.trans (DFunLike.congr_fun hNat y)))))

end

end EValuesFactorization
