import EValuesFactorization.CharacterFiberQuotientTransition
import EValuesFactorization.CofinalUniversalSemisimpleCovers
import EValuesFactorization.CompatiblePrescribedReductiveQuotients
import EValuesFactorization.DirectedHopfRangeUnion
import EValuesFactorization.MarkedAdjointCoordinateTransition
import EValuesFactorization.MarkedSemisimpleStageData

/-! The marked realizations assemble into a cofinal tower of universal
covers inside the original character-kernel limit. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k C : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [IsDomain C]
  {H T : ℕ → Type u} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k (H n)]
  [∀ n, CommRing (T n)] [∀ n, HopfAlgebra k (T n)]
  {b : ∀ n, T n →ₐc[k] H n} {Marked : ∀ n m, n ≤ m → (H n →ₐc[k] H m) → Prop}

local notation "K" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 4300000 in
/-- The literal character fibers of the arithmetic quotients have a common
semisimple coordinate union. The universal covers exhaust that same union
with their exact transition squares. -/
theorem exists_cofinalCovers_of_markedSemisimpleStages
    (X : ∀ n, MarkedSemisimpleStageData b Marked n)
    (v : ∀ {n m : ℕ}, n ≤ m → H n →ₐc[k] H m)
    (d : ∀ {n m : ℕ}, n ≤ m → T n →ₐc[k] T m)
    (hv : ∀ {n m : ℕ} (h : n ≤ m), Injective (v h))
    (hb : ∀ {n m : ℕ} (h : n ≤ m), (v h).comp (b n) = (b m).comp (d h))
    (hMarked : ∀ {n m : ℕ} (h : n ≤ m) (t : H n →ₐc[k] H m), Marked n m h t → t = v h) :
    letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
    letI : ∀ n, HopfAlgebra k (X n).semisimple := fun n => (X n).semisimpleHopf
    letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
    letI : ∀ n, HopfAlgebra k (X n).adjoint := fun n => (X n).adjointHopf
    letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
    letI : ∀ n, HopfAlgebra k (X n).cover := fun n => (X n).coverHopf
    ∀ (e : ∀ n, K n →ₐc[k] C), (∀ n, Injective (e n)) →
      (∀ {n m : ℕ} (h : n ≤ m),
        (e m).comp (hopfKernelMap (b n) (b m) (v h) (d h) (hb h)) = e n) →
      let R := ⨆ n, ((e n).comp (X n).projection : (X n).semisimple →ₐ[k] C).range
      ∃ (hR : IsHopfSubalgebra R),
        letI : HopfAlgebra k R := hR.hopfAlgebra
        ∃ (a : ∀ {n m : ℕ}, n ≤ m → (X n).semisimple →ₐc[k] (X m).semisimple)
          (t : ∀ {n m : ℕ}, n ≤ m → (X n).adjoint →ₐc[k] (X m).adjoint)
          (q : ∀ n, (X n).semisimple →ₐc[k] (X n).cover)
          (p : ∀ {n m : ℕ}, n ≤ m → (X n).cover →ₐc[k] (X m).cover)
          (f : ∀ n, (X n).cover →ₐc[k] R),
          (∀ {n m : ℕ} (h : n ≤ m), ∃ hs :
            (hopfKernelMap (b n) (b m) (v h) (d h) (hb h)).comp (X n).projection =
              (X m).projection.comp (a h),
            letI := (hopfKernelIdeal_isHopf (X n).projection).quotientHopf
            letI := (hopfKernelIdeal_isHopf (X m).projection).quotientHopf
            Injective (hopfKernelMap (X n).projection (X m).projection
              (hopfKernelMap (b n) (b m) (v h) (d h) (hb h)) (a h) hs)) ∧
          (∀ n, IsUniversalFiniteHopfCover (q n) ∧ Injective (f n) ∧
            letI := (X n).adjointRing
            letI := (X n).adjointHopf
            (q n).comp (X n).adjointToSemisimple = (X n).covering) ∧
          (∀ x : R, ∃ n y, f n y = x) ∧
          (∀ n, hR.bialgHom.comp ((f n).comp (q n)) = (e n).comp (X n).projection) ∧
          ∀ {n m : ℕ} (h : n ≤ m), Injective (t h) ∧ Injective (p h) ∧
            (a h).comp (X n).adjointToSemisimple = (X m).adjointToSemisimple.comp (t h) ∧
            (p h).comp (X n).covering = (X m).covering.comp (t h) ∧
            (p h).comp (q n) = (q m).comp (a h) ∧ (f m).comp (p h) = f n ∧
            (X n).HasAdjointTransition (X m) (t h) := by
  letI : ∀ n, HopfAlgebra k (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  let S := fun n => (X n).semisimple
  letI : ∀ n, HopfAlgebra k (S n) := fun n => (X n).semisimpleHopf
  letI : ∀ n, IsDomain (S n) := fun n => (X n).semisimpleDomain
  letI : ∀ n, Algebra.FiniteType k (S n) := fun n => (X n).semisimpleFiniteType
  let A := fun n => (X n).adjoint
  letI : ∀ n, CommRing (A n) := fun n => (X n).adjointRing
  letI : ∀ n, HopfAlgebra k (A n) := fun n => (X n).adjointHopf
  letI : ∀ n, IsDomain (A n) := fun n => (X n).adjointDomain
  letI : ∀ n, Algebra.FiniteType k (A n) := fun n => (X n).adjointFiniteType
  let P := fun n => (X n).cover
  letI : ∀ n, CommRing (P n) := fun n => (X n).coverRing
  letI : ∀ n, HopfAlgebra k (P n) := fun n => (X n).coverHopf
  letI : ∀ n, IsDomain (P n) := fun n => (X n).coverDomain
  letI : ∀ n, Algebra.FiniteType k (P n) := fun n => (X n).coverFiniteType
  let Q := fun n => (X n).reductive
  letI : ∀ n, HopfAlgebra k (Q n).base := fun n => (Q n).isHopf.hopfAlgebra
  letI : ∀ n, Algebra.FiniteType k (Q n).base := fun n => (Q n).finiteType
  letI (n : ℕ) : IsDomain (Q n).base :=
    Function.Injective.isDomain (Q n).base.val Subtype.val_injective
  let i := fun n => (X n).adjointToSemisimple
  let g := fun n => (X n).projection
  let π := fun n => (hopfKernelIdeal_isHopf (X n).character).quotientBialgHom
  let ρ := fun n => (hopfKernelIdeal_isHopf (b n)).quotientBialgHom
  let α := fun n => (X n).adjointInclusion
  let kmap {n m : ℕ} (h : n ≤ m) := hopfKernelMap (b n) (b m) (v h) (d h) (hb h)
  let j := fun n => (X n).covering
  change ∀ (e : ∀ n, K n →ₐc[k] C), (∀ n, Injective (e n)) →
    (∀ {n m : ℕ} (h : n ≤ m), (e m).comp (kmap h) = e n) →
    let R := ⨆ n, ((e n).comp (g n) : S n →ₐ[k] C).range
    ∃ (hR : IsHopfSubalgebra R),
      letI : HopfAlgebra k R := hR.hopfAlgebra
      ∃ (a : ∀ {n m : ℕ}, n ≤ m → S n →ₐc[k] S m)
        (t : ∀ {n m : ℕ}, n ≤ m → A n →ₐc[k] A m)
        (q : ∀ n, S n →ₐc[k] P n) (p : ∀ {n m : ℕ}, n ≤ m → P n →ₐc[k] P m)
        (f : ∀ n, P n →ₐc[k] R),
        (∀ {n m : ℕ} (h : n ≤ m), ∃ hs : (kmap h).comp (g n) = (g m).comp (a h),
          letI := (hopfKernelIdeal_isHopf (g n)).quotientHopf
          letI := (hopfKernelIdeal_isHopf (g m)).quotientHopf
          Injective (hopfKernelMap (g n) (g m) (kmap h) (a h) hs)) ∧
        (∀ n, IsUniversalFiniteHopfCover (q n) ∧ Injective (f n) ∧ (q n).comp (i n) = j n) ∧
        (∀ x : R, ∃ n y, f n y = x) ∧
        (∀ n, hR.bialgHom.comp ((f n).comp (q n)) = (e n).comp (g n)) ∧
        ∀ {n m : ℕ} (h : n ≤ m), Injective (t h) ∧ Injective (p h) ∧
          (a h).comp (i n) = (i m).comp (t h) ∧ (p h).comp (j n) = (j m).comp (t h) ∧
          (p h).comp (q n) = (q m).comp (a h) ∧ (f m).comp (p h) = f n ∧
          (X n).HasAdjointTransition (X m) (t h)
  intro e he hEval
  letI (n : ℕ) : IsDomain (K n) :=
    Function.Injective.isDomain (e n : K n →ₐ[k] C) (he n)
  letI (n : ℕ) : Algebra.FiniteType k (K n) :=
    Algebra.FiniteType.of_surjective (inferInstance : Algebra.FiniteType k (H n))
      (Ideal.Quotient.mkₐ k (hopfKernelIdeal (b n)))
      (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal (b n)))
  have hMonic {n m : ℕ} (h : n ≤ m) : Injective (kmap h) := by
    have h : Injective ((e m).comp (kmap h)) := (hEval h).symm ▸ he n
    exact Injective.of_comp h
  have hRed (n m : ℕ) (h : n ≤ m) : ∃ (r : (Q n).base →ₐc[k] (Q m).base)
      (hr : (v h).comp (Q n).projection = (Q m).projection.comp r),
      Injective r ∧
      letI := (hopfKernelIdeal_isHopf (Q n).projection).quotientHopf
      letI := (hopfKernelIdeal_isHopf (Q m).projection).quotientHopf
      Injective (hopfKernelMap (Q n).projection (Q m).projection (v h) r hr) :=
    UnitriangularKernelQuotient.hasDominantKernelTransition_of_reductiveData (Q n) (Q m)
      (X n).reductiveData (X m).reductiveData (v h) (hv h)
  choose r hr hInjR hInjOld using hRed
  have hS (n m : ℕ) (h : n ≤ m) : ∃ (a : S n →ₐc[k] S m) (ha : (kmap h).comp (g n) = (g m).comp a),
      a.comp (π n) = (π m).comp (r n m h) ∧
      letI := (hopfKernelIdeal_isHopf (g n)).quotientHopf
      letI := (hopfKernelIdeal_isHopf (g m)).quotientHopf
      Injective (hopfKernelMap (g n) (g m) (kmap h) a ha) := by
    obtain ⟨a, ha, _, hπ, hKer⟩ := exists_dominantCharacterFiberQuotientTransition
      (Q n).projection (Q m).projection (Q m).projection_injective (b n) (b m)
      (X n).character (X m).character (X n).characterSquare (X m).characterSquare
      (v h) (r n m h) (d h) (hr n m h) (hb h) (hInjOld n m h)
      (g n) (g m) (X n).projectionSquare (X m).projectionSquare (X n).projectionInjective (hMonic h)
    exact ⟨a, ha, hπ, hKer⟩
  choose a ha hπ hKer using hS
  let a' {n m : ℕ} (h : n ≤ m) := a n m h
  have hA (n m : ℕ) (h : n ≤ m) : ∃ t : A n →ₐc[k] A m,
      Injective t ∧ (α m).comp t = (r n m h).comp (α n) :=
    ((X n).literalAdjoint.existsUnique_transition (X n).adjointInjective
      (X m).literalAdjoint (X m).adjointInjective (r n m h) (hInjR n m h)).exists
  choose t ht hAdj using hA
  let t' {n m : ℕ} (h : n ≤ m) := t n m h
  have hAdjS {n m : ℕ} (h : n ≤ m) : (a' h).comp (i n) = (i m).comp (t' h) := by
    change (a n m h).comp ((π n).comp (α n)) = ((π m).comp (α m)).comp (t n m h)
    rw [← BialgHom.comp_assoc (a n m h) (π n) (α n), hπ n m h, BialgHom.comp_assoc,
      ← hAdj n m h, ← BialgHom.comp_assoc]
  let eS := fun n => (e n).comp (g n)
  have heS : ∀ n, Injective (eS n) := fun n => (he n).comp (X n).projectionInjective
  have hES {n m : ℕ} (h : n ≤ m) : (eS m).comp (a' h) = eS n := by
    change ((e m).comp (g m)).comp (a n m h) = (e n).comp (g n)
    rw [BialgHom.comp_assoc, ← ha n m h, ← BialgHom.comp_assoc, hEval h]
  obtain ⟨hR, l, hl, hCover, hComp⟩ := exists_hopfEmbeddings_in_iSup_hopfRanges eS @a' heS @hES
  let R := ⨆ n, (eS n : S n →ₐ[k] C).range
  letI : HopfAlgebra k R := hR.hopfAlgebra
  have hLift (n : ℕ) : ∃ (m : ℕ) (h : n ≤ m) (z : P n →ₐc[k] S m),
      z.comp (j n) = (i m).comp (t' h) := by
    let m := (X n).later
    let h : n ≤ m := (X n).later_le
    have hOriginal : (X n).transition = v h := hMarked h _ (X n).marked
    have hRestriction :
        ((ρ m).comp (X n).realization).comp (j n) = (g m).comp ((i m).comp (t' h)) := by
      apply BialgHom.ext
      intro x
      change (ρ m) ((X n).realization ((j n) x)) = (g m) ((i m) ((t' h) x))
      have hRealize : (X n).realization ((j n) x) =
          v h ((Q n).projection ((α n) x)) := by
        have hx := DFunLike.congr_fun (X n).realizationSquare x
        change (X n).realization ((j n) x) = (X n).transition ((Q n).projection ((α n) x)) at hx
        exact hx.trans (congrArg (fun z : H n →ₐc[k] H m => z ((Q n).projection ((α n) x))) hOriginal)
      have hProj : (g n) ((i n) x) = (ρ n) ((Q n).projection ((α n) x)) :=
        DFunLike.congr_fun (X n).projectionSquare ((α n) x)
      calc
        _ = (ρ m) (v h ((Q n).projection ((α n) x))) := congrArg (ρ m) hRealize
        _ = (kmap h) ((ρ n) ((Q n).projection ((α n) x))) := rfl
        _ = (kmap h) ((g n) ((i n) x)) := congrArg (kmap h) hProj.symm
        _ = (g m) ((a' h) ((i n) x)) := DFunLike.congr_fun (ha n m h) ((i n) x)
        _ = _ := congrArg (g m) (DFunLike.congr_fun (hAdjS h) x)
    obtain ⟨u, ⟨U⟩⟩ := (X m).unitriangular
    obtain ⟨z, _, hBase, _, _⟩ := exists_hopfFactor_of_markedUnitriangularQuotient
      (j n) (X n).universal.2.1 (g m) (X m).projectionInjective U
      ((i m).comp (t' h)) ((ρ m).comp (X n).realization) hRestriction
    exact ⟨m, h, z, hBase⟩
  obtain ⟨q, p, f, hq, hp, hf, hAll, hSame, hStep⟩ :=
    exists_cofinalUniversalSemisimpleCovers A S P @a' @t' (fun {n m} h => ht n m h) i
      (fun n => (X n).adjointFiberInjective) (fun n => (X n).adjointFiberFinite)
      j (fun n => (X n).universal) l (fun n => (hl n).1) @hAdjS @hComp hCover hLift
  refine ⟨hR, @a', @t', q, @p, f, (fun {n m} h => ⟨ha n m h, hKer n m h⟩),
    (fun n => ⟨(hq n).1, hf n, (hq n).2⟩), hAll, ?_, ?_⟩
  · intro n
    rw [hSame n]
    exact (hl n).2
  · intro n m h
    exact ⟨ht n m h, (hp h).1, hAdjS h, (hp h).2.1, (hp h).2.2, hStep h,
      r n m h, hInjR n m h, hAdj n m h⟩

end

end EValuesFactorization
