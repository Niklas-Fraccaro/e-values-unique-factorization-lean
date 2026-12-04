import EValuesFactorization.CofinalHopfCovers
import EValuesFactorization.SemisimpleStageCoverEmbedding

/-! The universal covers embedded in the later semisimple stages exhaust
the original reductive union and carry its exact transition maps. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

variable {k C : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [IsDomain C]
  (A S P : ℕ → Type u)
  [∀ n, CommRing (A n)] [∀ n, HopfAlgebra k (A n)]
  [∀ n, IsDomain (A n)] [∀ n, Algebra.FiniteType k (A n)]
  [∀ n, CommRing (S n)] [∀ n, HopfAlgebra k (S n)]
  [∀ n, IsDomain (S n)] [∀ n, Algebra.FiniteType k (S n)]
  [∀ n, CommRing (P n)] [∀ n, HopfAlgebra k (P n)]
  [∀ n, IsDomain (P n)] [∀ n, Algebra.FiniteType k (P n)]

set_option maxHeartbeats 2300000 in
/-- The marked semisimple-stage transitions interleave with the
universal adjoint covers. A realized lift over the marked adjoint
coordinates in a later stage gives the required lift over the complete
semisimple coordinates. -/
theorem exists_cofinalUniversalSemisimpleCovers
    (a : ∀ {n m : ℕ}, n ≤ m → S n →ₐc[k] S m)
    (b : ∀ {n m : ℕ}, n ≤ m → A n →ₐc[k] A m)
    (hb : ∀ {n m : ℕ} (h : n ≤ m), Injective (b h))
    (i : ∀ n, A n →ₐc[k] S n) (hi : ∀ n, Injective (i n))
    (hiFin : ∀ n, (i n : A n →ₐ[k] S n).toRingHom.Finite)
    (j : ∀ n, A n →ₐc[k] P n) (hj : ∀ n, IsUniversalFiniteHopfCover (j n))
    (e : ∀ n, S n →ₐc[k] C) (he : ∀ n, Injective (e n))
    (hAdjoint : ∀ {n m : ℕ} (h : n ≤ m), (a h).comp (i n) = (i m).comp (b h))
    (hStage : ∀ {n m : ℕ} (h : n ≤ m), (e m).comp (a h) = e n)
    (hCover : ∀ x : C, ∃ n y, e n y = x)
    (hLift : ∀ n, ∃ (m : ℕ) (h : n ≤ m) (l : P n →ₐc[k] S m),
      l.comp (j n) = (i m).comp (b h)) :
    ∃ (q : ∀ n, S n →ₐc[k] P n)
      (p : ∀ {n m : ℕ}, n ≤ m → P n →ₐc[k] P m)
      (f : ∀ n, P n →ₐc[k] C),
      (∀ n, IsUniversalFiniteHopfCover (q n) ∧ (q n).comp (i n) = j n) ∧
      (∀ {n m : ℕ} (h : n ≤ m), Injective (p h) ∧
        (p h).comp (j n) = (j m).comp (b h) ∧ (p h).comp (q n) = (q m).comp (a h)) ∧
      (∀ n, Injective (f n)) ∧ (∀ x : C, ∃ n y, f n y = x) ∧
      (∀ n, (f n).comp (q n) = e n) ∧
      ∀ {n m : ℕ} (h : n ≤ m), (f m).comp (p h) = f n := by
  have hQ (n : ℕ) : ∃ q : S n →ₐc[k] P n, IsUniversalFiniteHopfCover q ∧ q.comp (i n) = j n :=
    (hj n).exists_universal_over_finiteCover (i n) (hi n) (hiFin n)
  choose q hQ using hQ
  have hP (n m : ℕ) (h : n ≤ m) : ∃ p : P n →ₐc[k] P m,
      p.comp (j n) = (j m).comp (b h) ∧ Injective p := by
    obtain ⟨p, hp, hpInj, _⟩ :=
      (hj m).exists_lift_over_baseMap (j n) (hj n).1 (hj n).2.1 (b h)
    exact ⟨p, hp, hpInj (hb h)⟩
  choose p hp hiP using hP
  let t {n m : ℕ} (h : n ≤ m) := p n m h
  have hSquare {n m : ℕ} (h : n ≤ m) : (t h).comp (q n) = (q m).comp (a h) := by
    letI : Module.Finite k (S n ⧸ hopfKernelIdeal (i n)) := coverKernel_finite_of_finite (i n) (hiFin n)
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel (i n)
    rw [BialgHom.comp_assoc, BialgHom.comp_assoc, (hQ n).2, hAdjoint h,
      ← BialgHom.comp_assoc, (hQ m).2]
    exact hp n m h
  have hRealized (n : ℕ) : ∃ (m : ℕ) (h : n ≤ m) (l : P n →ₐc[k] S m),
      Injective ((e m).comp l) ∧ l.comp (q n) = a h := by
    obtain ⟨m, hm, l, hl⟩ := hLift n
    have hCommon : (t hm).comp (j n) = (q m).comp ((i m).comp (b hm)) := by
      rw [← BialgHom.comp_assoc, (hQ m).2]
      exact hp n m hm
    have hMonic : Injective l :=
      (finiteCover_projection_eq_of_common_quotient (j n) (hj n).2.1 (q m) ((i m).comp (b hm))
        (t hm) l hCommon hl).2.1 (hiP n m hm)
    refine ⟨m, hm, l, (he m).comp hMonic, ?_⟩
    letI : Module.Finite k (S n ⧸ hopfKernelIdeal (i n)) := coverKernel_finite_of_finite (i n) (hiFin n)
    apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel (i n)
    rw [BialgHom.comp_assoc, (hQ n).2, hl, hAdjoint hm]
  letI (n : ℕ) : Module.Finite k (P n ⧸ hopfKernelIdeal (q n)) :=
    coverKernel_finite_of_finite (q n) (hQ n).1.2.1
  obtain ⟨f, hf, hAll, hExact, hTransition⟩ :=
    exists_cofinalHopfCoverEmbeddings S P @a @t q e @hSquare @hStage hCover hRealized
  exact ⟨q, @t, f, hQ, fun {n m} h => ⟨hiP n m h, hp n m h, hSquare h⟩,
    hf, hAll, hExact, @hTransition⟩

end

end EValuesFactorization
