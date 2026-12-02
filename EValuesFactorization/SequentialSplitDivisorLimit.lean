import Mathlib.Algebra.Colimit.Module
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Logic.Denumerable

/-! A sequential direct limit of split free divisor groups is free on the initial
coordinates and the successive complements. -/

noncomputable section

namespace EValuesFactorization

section Stages

variable {I : Type*} {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] {C : ℕ → Type*}
  (base : A 0 ≃+ (I →₀ ℤ)) (split : ∀ n, (A n × (C n →₀ ℤ)) ≃+ A (n + 1))

local notation "Ω" => I ⊕ (Σ n, C n)

private def sequentialSplitComplementIndex (I : Type*) (C : ℕ → Type*) (n : ℕ) :
    C n ↪ I ⊕ (Σ n, C n) :=
  (Function.Embedding.sigmaMk n).trans Function.Embedding.inr

/-- Embed each stage into the common coordinate group using the supplied decompositions. -/
def sequentialSplitStageCoordinates : ∀ n, A n →+ (Ω →₀ ℤ)
  | 0 => (Finsupp.embDomain.addMonoidHom Function.Embedding.inl).comp base.toAddMonoidHom
  | n + 1 =>
    let newCoords := Finsupp.embDomain.addMonoidHom (sequentialSplitComplementIndex I C n)
    (((sequentialSplitStageCoordinates n).comp (AddMonoidHom.fst _ _)) +
      newCoords.comp (AddMonoidHom.snd _ _)).comp (split n).symm.toAddMonoidHom

@[simp] theorem sequentialSplitStageCoordinates_zero (x : A 0) :
    sequentialSplitStageCoordinates base split 0 x =
      Finsupp.embDomain Function.Embedding.inl (base x) := rfl

theorem sequentialSplitStageCoordinates_succ (n : ℕ) (x : A (n + 1)) :
    sequentialSplitStageCoordinates base split (n + 1) x =
      sequentialSplitStageCoordinates base split n ((split n).symm x).1 +
        Finsupp.embDomain (sequentialSplitComplementIndex I C n) ((split n).symm x).2 := rfl

theorem sequentialSplitStageCoordinates_succ_split (n : ℕ) (x : A n) (y : C n →₀ ℤ) :
    sequentialSplitStageCoordinates base split (n + 1) (split n (x, y)) =
      sequentialSplitStageCoordinates base split n x +
        Finsupp.embDomain (sequentialSplitComplementIndex I C n) y := by
  rw [sequentialSplitStageCoordinates_succ, AddEquiv.symm_apply_apply]

/-- At stage `n` all complementary coordinates from steps `m ≥ n` are zero. -/
theorem sequentialSplitStageCoordinates_future (n : ℕ) (x : A n)
    {m : ℕ} (hm : n ≤ m) (c : C m) :
    sequentialSplitStageCoordinates base split n x (Sum.inr ⟨m, c⟩) = 0 := by
  induction n generalizing m with
  | zero =>
    rw [sequentialSplitStageCoordinates_zero]
    apply Finsupp.embDomain_notin_range
    rintro ⟨i, hi⟩
    exact Sum.noConfusion hi
  | succ n ih =>
    rw [sequentialSplitStageCoordinates_succ, Finsupp.add_apply,
      ih _ (Nat.le_of_succ_le hm) c, zero_add]
    apply Finsupp.embDomain_notin_range
    rintro ⟨c', hc'⟩
    have hnm : n = m := congrArg Sigma.fst (Sum.inr.inj hc')
    subst m
    exact Nat.not_succ_le_self n hm

theorem sequentialSplitStageCoordinates_injective (n : ℕ) :
    Function.Injective (sequentialSplitStageCoordinates base split n) := by
  induction n with
  | zero =>
    intro x y h
    exact base.injective (Finsupp.embDomain_injective Function.Embedding.inl h)
  | succ n ih =>
    intro x y h
    rw [sequentialSplitStageCoordinates_succ, sequentialSplitStageCoordinates_succ] at h
    have hnew : ((split n).symm x).2 = ((split n).symm y).2 := by
      ext c
      have hh := congrArg (fun z : Ω →₀ ℤ => z (Sum.inr ⟨n, c⟩)) h
      have he (z : C n →₀ ℤ) :
          Finsupp.embDomain (sequentialSplitComplementIndex I C n) z (Sum.inr ⟨n, c⟩) = z c :=
        Finsupp.embDomain_apply (sequentialSplitComplementIndex I C n) z c
      simpa only [Finsupp.add_apply, sequentialSplitStageCoordinates_future base split n _ le_rfl c,
        zero_add, he] using hh
    rw [hnew] at h
    exact (split n).symm.injective (Prod.ext (ih (add_right_cancel h)) hnew)

variable (f : ∀ i j, i ≤ j → A i →+ A j) [DirectedSystem A (fun i j h => f i j h)]
  (hsplit : ∀ n (x : A n), split n (x, 0) = f n (n + 1) (Nat.le_succ n) x)

include hsplit in
theorem sequentialSplitStageCoordinates_compatible {i j : ℕ} (hij : i ≤ j) (x : A i) :
    sequentialSplitStageCoordinates base split j (f i j hij x) =
      sequentialSplitStageCoordinates base split i x := by
  induction j, hij using Nat.le_induction with
  | base => rw [DirectedSystem.map_self' f]
  | succ j hj ih =>
    rw [← DirectedSystem.map_map' f hj (Nat.le_succ j) x, ← hsplit,
      sequentialSplitStageCoordinates_succ_split, Finsupp.embDomain_zero, add_zero, ih]

local notation "L" => AddCommGroup.DirectLimit A f

/-- The direct limit map induced by the compatible stage coordinates. -/
def sequentialSplitLimitCoordinates : L →+ (Ω →₀ ℤ) :=
  AddCommGroup.DirectLimit.lift A f (Ω →₀ ℤ) (sequentialSplitStageCoordinates base split)
    (fun _ _ h x => sequentialSplitStageCoordinates_compatible base split f hsplit h x)

@[simp] theorem sequentialSplitLimitCoordinates_of (n : ℕ) (x : A n) :
    sequentialSplitLimitCoordinates base split f hsplit (AddCommGroup.DirectLimit.of A f n x) =
      sequentialSplitStageCoordinates base split n x :=
  AddCommGroup.DirectLimit.lift_of (Ω →₀ ℤ) (sequentialSplitStageCoordinates base split)
    (fun _ _ h y => sequentialSplitStageCoordinates_compatible base split f hsplit h y) n x

@[simp] theorem sequentialSplitLimitCoordinates_initial_single (i : I) (m : ℤ) :
    sequentialSplitLimitCoordinates base split f hsplit
        (AddCommGroup.DirectLimit.of A f 0 (base.symm (Finsupp.single i m))) =
      Finsupp.single (Sum.inl i) m := by
  rw [sequentialSplitLimitCoordinates_of, sequentialSplitStageCoordinates_zero,
    AddEquiv.apply_symm_apply, Finsupp.embDomain_single]
  rfl

@[simp] theorem sequentialSplitLimitCoordinates_complement_single (n : ℕ) (c : C n) (m : ℤ) :
    sequentialSplitLimitCoordinates base split f hsplit
        (AddCommGroup.DirectLimit.of A f (n + 1) (split n (0, Finsupp.single c m))) =
      Finsupp.single (Sum.inr ⟨n, c⟩) m := by
  rw [sequentialSplitLimitCoordinates_of, sequentialSplitStageCoordinates_succ_split,
    map_zero, zero_add, Finsupp.embDomain_single]
  rfl

/-- With split successive inclusions and free complements, the direct limit is the free
abelian group on the initial basis and all complement bases. -/
def sequentialSplitDivisorLimitEquiv : L ≃+ (Ω →₀ ℤ) := by
  let g := sequentialSplitLimitCoordinates base split f hsplit
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · exact AddCommGroup.DirectLimit.lift_injective (Ω →₀ ℤ) _
      (fun _ _ h x => sequentialSplitStageCoordinates_compatible base split f hsplit h x)
      (sequentialSplitStageCoordinates_injective base split)
  · have hsingle (a : Ω) (m : ℤ) : ∃ x : L, g x = Finsupp.single a m := by
      cases a with
      | inl i => exact ⟨_, sequentialSplitLimitCoordinates_initial_single base split f hsplit i m⟩
      | inr nc =>
        exact ⟨_, sequentialSplitLimitCoordinates_complement_single base split f hsplit nc.1 nc.2 m⟩
    intro d
    induction d using Finsupp.induction with
    | zero => exact ⟨0, map_zero _⟩
    | single_add a m d _ _ ih =>
      obtain ⟨x, hx⟩ := hsingle a m
      obtain ⟨y, hy⟩ := ih
      exact ⟨x + y, by rw [map_add, hx, hy]⟩

@[simp] theorem sequentialSplitDivisorLimitEquiv_of (n : ℕ) (x : A n) :
    sequentialSplitDivisorLimitEquiv base split f hsplit (AddCommGroup.DirectLimit.of A f n x) =
      sequentialSplitStageCoordinates base split n x :=
  sequentialSplitLimitCoordinates_of base split f hsplit n x


@[simp] theorem sequentialSplitDivisorLimitEquiv_initial_single (i : I) (m : ℤ) :
    sequentialSplitDivisorLimitEquiv base split f hsplit
        (AddCommGroup.DirectLimit.of A f 0 (base.symm (Finsupp.single i m))) =
      Finsupp.single (Sum.inl i) m :=
  sequentialSplitLimitCoordinates_initial_single base split f hsplit i m

@[simp] theorem sequentialSplitDivisorLimitEquiv_complement_single (n : ℕ) (c : C n) (m : ℤ) :
    sequentialSplitDivisorLimitEquiv base split f hsplit
        (AddCommGroup.DirectLimit.of A f (n + 1) (split n (0, Finsupp.single c m))) =
      Finsupp.single (Sum.inr ⟨n, c⟩) m :=
  sequentialSplitLimitCoordinates_complement_single base split f hsplit n c m

/-- Countable complements and a countably infinite initial basis give a basis indexed by `ℕ`. -/
def sequentialSplitDivisorLimitEquivNat [Countable I] [Infinite I] [∀ n, Countable (C n)] :
    L ≃+ (ℕ →₀ ℤ) := by
  letI : Infinite Ω := Infinite.of_injective (Sum.inl : I → Ω) Sum.inl_injective
  letI : Denumerable Ω := Classical.choice (nonempty_denumerable Ω)
  exact (sequentialSplitDivisorLimitEquiv base split f hsplit).trans
    (Finsupp.domCongr (Denumerable.eqv Ω))
end Stages


/-- The selected and complementary prime coordinates of the successive split transitions give
a countably infinite basis when the stage bases are countable and the initial basis is infinite. -/
theorem nonempty_sequentialFinsuppDivisorLimitEquivNat
    {P : ℕ → Type*} [∀ n, Countable (P n)] [Infinite (P 0)]
    (f : ∀ i j, i ≤ j → (P i →₀ ℤ) →+ (P j →₀ ℤ))
    [DirectedSystem (fun n => P n →₀ ℤ) (fun i j h => f i j h)]
    (hs : ∀ n, ∃ (pick : P n ↪ P (n + 1))
      (split : ((P n →₀ ℤ) × ({p : P (n + 1) // p ∉ Set.range pick} →₀ ℤ)) ≃+
        (P (n + 1) →₀ ℤ)), ∀ d, split (d, 0) = f n (n + 1) (Nat.le_succ n) d) :
    Nonempty (AddCommGroup.DirectLimit (fun n => P n →₀ ℤ) f ≃+ (ℕ →₀ ℤ)) := by
  choose pick split hsplit using hs
  exact ⟨sequentialSplitDivisorLimitEquivNat (AddEquiv.refl _) split f hsplit⟩
end EValuesFactorization
