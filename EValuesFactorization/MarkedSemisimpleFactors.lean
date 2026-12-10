import EValuesFactorization.DerivedAdjointFactorTensor
import EValuesFactorization.DerivedAdjointSimpleFactorTransition
import EValuesFactorization.FiniteTensorSupport
import EValuesFactorization.MarkedSemisimpleStageData
import EValuesFactorization.UniversalCoverOfKillingLie
import EValuesFactorization.UniversalHopfCoverFiniteProduct
import EValuesFactorization.UniversalHopfCoverFactorTransition

/-! The simple factors of the adjoint coordinate rings survive in the
actual universal covers with their original factor inclusions. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

/-- A connected almost simple group in Hopf coordinates, with the
tested universal property of its simply connected form. -/
structure SimplyConnectedSimpleGroupCoordinates (k : Type) [Field k] where
  carrier : Type
  ring : CommRing carrier
  hopf : letI := ring; HopfAlgebra k carrier
  integral : letI := ring; IsDomain carrier
  finiteType : letI := ring; letI := hopf; Algebra.FiniteType k carrier
  factorialAfterBaseChange : letI := ring; letI := hopf; letI := integral
    ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed k], UniqueFactorizationMonoid (K ⊗[k] carrier)
  simpleLie : letI := ring; letI := hopf; IsSimple k (hopfInvariantDerivations k carrier)
  trivialFiniteCovers : letI := ring; letI := hopf
    ∀ (Q : Type) [CommRing Q] [HopfAlgebra k Q] [IsDomain Q] [Algebra.FiniteType k Q]
      (j : carrier →ₐc[k] Q), Injective j → (j : carrier →ₐ[k] Q).toRingHom.Finite → Bijective j

/-- An embedded algebra realizes the finite-support tensor of its
simply connected almost simple coordinate factors. -/
structure SemisimpleTensorCoordinates (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  index : Type
  countableIndex : Countable index
  factor : index → Subalgebra k R
  tensor : IsFiniteSupportTensor factor
  model : ∀ i, ∃ G : SimplyConnectedSimpleGroupCoordinates k,
    letI := G.ring
    letI := G.hopf
    Nonempty (G.carrier ≃ₐ[k] factor i)

/-- Each embedded factor from the structural decomposition remains factorial after
extending the ground field. -/
theorem SemisimpleTensorCoordinates.factor_factorialAfterBaseChange
    {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] [IsDomain R]
    (T : SemisimpleTensorCoordinates k R) (i : T.index) (K : Type) [Field K] [Algebra k K] :
    letI : IsDomain (T.factor i) := Function.Injective.isDomain (T.factor i).val Subtype.val_injective
    UniqueFactorizationMonoid (K ⊗[k] T.factor i) := by
  obtain ⟨G, ⟨e⟩⟩ := T.model i
  letI := G.ring
  letI := G.hopf
  letI := G.integral
  let eK := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e
  exact eK.toMulEquiv.uniqueFactorizationMonoid (G.factorialAfterBaseChange K)

namespace DerivedAdjointMatrixImage

variable {k H H' : Type} {ι κ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [IsDomain H'] [Algebra.FiniteType k H']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H) 1)]
  [IsSemisimple k (derivedSeries k (hopfInvariantDerivations k H') 1)]

local notation "L" => derivedSeries k (hopfInvariantDerivations k H) 1
local notation "L'" => derivedSeries k (hopfInvariantDerivations k H') 1

set_option maxHeartbeats 1000000 in
/-- The factor surviving a dominant map is identified by the literal
differential and the original matrix coordinate subalgebras. -/
theorem exists_simpleFactorTransition
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k H' κ)
    (r : H →ₐc[k] H') (hr : Injective r)
    (I : {I : LieIdeal k L // IsAtom I})
    {d : ℕ} (b : Basis (Fin d) k I.val) :
    let rLie := derivedLieHomMap (hopfInvariantDerivationsMap r)
    let hrLie := derivedLieHomMap_surjective _ (hopfInvariantDerivationsMap_surjective_of_injective r hr)
    let J := semisimpleLieFactorPullback rLie hrLie I
    ∀ {d' : ℕ} (b' : Basis (Fin d') k J.val),
      let hI := M.simpleFactorBase_isHopf I.val I.property b
      let hJ := N.simpleFactorBase_isHopf J.val J.property b'
      letI := hI.hopfAlgebra
      letI := hJ.hopfAlgebra
      ∃ e : (M.simpleFactorBase I.val b) →ₐc[k] N.simpleFactorBase J.val b',
        Bijective e ∧ hJ.bialgHom.comp e = r.comp hI.bialgHom := by
  intro rLie hrLie J d' b'
  let hI := M.simpleFactorBase_isHopf I.val I.property b
  let hJ := N.simpleFactorBase_isHopf J.val J.property b'
  letI := hI.hopfAlgebra
  letI := hJ.hopfAlgebra
  have hm : (M.simpleFactorBase I.val b).map (r : H →ₐ[k] H') = N.simpleFactorBase J.val b' :=
    M.simpleFactorBase_map_eq_of_surjective_differential r
      (hopfInvariantDerivationsMap_surjective_of_injective r hr) N I b b'
  let f : M.simpleFactorBase I.val b →ₐc[k] H' := r.comp hI.bialgHom
  let g : N.simpleFactorBase J.val b' →ₐc[k] H' := hJ.bialgHom
  have hf : (f : M.simpleFactorBase I.val b →ₐ[k] H') =
      (r : H →ₐ[k] H').comp (M.simpleFactorBase I.val b).val := AlgHom.ext fun _ => rfl
  have hg : (g : N.simpleFactorBase J.val b' →ₐ[k] H') = (N.simpleFactorBase J.val b').val := rfl
  have hEq : (f : M.simpleFactorBase I.val b →ₐ[k] H').range =
      (g : N.simpleFactorBase J.val b' →ₐ[k] H').range := by
    simp only [hf, hg, AlgHom.range_comp, Subalgebra.range_val, hm]
  obtain ⟨e, he, heInj, heSurj, _⟩ :=
    exists_hopfFactor_of_range_le f g Subtype.val_injective hEq.le
  exact ⟨e, ⟨heInj (hr.comp Subtype.val_injective), heSurj hEq⟩, he⟩

end DerivedAdjointMatrixImage

private theorem simpleLie_of_equiv {k L L' : Type} [Field k] [LieRing L] [LieRing L']
    [LieAlgebra k L] [LieAlgebra k L'] [IsSimple k L] (e : L ≃ₗ⁅k⁆ L') :
    IsSimple k L' where
  eq_bot_or_eq_top I := by
    rcases IsSimple.eq_bot_or_eq_top (I.comap e.toLieHom) with h | h
    · left
      apply eq_bot_iff.mpr
      intro x hx
      have hx' : e.symm x ∈ I.comap e.toLieHom := by
        change e (e.symm x) ∈ I
        rwa [e.apply_symm_apply]
      have hZero : e.symm x = 0 := (LieSubmodule.mem_bot _).mp (h ▸ hx')
      exact (LieSubmodule.mem_bot _).mpr ((e.apply_symm_apply x).symm.trans
        ((congrArg e hZero).trans (LieHom.map_zero e.toLieHom)))
    · right
      apply top_unique
      intro x _
      have hx : e.symm x ∈ I.comap e.toLieHom := h.symm ▸ LieSubmodule.mem_top _
      change e (e.symm x) ∈ I at hx
      rwa [e.apply_symm_apply] at hx
  non_abelian h := by
    letI := h
    apply IsSimple.non_abelian k (L := L)
    constructor
    intro x y
    apply e.injective
    change e.toLieHom ⁅x, y⁆ = e.toLieHom 0
    rw [LieHom.map_lie, trivial_lie_zero, LieHom.map_zero]

private theorem exists_simpleUniversalCover {k A : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
    [IsKilling k (hopfInvariantDerivations k A)] [IsSimple k (hopfInvariantDerivations k A)] :
    ∃ G : SimplyConnectedSimpleGroupCoordinates k,
      letI := G.ring
      letI := G.hopf
      ∃ j : A →ₐc[k] G.carrier, IsUniversalFiniteHopfCover j := by
  obtain ⟨U, ring, hopf, hDom, hType, _, hUFD, j, hj⟩ :=
    exists_geometricallyFactorialUniversalFiniteHopfCover_of_killingLie (k := k) (H := A)
  letI : CommRing U := ring
  letI : HopfAlgebra k U := hopf
  letI : IsDomain U := hDom
  letI : Algebra.FiniteType k U := hType
  have hSimple : IsSimple k (hopfInvariantDerivations k U) :=
    simpleLie_of_equiv (finiteHopfCoverLieEquiv j hj.1 hj.2.1).symm
  exact ⟨⟨U, ring, hopf, hDom, hType, fun K _ _ _ => hUFD K, hSimple, fun _ _ _ _ _ l hl hFin =>
    hj.bijective_of_finite l hl hFin⟩, j, hj⟩

private def bialgEquivOfBijective {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] (e : A →ₐc[k] B) (he : Bijective e) : A ≃ₐc[k] B :=
  let ea : A ≃ₐ[k] B := AlgEquiv.ofBijective (e : A →ₐ[k] B) he
  let ec : A ≃ₗc[k] B := { ea.toLinearEquiv, e.toCoalgHom with }
  { ec, e with }

private theorem exists_simpleCoverProductCharts
    {k D P : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]
    [CommRing P] [HopfAlgebra k P] [IsDomain P] [Algebra.FiniteType k P]
    {I : Type} [Fintype I] [DecidableEq I] {F : I → Type}
    [∀ i, CommRing (F i)] [∀ i, HopfAlgebra k (F i)]
    [∀ i, IsDomain (F i)] [∀ i, Algebra.FiniteType k (F i)]
    (u : ∀ i, F i →ₐc[k] D) (hUInj : ∀ i, Injective (u i))
    (hUBij : Bijective (finiteTensorLift (fun i => (u i : F i →ₐ[k] D))))
    (γ : D →ₐc[k] P) (hγ : IsUniversalFiniteHopfCover γ)
    (hCovers : ∀ i, ∃ G : SimplyConnectedSimpleGroupCoordinates k,
      letI := G.ring
      letI := G.hopf
      ∃ j : F i →ₐc[k] G.carrier, IsUniversalFiniteHopfCover j) :
    ∃ G : I → SimplyConnectedSimpleGroupCoordinates k,
      let U (i : I) := (G i).carrier
      letI : ∀ i, CommRing (U i) := fun i => (G i).ring
      letI : ∀ i, HopfAlgebra k (U i) := fun i => (G i).hopf
      ∃ (j : ∀ i, F i →ₐc[k] U i) (l : ∀ i, U i →ₐc[k] P),
        (∀ i, IsUniversalFiniteHopfCover (j i)) ∧
        (∀ i, (l i).comp (j i) = γ.comp (u i)) ∧
        (∀ i, Injective (l i)) ∧
        Bijective (finiteTensorLift (fun i => (l i : U i →ₐ[k] P))) := by
  choose G j hj using hCovers
  let U (i : I) := (G i).carrier
  letI (i : I) : CommRing (U i) := (G i).ring
  letI (i : I) : HopfAlgebra k (U i) := (G i).hopf
  letI (i : I) : IsDomain (U i) := (G i).integral
  letI (i : I) : Algebra.FiniteType k (U i) := (G i).finiteType
  obtain ⟨l, hl, hlBij⟩ := exists_finiteProductIso_of_universalFiniteHopfCovers u hUBij j hj γ hγ
  have hlInj (i : I) : Injective (l i) := by
    obtain ⟨l', _, hInj, hUnique⟩ :=
      hγ.exists_lift_over_baseMap (j i) (hj i).1 (hj i).2.1 (u i)
    rw [hUnique _ (hl i)]
    exact hInj (hUInj i)
  exact ⟨G, j, l, hj, hl, hlInj, hlBij⟩

section CoverFactorRange

variable {k A A' D D' P P' U U' R : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [IsDomain A] [Algebra.FiniteType k A]
  [CommRing A'] [HopfAlgebra k A'] [IsDomain A'] [Algebra.FiniteType k A']
  [CommRing D] [HopfAlgebra k D] [CommRing D'] [HopfAlgebra k D']
  [CommRing P] [HopfAlgebra k P] [CommRing P'] [HopfAlgebra k P'] [IsDomain P']
  [CommRing U] [HopfAlgebra k U] [IsDomain U] [Algebra.FiniteType k U]
  [CommRing U'] [HopfAlgebra k U'] [IsDomain U'] [Algebra.FiniteType k U']
  [CommRing R] [HopfAlgebra k R]

private theorem coveredSimpleFactorRange_eq
    (j : A →ₐc[k] U) (j' : A' →ₐc[k] U')
    (hj : IsUniversalFiniteHopfCover j) (hj' : IsUniversalFiniteHopfCover j')
    (i : A →ₐc[k] D) (i' : A' →ₐc[k] D')
    (q : D →ₐc[k] P) (q' : D' →ₐc[k] P')
    (g : U →ₐc[k] P) (g' : U' →ₐc[k] P')
    (hg : g.comp j = q.comp i) (hg' : g'.comp j' = q'.comp i')
    (t : D →ₐc[k] D') (p : P →ₐc[k] P') (hSquare : p.comp q = q'.comp t)
    (e : A ≃ₐc[k] A')
    (he : i'.comp e.toBialgHom = t.comp i)
    (v : P →ₐc[k] R) (v' : P' →ₐc[k] R) (hv : v'.comp p = v) :
    (v'.comp g' : U' →ₐ[k] R).range = (v.comp g : U →ₐ[k] R).range := by
  obtain ⟨f, hf, _, hComp⟩ :=
    exists_universalCoverFactorTransition j j' hj hj' i i' q q' g g' hg hg' t p hSquare e he
  have heval (x : U) : (v'.comp g') (f x) = (v.comp g) x :=
    (congrArg v' (DFunLike.congr_fun hComp x).symm).trans (DFunLike.congr_fun hv (g x))
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hf.2 y
    exact ⟨z, (heval z).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨f y, heval y⟩

end CoverFactorRange

private theorem SemisimpleTensorCoordinates.of_embeddedStages
    {k R : Type} [Field k] [CommRing R] [Algebra k R] {I : ℕ → Type} [∀ n, Finite (I n)]
    (S : ∀ n, I n → Subalgebra k R)
    (hTensor : IsFiniteSupportTensor (fun i : EmbeddedFactor S => i.val))
    (hModel : ∀ n i, ∃ G : SimplyConnectedSimpleGroupCoordinates k,
      letI := G.ring
      letI := G.hopf
      Nonempty (G.carrier ≃ₐ[k] S n i)) :
    Nonempty (SemisimpleTensorCoordinates k R) := by
  have hCount : Countable (EmbeddedFactor S) := by
    let f : (Σ n, I n) → EmbeddedFactor S := fun p => EmbeddedFactor.ofStage S p.1 p.2
    apply Function.Surjective.countable (f := f)
    rintro ⟨_, n, i, rfl⟩
    exact ⟨⟨n, i⟩, rfl⟩
  refine ⟨⟨EmbeddedFactor S, hCount, Subtype.val, hTensor, ?_⟩⟩
  rintro ⟨_, n, i, rfl⟩
  exact hModel n i

private structure SemisimpleTensorStageProducts (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  index : ℕ → Type
  finite : ∀ n, Fintype (index n)
  decEq : ∀ n, DecidableEq (index n)
  subalgebra : ∀ n, index n → Subalgebra k R
  survives : ∀ n i, ∃ i', subalgebra (n + 1) i' = subalgebra n i
  augmentation : ∀ n i, subalgebra n i →ₐ[k] k
  tensorInjective : letI := finite; letI := decEq
    ∀ n, Injective (finiteTensorLift (R := k) (A := fun i => ↥(subalgebra n i))
      (fun i => (subalgebra n i).val))
  exhaustive : letI := finite; letI := decEq
    ∀ x : R, ∃ n y, finiteTensorLift (R := k) (A := fun i => ↥(subalgebra n i))
      (fun i => (subalgebra n i).val) y = x
  factorModel : ∀ n i, ∃ G : SimplyConnectedSimpleGroupCoordinates k,
    letI := G.ring
    letI := G.hopf
    Nonempty (G.carrier ≃ₐ[k] subalgebra n i)

section MarkedTower

variable {k R : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [HopfAlgebra k R]
  {H T : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, IsDomain (H n)]
  [∀ n, CommRing (T n)] [∀ n, HopfAlgebra k (T n)]
  {b : ∀ n, T n →ₐc[k] H n} {Marked : ∀ n m, n ≤ m → (H n →ₐc[k] H m) → Prop}

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The marked universal covers exhaust the semisimple factor, and their
simple factor maps give the canonical finite tensor coordinates. -/
private theorem exists_semisimpleTensorStageProducts_of_markedCovers
    (X : ∀ n, MarkedSemisimpleStageData b Marked n) :
    letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
    letI : ∀ n, HopfAlgebra k (X n).adjoint := fun n => (X n).adjointHopf
    letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
    letI : ∀ n, HopfAlgebra k (X n).cover := fun n => (X n).coverHopf
    ∀ (t : ∀ n, (X n).adjoint →ₐc[k] (X (n + 1)).adjoint)
      (p : ∀ n, (X n).cover →ₐc[k] (X (n + 1)).cover)
      (v : ∀ n, (X n).cover →ₐc[k] R),
      (∀ n, (X n).HasAdjointTransition (X (n + 1)) (t n)) →
      (∀ n, (p n).comp (X n).covering = (X (n + 1)).covering.comp (t n)) →
      (∀ n, (v (n + 1)).comp (p n) = v n) →
      (∀ n, Injective (v n)) → (∀ x : R, ∃ n y, v n y = x) →
      Nonempty (SemisimpleTensorStageProducts k R) := by
  classical
  letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
  letI : ∀ n, HopfAlgebra k (X n).adjoint := fun n => (X n).adjointHopf
  letI (n : ℕ) : IsDomain (X n).adjoint := (X n).adjointDomain
  letI (n : ℕ) : Algebra.FiniteType k (X n).adjoint := (X n).adjointFiniteType
  letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
  letI : ∀ n, HopfAlgebra k (X n).cover := fun n => (X n).coverHopf
  letI (n : ℕ) : IsDomain (X n).cover := (X n).coverDomain
  letI (n : ℕ) : Algebra.FiniteType k (X n).cover := (X n).coverFiniteType
  letI (n : ℕ) : HopfAlgebra k (X n).reductive.base := (X n).reductive.isHopf.hopfAlgebra
  letI (n : ℕ) : IsDomain (X n).reductive.base := Function.Injective.isDomain (X n).reductive.base.val Subtype.val_injective
  letI (n : ℕ) : Algebra.FiniteType k (X n).reductive.base := (X n).reductive.finiteType
  let g (n : ℕ) := hopfInvariantDerivations k (X n).reductive.base
  let L (n : ℕ) := derivedSeries k (g n) 1
  let I (n : ℕ) := {i : LieIdeal k (L n) // IsAtom i}
  intro t p v hAdj hCart hV hVInj hAll
  letI (n : ℕ) : FiniteDimensional k (HopfCotangent k (X n).reductive.base) :=
    hopfCotangent_finiteDimensional k (X n).reductive.base
  letI (n : ℕ) : FiniteDimensional k (g n) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := (X n).reductive.base)).finiteDimensional
  letI (n : ℕ) : FiniteDimensional k (L n) :=
    FiniteDimensional.of_injective (L n).toSubmodule.subtype Subtype.val_injective
  letI (n : ℕ) : IsKilling k (L n) :=
    ((X n).reductive.derived_isKilling_and_isCompl (X n).reductiveData).1
  letI (n : ℕ) : IsSemisimple k (L n) := inferInstance
  letI (n : ℕ) : Finite (I n) := finite_semisimpleLieFactors (F := k) (𝔤 := L n)
  letI (n : ℕ) : Fintype (I n) := Fintype.ofFinite (I n)
  letI (n : ℕ) : DecidableEq (I n) := Classical.decEq (I n)
  have hSplit (n : ℕ) : IsCompl (L n) (center k (g n)) :=
    ((X n).reductive.derived_isKilling_and_isCompl (X n).reductiveData).2
  have hModel (n : ℕ) : HasLiteralDerivedAdjointCoordinates (X n).adjointInclusion := (X n).literalAdjoint
  choose d M hM using hModel
  let bI (n : ℕ) (i : I n) : Basis (Fin (Module.finrank k i.val)) k i.val :=
    Module.finBasis k i.val
  let F (n : ℕ) (i : I n) := (M n).simpleFactorBase i.val (bI n i)
  let hF (n : ℕ) (i : I n) : IsHopfSubalgebra (F n i) :=
    (M n).simpleFactorBase_isHopf i.val i.property (bI n i)
  letI (n : ℕ) (i : I n) : HopfAlgebra k (F n i) := (hF n i).hopfAlgebra
  letI (n : ℕ) (i : I n) : IsDomain (F n i) :=
    Function.Injective.isDomain (F n i).val Subtype.val_injective
  letI (n : ℕ) (i : I n) : Algebra.FiniteType k (F n i) := by
    apply ((F n i).fg_iff_finiteType).mp
    exact Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩
  have hD (n : ℕ) : ∃ u : ∀ i, F n i →ₐc[k] (X n).adjoint,
      (∀ i, (X n).adjointInclusion.comp (u i) = (hF n i).bialgHom) ∧ (∀ i, Injective (u i)) ∧
      Bijective (finiteTensorLift (fun i => (u i : F n i →ₐ[k] (X n).adjoint))) := by
    as_aux_lemma =>
      exact (M n).exists_literalAdjointFactorCharts (D := (X n).adjoint) (hSplit n) (X n).adjointInclusion (X n).adjointInjective (hM n) _ (bI n)
  choose u hu huInj huBij using hD
  have hExists (n : ℕ) (i : I n) : ∃ G : SimplyConnectedSimpleGroupCoordinates k,
      letI := G.ring
      letI := G.hopf
      ∃ j : F n i →ₐc[k] G.carrier, IsUniversalFiniteHopfCover j := by
    as_aux_lemma =>
      letI : IsSimple k i.val := IsSemisimple.isSimple_of_isAtom i.val i.property
      letI : FiniteDimensional k i.val :=
        FiniteDimensional.of_injective i.val.toSubmodule.subtype Subtype.val_injective
      letI : IsKilling k i.val := isKilling_of_hasTrivialRadical
      let e := (M n).simpleFactorLieEquiv (hSplit n) i.val i.property (bI n i)
      letI : IsKilling k (hopfInvariantDerivations k (F n i)) := e.isKilling
      letI : IsSimple k (hopfInvariantDerivations k (F n i)) := simpleLie_of_equiv e
      exact exists_simpleUniversalCover
  have hProduct (n : ℕ) :
      ∃ G : I n → SimplyConnectedSimpleGroupCoordinates k,
        let U (i : I n) := (G i).carrier
        letI : ∀ i, CommRing (U i) := fun i => (G i).ring
        letI : ∀ i, HopfAlgebra k (U i) := fun i => (G i).hopf
        ∃ (j : ∀ i, F n i →ₐc[k] U i) (l : ∀ i, U i →ₐc[k] (X n).cover),
          (∀ i, IsUniversalFiniteHopfCover (j i)) ∧
          (∀ i, (l i).comp (j i) = (X n).covering.comp (u n i)) ∧
          (∀ i, Injective (l i)) ∧
          Bijective (finiteTensorLift (fun i => (l i : U i →ₐ[k] (X n).cover))) := by
    as_aux_lemma =>
      exact exists_simpleCoverProductCharts (u n) (huInj n) (huBij n)
        (X n).covering (X n).universal (hExists n)
  choose G j l hj hl hlInj hlBij using hProduct
  let U (n : ℕ) (i : I n) := (G n i).carrier
  letI (n : ℕ) (i : I n) : CommRing (U n i) := (G n i).ring
  letI (n : ℕ) (i : I n) : HopfAlgebra k (U n i) := (G n i).hopf
  letI (n : ℕ) (i : I n) : IsDomain (U n i) := (G n i).integral
  letI (n : ℕ) (i : I n) : Algebra.FiniteType k (U n i) := (G n i).finiteType
  let a (n : ℕ) (i : I n) : U n i →ₐ[k] R := (v n).comp (l n i)
  let S (n : ℕ) (i : I n) := (a n i).range
  let m (n : ℕ) (i : I n) : U n i ≃ₐ[k] S n i :=
    AlgEquiv.ofInjective (a n i) ((hVInj n).comp (hlInj n i))
  have hS (n : ℕ) (i : I n) : ∃ i' : I (n + 1), S (n + 1) i' = S n i := by
    as_aux_lemma =>
      obtain ⟨r, hr, hSquare⟩ := hAdj n
      let dr := derivedLieHomMap (hopfInvariantDerivationsMap r)
      let hdr := derivedLieHomMap_surjective _ (hopfInvariantDerivationsMap_surjective_of_injective r hr)
      let i' := semisimpleLieFactorPullback dr hdr i
      obtain ⟨e, he, hFactor⟩ := (M n).exists_simpleFactorTransition (M (n + 1)) r hr i
        (bI n i) (bI (n + 1) i')
      let eb : F n i ≃ₐc[k] F (n + 1) i' := bialgEquivOfBijective e he
      have hTransport : (u (n + 1) i').comp eb.toBialgHom = (t n).comp (u n i) := by
        apply BialgHom.ext
        intro x
        apply (X (n + 1)).adjointInjective
        have h₁ := DFunLike.congr_fun (hu (n + 1) i') (e x)
        have h₂ := DFunLike.congr_fun hFactor x
        have h₃ := DFunLike.congr_fun (hu n i) x
        have h₄ := DFunLike.congr_fun hSquare (u n i x)
        exact h₁.trans (h₂.trans ((congrArg r h₃.symm).trans h₄.symm))
      refine ⟨i', ?_⟩
      exact coveredSimpleFactorRange_eq
        (j n i) (j (n + 1) i') (hj n i) (hj (n + 1) i')
        (u n i) (u (n + 1) i') (X n).covering (X (n + 1)).covering (l n i) (l (n + 1) i')
        (hl n i) (hl (n + 1) i') (t n) (p n) (hCart n) eb hTransport (v n) (v (n + 1)) (hV n)
  let ε (n : ℕ) (i : I n) : S n i →ₐ[k] k :=
    (Bialgebra.counitAlgHom k (U n i)).comp (m n i).symm.toAlgHom
  have hChart (n : ℕ) : ∃ K : (⨂[k] i, S n i) ≃ₐ[k] (X n).cover,
      (v n : (X n).cover →ₐ[k] R).comp K.toAlgHom =
        finiteTensorLift (R := k) (A := fun i => ↥(S n i)) (fun i => (S n i).val) := by
    as_aux_lemma =>
      let vAlg : (X n).cover →ₐ[k] R := v n
      let lAlg (i : I n) : U n i →ₐ[k] (X n).cover := l n i
      exact finiteTensorChart_of_factorEquivs (k := k) (C := R) (I := I n) (P := (X n).cover) (U := U n)
        vAlg lAlg (hlBij n) (S n) (m n) (fun _ _ => rfl)
  choose K hTensor using hChart
  have hTensorInj (n : ℕ) : Injective (finiteTensorLift (R := k) (A := fun i => ↥(S n i))
      (fun i => (S n i).val)) := by
    as_aux_lemma =>
      have hInj : Injective ((v n : (X n).cover →ₐ[k] R).comp (K n).toAlgHom) :=
        (hVInj n).comp (K n).injective
      exact (congrArg (fun f : (⨂[k] i, S n i) →ₐ[k] R => Injective f) (hTensor n)).mp hInj
  have hTensorAll (x : R) : ∃ n y, finiteTensorLift (R := k) (A := fun i => ↥(S n i))
      (fun i => (S n i).val) y = x := by
    as_aux_lemma =>
      obtain ⟨n, y, rfl⟩ := hAll x
      refine ⟨n, (K n).symm y, ?_⟩
      exact (AlgHom.congr_fun (hTensor n) ((K n).symm y)).symm.trans
        (congrArg (v n) ((K n).apply_symm_apply y))
  have hModel (n : ℕ) (i : I n) : ∃ G' : SimplyConnectedSimpleGroupCoordinates k,
      letI := G'.ring
      letI := G'.hopf
      Nonempty (G'.carrier ≃ₐ[k] S n i) := ⟨G n i, ⟨m n i⟩⟩
  exact ⟨⟨I, inferInstance, inferInstance, S, hS, ε, hTensorInj, hTensorAll, hModel⟩⟩

/-- The marked universal covers exhaust the semisimple factor with canonical
multiplication from its actual simply connected simple factors. -/
theorem exists_semisimpleTensorCoordinates_of_markedCovers
    (X : ∀ n, MarkedSemisimpleStageData b Marked n) :
    letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
    letI : ∀ n, HopfAlgebra k (X n).adjoint := fun n => (X n).adjointHopf
    letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
    letI : ∀ n, HopfAlgebra k (X n).cover := fun n => (X n).coverHopf
    ∀ (t : ∀ n, (X n).adjoint →ₐc[k] (X (n + 1)).adjoint)
      (p : ∀ n, (X n).cover →ₐc[k] (X (n + 1)).cover)
      (v : ∀ n, (X n).cover →ₐc[k] R),
      (∀ n, (X n).HasAdjointTransition (X (n + 1)) (t n)) →
      (∀ n, (p n).comp (X n).covering = (X (n + 1)).covering.comp (t n)) →
      (∀ n, (v (n + 1)).comp (p n) = v n) →
      (∀ n, Injective (v n)) → (∀ x : R, ∃ n y, v n y = x) →
      Nonempty (SemisimpleTensorCoordinates k R) := by
  letI : ∀ n, CommRing (X n).adjoint := fun n => (X n).adjointRing
  letI : ∀ n, HopfAlgebra k (X n).adjoint := fun n => (X n).adjointHopf
  letI : ∀ n, CommRing (X n).cover := fun n => (X n).coverRing
  letI : ∀ n, HopfAlgebra k (X n).cover := fun n => (X n).coverHopf
  intro t p v hAdj hCart hV hVInj hAll
  obtain ⟨Y⟩ := exists_semisimpleTensorStageProducts_of_markedCovers X t p v hAdj hCart hV hVInj hAll
  letI := Y.finite
  letI := Y.decEq
  exact SemisimpleTensorCoordinates.of_embeddedStages Y.subalgebra
    (EmbeddedFactor.isFiniteSupportTensor Y.subalgebra Y.survives Y.augmentation Y.tensorInjective Y.exhaustive)
    Y.factorModel


end MarkedTower

end

end EValuesFactorization
