import EValuesFactorization.HeightOneRamification
import EValuesFactorization.PrimeLocalizationStageUnion
import EValuesFactorization.SplitStageAbelianGalois
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Compatible extensions of height-one primes in factorial split exhaustions. -/

namespace EValuesFactorization

namespace SplitValueStageExhaustion

variable {R : Type*} [CommRing R] [IsDomain R] (T : SplitValueStageExhaustion R)

private theorem exists_limit_height_one_prime_with
    (n : ℕ) (P : Ideal (T.stage n)) [P.IsPrime] (hp : P.height = 1)
    (property : (i : ℕ) → Ideal (T.stage i) → Prop) (hP : property n P)
    (extend : ∀ (i : ℕ) (q : Ideal (T.stage i)) [q.IsPrime], q.height = 1 → property i q →
      ∃ r : Ideal (T.stage (i + 1)), r.IsPrime ∧ r.height = 1 ∧ property (i + 1) r ∧
        r.comap (Subring.inclusion (T.monotone (Nat.le_succ i))) = q) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q.height = 1 ∧ Q.comap (T.stage n).subtype = P ∧
      ∀ m : ℕ, property (n + m) (Q.comap (T.stage (n + m)).subtype) := by
  classical
  let A (m : ℕ) := T.stage (n + m)
  have hA : Monotone A := fun _ _ h => T.monotone (Nat.add_le_add_left h n)
  let Pr (m : ℕ) := {Q : Ideal (A m) // Q.IsPrime ∧ Q.height = 1 ∧ property (n + m) Q}
  have next_exists (m : ℕ) (q : Pr m) :
      ∃ r : Pr (m + 1), r.val.comap (Subring.inclusion (hA (Nat.le_succ m))) = q.val := by
    letI : q.val.IsPrime := q.property.1
    obtain ⟨r, hr, hheight, hprop, hcomp⟩ := extend (n + m) q.val q.property.2.1 q.property.2.2
    exact ⟨⟨r, hr, hheight, hprop⟩, hcomp⟩
  let q : (m : ℕ) → Pr m :=
    Nat.rec ⟨P, inferInstance, hp, hP⟩ (fun m r => (next_exists m r).choose)
  have hstep (i : ℕ) : (q (i + 1)).val.comap (Subring.inclusion (hA (Nat.le_succ i))) = (q i).val :=
    (next_exists i (q i)).choose_spec
  have hcomp {i j : ℕ} (hij : i ≤ j) :
      (q j).val.comap (Subring.inclusion (hA hij)) = (q i).val := by
    induction j, hij using Nat.le_induction with
    | base =>
      have hId : Subring.inclusion (hA (le_refl i)) = RingHom.id (A i) :=
        RingHom.ext fun _ => Subtype.ext rfl
      rw [hId, Ideal.comap_id]
    | succ j hj ih =>
      have hmap : (Subring.inclusion (hA (Nat.le_succ j))).comp (Subring.inclusion (hA hj)) =
          Subring.inclusion (hA (Nat.le_succ_of_le hj)) := RingHom.ext fun _ => Subtype.ext rfl
      rw [← hmap, ← Ideal.comap_comap, hstep j, ih]
  have hcover (x : R) : ∃ m, x ∈ A m := by
    obtain ⟨m, hm⟩ := T.cover x
    exact ⟨m, T.monotone (Nat.le_add_left m n) hm⟩
  obtain ⟨Q, hQ, hheight, hQcomp⟩ := exists_limit_height_one_prime_of_compatible_stages
    A hA hcover (fun m => (q m).val) (fun m => (q m).property.1) (fun m => (q m).property.2.1) hcomp
  refine ⟨Q, hQ, hheight, hQcomp 0, fun m => ?_⟩
  rw [show Q.comap (T.stage (n + m)).subtype = (q m).val from hQcomp m]
  exact (q m).property.2.2

/-- Every height-one prime in a finite stage extends to the union with its original contraction. -/
theorem exists_limit_height_one_prime_over
    (n : ℕ) (P : Ideal (T.stage n)) [P.IsPrime] (hp : P.height = 1) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q.height = 1 ∧ Q.comap (T.stage n).subtype = P := by
  obtain ⟨Q, hQ, hheight, hcomp, _⟩ := T.exists_limit_height_one_prime_with n P hp
    (fun _ _ => True) trivial (fun i q _ hq _ => by
      let f := Subring.inclusion (T.monotone (Nat.le_succ i))
      have hf : Function.Injective f := fun _ _ h =>
        Subtype.ext (congrArg (fun z : T.stage (i + 1) => (z : R)) h)
      obtain ⟨hunit, _, hcommon⟩ := (T.adjacent i).divisorInputs
      obtain ⟨r, hr, hheight, hcomp⟩ := exists_height_one_prime_over_of_split f hf hunit hcommon q hq
      exact ⟨r, hr, hheight, trivial, hcomp⟩)
  exact ⟨Q, hQ, hheight, hcomp⟩

/-- The extension of a stage prime can be taken below an ambient prime. -/
theorem exists_limit_height_one_prime_over_le (Q : Ideal R) [Q.IsPrime]
    (n : ℕ) (P : Ideal (T.stage n)) [P.IsPrime] (hp : P.height = 1)
    (hPQ : P ≤ Q.comap (T.stage n).subtype) :
    ∃ J : Ideal R, J.IsPrime ∧ J.height = 1 ∧ J ≤ Q ∧ J.comap (T.stage n).subtype = P := by
  obtain ⟨J, hJ, hheight, hcomp, hle⟩ := T.exists_limit_height_one_prime_with n P hp
    (fun i q => q ≤ Q.comap (T.stage i).subtype) hPQ (fun i q _ hq hqle => by
      let f := Subring.inclusion (T.monotone (Nat.le_succ i))
      have hf : Function.Injective f := fun _ _ h =>
        Subtype.ext (congrArg (fun z : T.stage (i + 1) => (z : R)) h)
      obtain ⟨_, _, hcommon⟩ := (T.adjacent i).divisorInputs
      exact exists_height_one_prime_over_of_split_le f hf hcommon q hq
        (Q.comap (T.stage (i + 1)).subtype) hqle)
  refine ⟨J, hJ, hheight, fun x hx => ?_, hcomp⟩
  obtain ⟨m, hm⟩ := T.cover x
  let a : T.stage (n + m) := ⟨x, T.monotone (Nat.le_add_left m n) hm⟩
  exact hle m (show a ∈ J.comap (T.stage (n + m)).subtype from hx)

private theorem comap_height_one_of_nonzero (Q : Ideal R) [Q.IsPrime] (hQ : Q.height = 1)
    (m : ℕ) (hne : Q.comap (T.stage m).subtype ≠ ⊥) : (Q.comap (T.stage m).subtype).height = 1 := by
  have hmin := ((height_eq_one_iff_minimal_nonzero Q).mp hQ).2
  let C := Q.comap (T.stage m).subtype
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff C).mp hne
  obtain ⟨p, hp, _, hpc⟩ := exists_prime_dvd_mem (show C.IsPrime from inferInstance) ha ha0
  let P : Ideal (T.stage m) := Ideal.span {p}
  letI : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hP := height_span_singleton_of_prime hp
  obtain ⟨J, hJ, hJheight, hJQ, hJcomp⟩ := T.exists_limit_height_one_prime_over_le Q m P hP
    ((Ideal.span_singleton_le_iff_mem C).mpr hpc)
  letI : J.IsPrime := hJ
  have hJne := ((height_eq_one_iff_minimal_nonzero J).mp hJheight).1
  rw [← hmin J hJ hJQ hJne, hJcomp]
  exact hP

private theorem comap_ne_bot_of_mem (Q : Ideal R) (n m : ℕ) (hm : n ≤ m)
    (hne : Q.comap (T.stage n).subtype ≠ ⊥) : Q.comap (T.stage m).subtype ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff (Q.comap (T.stage n).subtype)).mp hne
  refine (Submodule.ne_bot_iff _).mpr ⟨Subring.inclusion (T.monotone hm) a, ha, ?_⟩
  exact fun h => ha0 (Subtype.ext (congrArg (fun z : T.stage m => (z : R)) h))

/-- An ambient height-one prime contracts to height one at every sufficiently large stage. -/
theorem eventually_comap_height_one (Q : Ideal R) [Q.IsPrime] (hQ : Q.height = 1) :
    ∃ n : ℕ, ∀ m ≥ n, (Q.comap (T.stage m).subtype).height = 1 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff Q).mp ((height_eq_one_iff_minimal_nonzero Q).mp hQ).1
  obtain ⟨n, hn⟩ := T.cover x
  have hne : Q.comap (T.stage n).subtype ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨⟨x, hn⟩, hx, fun h => hx0 (congrArg Subtype.val h)⟩
  exact ⟨n, fun m hm => T.comap_height_one_of_nonzero Q hQ m (T.comap_ne_bot_of_mem Q n m hm hne)⟩

private theorem subringAtPrimeInclusion_irreducible (Q : Ideal R) [Q.IsPrime] (i : ℕ)
    (hi : (Q.comap (T.stage i).subtype).height = 1)
    (hj : (Q.comap (T.stage (i + 1)).subtype).height = 1)
    [IsDiscreteValuationRing (subringAtPrime (T.stage i) Q)]
    [IsDiscreteValuationRing (subringAtPrime (T.stage (i + 1)) Q)]
    {x : subringAtPrime (T.stage i) Q} (hx : Irreducible x) :
    Irreducible (subringAtPrimeInclusion (T.monotone (Nat.le_succ i)) Q x) := by
  let A := T.stage i
  let B := T.stage (i + 1)
  let f := Subring.inclusion (T.monotone (Nat.le_succ i))
  let g := subringAtPrimeInclusion (T.monotone (Nat.le_succ i)) Q
  let P := Q.comap A.subtype
  let P' := Q.comap B.subtype
  obtain ⟨p, hp, hpP⟩ := exists_prime_span_singleton_of_height_one P hi
  obtain ⟨q, hq, hqP⟩ := exists_prime_span_singleton_of_height_one P' hj
  have hpL : Irreducible (algebraMap A (subringAtPrime A Q) p) :=
    irreducible_localize_squarefree_of_prime_dvd hp hp.squarefree dvd_rfl P hpP.symm
  have hdiv : q ∣ f p := by
    apply (Ideal.mem_span_singleton (y := q)).mp
    rw [hqP]
    exact (show p ∈ P from hpP.symm ▸ Ideal.subset_span (by simp))
  have hsq := (T.adjacent i).divisorInputs.2.1 p hp.irreducible
  have hpU : Irreducible (g (algebraMap A (subringAtPrime A Q) p)) := by
    rw [show g (algebraMap A (subringAtPrime A Q) p) = algebraMap B (subringAtPrime B Q) (f p)
      from subringAtPrimeInclusion_algebraMap _ Q p]
    exact irreducible_localize_squarefree_of_prime_dvd hq hsq hdiv P' hqP.symm
  exact ((IsDiscreteValuationRing.associated_of_irreducible _ hpL hx).map g).irreducible hpU

private theorem irreducible_and_associated_pow_at_limit (hN : ∀ i, IsNoetherianRing (T.stage i))
    (Q : Ideal R) [Q.IsPrime] (n : ℕ) (hn : ∀ i ≥ n, (Q.comap (T.stage i).subtype).height = 1)
    (x : subringAtPrime (T.stage n) Q) (hx : Irreducible x) :
    let π := subringAtPrimeMap (T.stage n) Q x
    Irreducible π ∧ ∀ {y : Localization.AtPrime Q}, y ≠ 0 → ∃ m : ℕ, Associated (π ^ m) y := by
  have hD (i : ℕ) (hi : n ≤ i) : IsDiscreteValuationRing (subringAtPrime (T.stage i) Q) := by
    letI := hN i
    exact EValuesFactorization.isDVR_at_height_one _ (hn i hi)
  let π := subringAtPrimeMap (T.stage n) Q x
  let πstage (i : ℕ) (hi : n ≤ i) : subringAtPrime (T.stage i) Q :=
    subringAtPrimeInclusion (T.monotone hi) Q x
  have hπmap (i : ℕ) (hi : n ≤ i) : subringAtPrimeMap (T.stage i) Q (πstage i hi) = π :=
    RingHom.congr_fun (subringAtPrimeMap_comp (T.monotone hi) Q) x
  have hπstage (i : ℕ) (hi : n ≤ i) : Irreducible (πstage i hi) := by
    induction i, hi using Nat.le_induction with
    | base =>
      rwa [show πstage n le_rfl = x from subringAtPrimeMap_injective _ Q (hπmap n le_rfl)]
    | succ i hi ih =>
      letI := hD i hi
      letI := hD (i + 1) (Nat.le_succ_of_le hi)
      let step := subringAtPrimeInclusion (T.monotone (Nat.le_succ i)) Q
      have hstep : step (πstage i hi) = πstage (i + 1) (Nat.le_succ_of_le hi) := by
        apply subringAtPrimeMap_injective _ Q
        exact (RingHom.congr_fun (subringAtPrimeMap_comp (T.monotone (Nat.le_succ i)) Q) _).trans
          ((hπmap i hi).trans (hπmap (i + 1) (Nat.le_succ_of_le hi)).symm)
      rw [← hstep]
      exact T.subringAtPrimeInclusion_irreducible Q i (hn i hi) (hn _ (Nat.le_succ_of_le hi)) ih
  let B (i : ℕ) := (subringAtPrimeMap (T.stage (n + i)) Q).range
  let e (i : ℕ) : subringAtPrime (T.stage (n + i)) Q ≃+* B i := by
    let f := subringAtPrimeMap (T.stage (n + i)) Q
    exact RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => subringAtPrimeMap_injective _ Q (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hB : Monotone B := by
    rintro i j hij _ ⟨y, rfl⟩
    let h := T.monotone (Nat.add_le_add_left hij n)
    exact ⟨subringAtPrimeInclusion h Q y, RingHom.congr_fun (subringAtPrimeMap_comp h Q) y⟩
  have hcover (x : Localization.AtPrime Q) : ∃ i, x ∈ B i := by
    obtain ⟨i, hi, y, hy⟩ := subringAtPrimeMap_cover T.stage T.monotone T.cover Q n x
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact ⟨j, y, hy⟩
  have hmem (i : ℕ) : π ∈ B i :=
    ⟨πstage _ (Nat.le_add_right n i), hπmap _ (Nat.le_add_right n i)⟩
  refine irreducible_and_associated_pow_of_stable_uniformizer B hB hcover (fun i => ?_) π hmem (fun i => ?_)
  · letI := hD _ (Nat.le_add_right n i)
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (e i)
  · have h := (MulEquiv.irreducible_iff (e i).toMulEquiv).mpr (hπstage _ (Nat.le_add_right n i))
    change Irreducible (e i (πstage _ (Nat.le_add_right n i))) at h
    rwa [show e i (πstage _ (Nat.le_add_right n i)) = ⟨π, hmem i⟩ from
      Subtype.ext (hπmap _ (Nat.le_add_right n i))] at h

/-- A height-one localization of the union is a DVR. -/
theorem isDVR_at_height_one (hN : ∀ i, IsNoetherianRing (T.stage i))
    (Q : Ideal R) [Q.IsPrime] (hQ : Q.height = 1) : IsDiscreteValuationRing (Localization.AtPrime Q) := by
  obtain ⟨n, hn⟩ := T.eventually_comap_height_one Q hQ
  letI : IsNoetherianRing (T.stage n) := hN n
  letI : IsDiscreteValuationRing (subringAtPrime (T.stage n) Q) :=
    EValuesFactorization.isDVR_at_height_one _ (hn n le_rfl)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (subringAtPrime (T.stage n) Q)
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨subringAtPrimeMap _ Q π, T.irreducible_and_associated_pow_at_limit hN Q n hn π hπ⟩

/-- The map from a stage local ring at a height-one contraction preserves uniformizers. -/
theorem subringAtPrimeMap_irreducible (hN : ∀ i, IsNoetherianRing (T.stage i))
    (Q : Ideal R) [Q.IsPrime] (hQ : Q.height = 1) (n : ℕ)
    (hn : (Q.comap (T.stage n).subtype).height = 1)
    {x : subringAtPrime (T.stage n) Q} (hx : Irreducible x) :
    Irreducible (subringAtPrimeMap (T.stage n) Q x) := by
  have hne := ((height_eq_one_iff_minimal_nonzero (Q.comap (T.stage n).subtype)).mp hn).1
  exact (T.irreducible_and_associated_pow_at_limit hN Q n
    (fun m hm => T.comap_height_one_of_nonzero Q hQ m (T.comap_ne_bot_of_mem Q n m hm hne)) x hx).1

/-- A prime element in a finite stage becomes a uniformizer at a height-one prime of the union. -/
theorem exists_height_one_prime_uniformizer (hN : ∀ i, IsNoetherianRing (T.stage i))
    (n : ℕ) {p : T.stage n} (hp : Prime p) :
    ∃ Q : PrimeSpectrum R, Q.asIdeal.height = 1 ∧ Q.asIdeal.comap (T.stage n).subtype = Ideal.span {p} ∧
      Irreducible (algebraMap R (Localization.AtPrime Q.asIdeal) (p : R)) := by
  let P : Ideal (T.stage n) := Ideal.span {p}
  letI : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  obtain ⟨Q, hQ, hQheight, hcomp⟩ := T.exists_limit_height_one_prime_over n P (height_span_singleton_of_prime hp)
  letI : Q.IsPrime := hQ
  have hn : (Q.comap (T.stage n).subtype).height = 1 := hcomp.symm ▸ height_span_singleton_of_prime hp
  letI := hN n
  letI : IsDiscreteValuationRing (subringAtPrime (T.stage n) Q) := EValuesFactorization.isDVR_at_height_one _ hn
  have hpL := irreducible_localize_squarefree_of_prime_dvd hp hp.squarefree dvd_rfl _ hcomp
  have h := T.subringAtPrimeMap_irreducible hN Q hQheight n hn hpL
  rw [subringAtPrimeMap_algebraMap] at h
  exact ⟨⟨Q, hQ⟩, hQheight, hcomp, h⟩

/-- The normalized additive valuation on the union restricts to the stage valuation. -/
theorem subringAtPrimeMap_addVal (hN : ∀ i, IsNoetherianRing (T.stage i))
    (Q : Ideal R) [Q.IsPrime] (hQ : Q.height = 1) (n : ℕ)
    (hn : (Q.comap (T.stage n).subtype).height = 1)
    [IsDiscreteValuationRing (subringAtPrime (T.stage n) Q)]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] (x : subringAtPrime (T.stage n) Q) :
    IsDiscreteValuationRing.addVal _ (subringAtPrimeMap (T.stage n) Q x) =
      IsDiscreteValuationRing.addVal _ x := by
  let f := subringAtPrimeMap (T.stage n) Q
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (subringAtPrime (T.stage n) Q)
  have hfπ := T.subringAtPrimeMap_irreducible hN Q hQ n hn hπ
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπ
  obtain ⟨u, hu⟩ := hm.symm
  have hx' : x = u * π ^ m := hu.symm.trans (mul_comm _ _)
  have hfx : f x = ((Units.map f.toMonoidHom u : (Localization.AtPrime Q)ˣ) : Localization.AtPrime Q) * f π ^ m := by
    rw [hx', map_mul, map_pow]
    rfl
  exact (IsDiscreteValuationRing.addVal_def (f x) (Units.map f.toMonoidHom u) hfπ m hfx).trans
    (IsDiscreteValuationRing.addVal_def x u hπ m hx').symm

/-- The DVR statement is preserved by any localization of the union. -/
theorem localization_isDVR_at_height_one (hN : ∀ i, IsNoetherianRing (T.stage i))
    {S : Type*} [CommRing S] [IsDomain S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (Q : Ideal S) [Q.IsPrime] (hQ : Q.height = 1) : IsDiscreteValuationRing (Localization.AtPrime Q) := by
  let P := Q.comap (algebraMap R S)
  letI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    T.isDVR_at_height_one hN P ((IsLocalization.height_comap M Q).trans hQ)
  letI : IsLocalization.AtPrime (Localization.AtPrime Q) P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ Q
  let e : Localization.AtPrime P ≃ₐ[R] Localization.AtPrime Q := IsLocalization.algEquiv P.primeCompl _ _
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.toRingEquiv

end SplitValueStageExhaustion

end EValuesFactorization
