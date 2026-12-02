import EValuesFactorization.DivisorStageTransitions
import EValuesFactorization.SequentialSplitDivisorLimit

/-! The stage fraction-unit quotients exhaust the fraction-unit quotient of the union. -/

noncomputable section

namespace EValuesFactorization

section PresentedLimit

variable {G D : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, AddCommGroup (D n)]
  {H : Type*} [AddCommGroup H]
  (t : ∀ i j, i ≤ j → D i →+ D j) [DirectedSystem D (fun i j h => t i j h)]
  (s : ∀ i j, i ≤ j → G i →+ G j)
  (p : ∀ n, G n →+ D n) (hp : ∀ n, Function.Surjective (p n))
  (g : ∀ n, G n →+ H) (hker : ∀ n, (p n).ker ≤ (g n).ker)
  (hpcomp : ∀ i j (h : i ≤ j) x, p j (s i j h x) = t i j h (p i x))
  (hgcomp : ∀ i j (h : i ≤ j) x, g j (s i j h x) = g i x)

private def presentedStageMap (n : ℕ) : D n →+ H :=
  (p n).liftOfSurjective (hp n) ⟨g n, hker n⟩

private theorem presentedStageMap_apply (n : ℕ) (x : G n) :
    presentedStageMap p hp g hker n (p n x) = g n x := by
  rw [presentedStageMap, AddMonoidHom.liftOfSurjective]
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

omit [DirectedSystem D (fun i j h => t i j h)] in
include hpcomp hgcomp in
private theorem presentedStageMap_compatible (i j : ℕ) (h : i ≤ j) (d : D i) :
    presentedStageMap p hp g hker j (t i j h d) = presentedStageMap p hp g hker i d := by
  obtain ⟨x, rfl⟩ := hp i d
  rw [← hpcomp, presentedStageMap_apply, presentedStageMap_apply, hgcomp]

private def presentedLimitMap : AddCommGroup.DirectLimit D t →+ H :=
  AddCommGroup.DirectLimit.lift D t H (presentedStageMap p hp g hker)
    (presentedStageMap_compatible t s p hp g hker hpcomp hgcomp)

omit [DirectedSystem D (fun i j h => t i j h)] in
private theorem presentedLimitMap_of (n : ℕ) (x : G n) :
    presentedLimitMap t s p hp g hker hpcomp hgcomp
        (AddCommGroup.DirectLimit.of D t n (p n x)) = g n x := by
  rw [presentedLimitMap, AddCommGroup.DirectLimit.lift_of, presentedStageMap_apply]

/-- Compatible surjective stage presentations give the ambient presentation if their images
cover and every relation that holds in the ambient presentation holds at some later stage. -/
def sequentialPresentedLimitEquiv
    (hcover : ∀ y : H, ∃ n x, g n x = y)
    (hdesc : ∀ i x, g i x = 0 → ∃ (j : ℕ) (h : i ≤ j), p j (s i j h x) = 0) :
    AddCommGroup.DirectLimit D t ≃+ H := by
  let f := presentedLimitMap t s p hp g hker hpcomp hgcomp
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i d =>
      intro hz
      obtain ⟨x, rfl⟩ := hp i d
      change presentedLimitMap t s p hp g hker hpcomp hgcomp
        (AddCommGroup.DirectLimit.of D t i (p i x)) = 0 at hz
      rw [presentedLimitMap_of] at hz
      obtain ⟨j, h, hzero⟩ := hdesc i x hz
      rw [← AddCommGroup.DirectLimit.of_f h (p i x), ← hpcomp, hzero, map_zero]
  · intro y
    obtain ⟨n, x, rfl⟩ := hcover y
    exact ⟨AddCommGroup.DirectLimit.of D t n (p n x),
      presentedLimitMap_of t s p hp g hker hpcomp hgcomp n x⟩

omit [DirectedSystem D (fun i j h => t i j h)] in
@[simp] theorem sequentialPresentedLimitEquiv_of
    (hcover : ∀ y : H, ∃ n x, g n x = y)
    (hdesc : ∀ i x, g i x = 0 → ∃ (j : ℕ) (h : i ≤ j), p j (s i j h x) = 0)
    (n : ℕ) (x : G n) :
    sequentialPresentedLimitEquiv t s p hp g hker hpcomp hgcomp hcover hdesc
        (AddCommGroup.DirectLimit.of D t n (p n x)) = g n x :=
  presentedLimitMap_of t s p hp g hker hpcomp hgcomp n x

end PresentedLimit

section FractionMaps

variable {E : Type*} [CommRing E] [IsDomain E]
  (S : ℕ → Subring E) (hS : Monotone S)
  (F : Type*) [Field F] [Algebra E F] [IsFractionRing E F]

/-- The extension to fraction fields of a nested stage inclusion. -/
def nestedStageFractionMap (i j : ℕ) (hij : i ≤ j) :
    FractionRing (S i) →+* FractionRing (S j) :=
  IsFractionRing.lift
    (g := (algebraMap (S j) (FractionRing (S j))).comp (Subring.inclusion (hS hij)))
    ((IsFractionRing.injective (S j) (FractionRing (S j))).comp
      (show Function.Injective (Subring.inclusion (hS hij)) from fun _ _ h =>
        Subtype.ext (congrArg (fun a : S j => (a : E)) h)))

@[simp] theorem nestedStageFractionMap_algebraMap (i j : ℕ) (hij : i ≤ j) (a : S i) :
    nestedStageFractionMap S hS i j hij (algebraMap (S i) (FractionRing (S i)) a) =
      algebraMap (S j) (FractionRing (S j)) (Subring.inclusion (hS hij) a) :=
  IsFractionRing.lift_algebraMap _ _

/-- The extension of a stage inclusion to the ambient fraction field. -/
def nestedAmbientFractionMap (n : ℕ) : FractionRing (S n) →+* F :=
  IsFractionRing.lift (g := (algebraMap E F).comp (S n).subtype)
    ((IsFractionRing.injective E F).comp Subtype.val_injective)

@[simp] theorem nestedAmbientFractionMap_algebraMap (n : ℕ) (a : S n) :
    nestedAmbientFractionMap S F n (algebraMap (S n) (FractionRing (S n)) a) =
      algebraMap E F (a : E) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] theorem nestedStageFractionMap_self (n : ℕ) (x : FractionRing (S n)) :
    nestedStageFractionMap S hS n n le_rfl x = x := by
  have he : nestedStageFractionMap S hS n n le_rfl = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := S n)
    intro a
    rw [nestedStageFractionMap_algebraMap, RingHom.id_apply]
    rfl
  rw [he, RingHom.id_apply]

theorem nestedStageFractionMap_comp (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k)
    (x : FractionRing (S i)) :
    nestedStageFractionMap S hS j k hjk (nestedStageFractionMap S hS i j hij x) =
      nestedStageFractionMap S hS i k (hij.trans hjk) x := by
  have he : (nestedStageFractionMap S hS j k hjk).comp (nestedStageFractionMap S hS i j hij) =
      nestedStageFractionMap S hS i k (hij.trans hjk) := by
    apply IsFractionRing.ringHom_ext (A := S i)
    intro a
    simp only [RingHom.comp_apply, nestedStageFractionMap_algebraMap]
    rfl
  exact DFunLike.congr_fun he x

theorem nestedAmbientFractionMap_comp (i j : ℕ) (hij : i ≤ j) (x : FractionRing (S i)) :
    nestedAmbientFractionMap S F j (nestedStageFractionMap S hS i j hij x) =
      nestedAmbientFractionMap S F i x := by
  have he : (nestedAmbientFractionMap S F j).comp (nestedStageFractionMap S hS i j hij) =
      nestedAmbientFractionMap S F i := by
    apply IsFractionRing.ringHom_ext (A := S i)
    intro a
    simp only [RingHom.comp_apply, nestedStageFractionMap_algebraMap,
      nestedAmbientFractionMap_algebraMap]
    rfl
  exact DFunLike.congr_fun he x

variable (hcover : ∀ a : E, ∃ n, a ∈ S n)

include hS hcover in
/-- Every ambient fraction-field unit comes from a finite stage. -/
theorem nestedAmbientFractionMap_units_cover (x : Fˣ) :
    ∃ (n : ℕ) (y : (FractionRing (S n))ˣ), Units.map (nestedAmbientFractionMap S F n).toMonoidHom y = x := by
  obtain ⟨a, b, _, hx⟩ := IsFractionRing.div_surjective (A := E) (x : F)
  obtain ⟨i, ha⟩ := hcover a
  obtain ⟨j, hb⟩ := hcover b
  let n := max i j
  let a' : S n := ⟨a, hS (le_max_left i j) ha⟩
  let b' : S n := ⟨b, hS (le_max_right i j) hb⟩
  let y := algebraMap (S n) (FractionRing (S n)) a' /
    algebraMap (S n) (FractionRing (S n)) b'
  have hy : nestedAmbientFractionMap S F n y = (x : F) := by
    simpa only [y, map_div₀, nestedAmbientFractionMap_algebraMap] using hx
  have hne : y ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hy
    exact x.ne_zero hy.symm
  exact ⟨n, Units.mk0 y hne, Units.ext hy⟩

include hcover in
/-- A stage fraction that becomes an ambient integral unit is already an integral unit
at some later stage, since both the unit and its inverse lie in a common stage. -/
theorem nestedAmbientFractionMap_unit_descends (i : ℕ) (x : (FractionRing (S i))ˣ)
    (u : Eˣ) (hu : Units.map (algebraMap E F).toMonoidHom u =
      Units.map (nestedAmbientFractionMap S F i).toMonoidHom x) :
    ∃ (j : ℕ) (hij : i ≤ j) (v : (S j)ˣ),
      Units.map (algebraMap (S j) (FractionRing (S j))).toMonoidHom v =
        Units.map (nestedStageFractionMap S hS i j hij).toMonoidHom x := by
  obtain ⟨n, hn⟩ := hcover (u : E)
  obtain ⟨m, hm⟩ := hcover (↑u⁻¹ : E)
  let j := max i (max n m)
  have hij : i ≤ j := le_max_left _ _
  let v : (S j)ˣ :=
    ⟨⟨u, hS ((le_max_left n m).trans (le_max_right i _)) hn⟩,
      ⟨↑u⁻¹, hS ((le_max_right n m).trans (le_max_right i _)) hm⟩,
      Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  refine ⟨j, hij, v, Units.ext ?_⟩
  change algebraMap (S j) (FractionRing (S j)) (v : S j) =
    nestedStageFractionMap S hS i j hij (x : FractionRing (S i))
  apply (nestedAmbientFractionMap S F j).injective
  rw [nestedAmbientFractionMap_algebraMap, nestedAmbientFractionMap_comp]
  exact congrArg (fun w : Fˣ => (w : F)) hu

end FractionMaps


/-- The additive group presentation of the map on units. -/
def ringAdditiveUnitsMap {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    Additive Rˣ →+ Additive Tˣ :=
  MonoidHom.toAdditive (Units.map f.toMonoidHom)

/-- The subgroup of fraction-field units arising from units of the ring. -/
abbrev integralUnitSubgroup (R F : Type*) [CommRing R] [Field F] [Algebra R F] :
    AddSubgroup (Additive Fˣ) :=
  (ringAdditiveUnitsMap (algebraMap R F)).range

/-- Fraction-field units modulo the units of the domain, written additively. -/
abbrev FractionUnitQuotient (R F : Type*) [CommRing R] [Field F] [Algebra R F] :=
  Additive Fˣ ⧸ integralUnitSubgroup R F

section QuotientLimit

variable {E : Type*} [CommRing E] [IsDomain E]
  (S : ℕ → Subring E) (hS : Monotone S)
  (F : Type*) [Field F] [Algebra E F] [IsFractionRing E F]

local notation "K[" n "]" => FractionRing (S n)
local notation "U[" n "]" => Additive (K[n])ˣ
local notation "Q[" n "]" => FractionUnitQuotient (S n) (K[n])

private def nestedStageUnitMap (i j : ℕ) (h : i ≤ j) : U[i] →+ U[j] :=
  ringAdditiveUnitsMap (nestedStageFractionMap S hS i j h)

private def nestedStageUnitQuotientMk (n : ℕ) : U[n] →+ Q[n] :=
  QuotientAddGroup.mk' (integralUnitSubgroup (S n) (K[n]))

/-- Inclusions induce maps on the stage fraction-unit quotients. -/
def nestedStageFractionUnitQuotientMap (i j : ℕ) (h : i ≤ j) : Q[i] →+ Q[j] :=
  QuotientAddGroup.map (integralUnitSubgroup (S i) (K[i]))
    (integralUnitSubgroup (S j) (K[j])) (nestedStageUnitMap S hS i j h) (by
      intro x hx
      obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.mp hx
      apply AddMonoidHom.mem_range.mpr
      refine ⟨ringAdditiveUnitsMap (Subring.inclusion (hS h)) v, ?_⟩
      rw [← hv]
      exact Units.ext (nestedStageFractionMap_algebraMap S hS i j h
        ((Additive.toMul v : (S i)ˣ) : S i)).symm)

private theorem nestedStageFractionUnitQuotientMap_mk (i j : ℕ) (h : i ≤ j) (x : U[i]) :
    nestedStageFractionUnitQuotientMap S hS i j h (nestedStageUnitQuotientMk S i x) =
      nestedStageUnitQuotientMk S j (nestedStageUnitMap S hS i j h x) := rfl

instance nestedStageFractionUnitQuotient_directedSystem :
    DirectedSystem (fun n => Q[n]) (fun i j h => nestedStageFractionUnitQuotientMap S hS i j h) where
  map_self := by
    intro i d
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (integralUnitSubgroup (S i) (K[i])) d
    change nestedStageFractionUnitQuotientMap S hS i i le_rfl (nestedStageUnitQuotientMk S i x) =
      nestedStageUnitQuotientMk S i x
    rw [nestedStageFractionUnitQuotientMap_mk]
    exact congrArg (nestedStageUnitQuotientMk S i)
      (Units.ext (nestedStageFractionMap_self S hS i ((Additive.toMul x : (K[i])ˣ) : K[i])))
  map_map := by
    intro k j i hij hjk d
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (integralUnitSubgroup (S i) (K[i])) d
    change nestedStageFractionUnitQuotientMap S hS j k hjk
      (nestedStageFractionUnitQuotientMap S hS i j hij (nestedStageUnitQuotientMk S i x)) =
        nestedStageFractionUnitQuotientMap S hS i k (hij.trans hjk) (nestedStageUnitQuotientMk S i x)
    simp only [nestedStageFractionUnitQuotientMap_mk]
    exact congrArg (nestedStageUnitQuotientMk S k)
      (Units.ext (nestedStageFractionMap_comp S hS i j k hij hjk ((Additive.toMul x : (K[i])ˣ) : K[i])))

private def nestedAmbientUnitQuotientMap (n : ℕ) : U[n] →+ FractionUnitQuotient E F :=
  (QuotientAddGroup.mk' (integralUnitSubgroup E F)).comp
    (ringAdditiveUnitsMap (nestedAmbientFractionMap S F n))

private theorem nestedAmbientUnitQuotientMap_compatible (i j : ℕ) (h : i ≤ j) (x : U[i]) :
    nestedAmbientUnitQuotientMap S F j (nestedStageUnitMap S hS i j h x) =
      nestedAmbientUnitQuotientMap S F i x :=
  congrArg (QuotientAddGroup.mk' (integralUnitSubgroup E F))
    (Units.ext (nestedAmbientFractionMap_comp S hS F i j h ((Additive.toMul x : (K[i])ˣ) : K[i])))

private theorem nestedAmbientUnitQuotientMap_of_unit (i : ℕ) (x : U[i])
    (hx : x ∈ integralUnitSubgroup (S i) (K[i])) :
    nestedAmbientUnitQuotientMap S F i x = 0 := by
  obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.mp hx
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddMonoidHom.mem_range.mpr
  refine ⟨ringAdditiveUnitsMap (S i).subtype v, ?_⟩
  rw [← hv]
  exact Units.ext (nestedAmbientFractionMap_algebraMap S F i ((Additive.toMul v : (S i)ˣ) : S i)).symm

variable (hcover : ∀ a : E, ∃ n, a ∈ S n)

include hS hcover in
private theorem nestedAmbientUnitQuotientMap_cover (y : FractionUnitQuotient E F) :
    ∃ (i : ℕ) (x : U[i]), nestedAmbientUnitQuotientMap S F i x = y := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (integralUnitSubgroup E F) y
  obtain ⟨n, x, hx⟩ := nestedAmbientFractionMap_units_cover S hS F hcover (Additive.toMul u)
  exact ⟨n, Additive.ofMul x, congrArg (QuotientAddGroup.mk' (integralUnitSubgroup E F)) hx⟩

include hcover in
private theorem nestedAmbientUnitQuotientMap_descends (i : ℕ) (x : U[i])
    (hx : nestedAmbientUnitQuotientMap S F i x = 0) :
    ∃ (j : ℕ) (h : i ≤ j), nestedStageUnitMap S hS i j h x ∈ integralUnitSubgroup (S j) (K[j]) := by
  have hx' := (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.mp hx'
  obtain ⟨j, h, u, hu⟩ := nestedAmbientFractionMap_unit_descends S hS F hcover i
    (Additive.toMul x) (Additive.toMul v) hv
  exact ⟨j, h, AddMonoidHom.mem_range.mpr ⟨Additive.ofMul u, hu⟩⟩

set_option maxHeartbeats 850000 in
/-- For an exhaustive nested subring tower, the colimit of the stage fraction-unit quotients
is the fraction-unit quotient of the original ring. -/
def nestedFractionUnitQuotientLimitEquiv :
    AddCommGroup.DirectLimit (fun n => Q[n]) (nestedStageFractionUnitQuotientMap S hS) ≃+
      FractionUnitQuotient E F :=
  sequentialPresentedLimitEquiv (G := fun n => U[n]) (D := fun n => Q[n])
    (H := FractionUnitQuotient E F) (nestedStageFractionUnitQuotientMap S hS)
    (nestedStageUnitMap S hS) (nestedStageUnitQuotientMk S)
    (fun n => QuotientAddGroup.mk'_surjective (integralUnitSubgroup (S n) (K[n])))
    (nestedAmbientUnitQuotientMap S F)
    (fun n x hx => AddMonoidHom.mem_ker.mpr (nestedAmbientUnitQuotientMap_of_unit S F n x
      ((QuotientAddGroup.eq_zero_iff x).mp (AddMonoidHom.mem_ker.mp hx))))
    (fun i j h x => (nestedStageFractionUnitQuotientMap_mk S hS i j h x).symm)
    (nestedAmbientUnitQuotientMap_compatible S hS F)
    (nestedAmbientUnitQuotientMap_cover S hS F hcover)
    (fun i x hx => by
      obtain ⟨j, h, hj⟩ := nestedAmbientUnitQuotientMap_descends S hS F hcover i x hx
      exact ⟨j, h, (QuotientAddGroup.eq_zero_iff _).mpr hj⟩)

@[simp] theorem nestedFractionUnitQuotientLimitEquiv_of (i : ℕ) (x : U[i]) :
    nestedFractionUnitQuotientLimitEquiv S hS F hcover
        (AddCommGroup.DirectLimit.of (fun n => Q[n]) (nestedStageFractionUnitQuotientMap S hS)
          i (QuotientAddGroup.mk' (integralUnitSubgroup (S i) (K[i])) x)) =
      QuotientAddGroup.mk' (integralUnitSubgroup E F)
        (ringAdditiveUnitsMap (nestedAmbientFractionMap S F i) x) := by
  change nestedFractionUnitQuotientLimitEquiv S hS F hcover
    (AddCommGroup.DirectLimit.of (fun n => Q[n]) (nestedStageFractionUnitQuotientMap S hS)
      i (nestedStageUnitQuotientMk S i x)) =
    nestedAmbientUnitQuotientMap S F i x
  rw [nestedFractionUnitQuotientLimitEquiv, sequentialPresentedLimitEquiv_of]

end QuotientLimit

section DivisorLimit

variable {E : Type*} [CommRing E] [IsDomain E]
  (S : ℕ → Subring E) (hS : Monotone S) [∀ n, UniqueFactorizationMonoid (S n)]
  (F : Type*) [Field F] [Algebra E F] [IsFractionRing E F]

local notation "K[" n "]" => FractionRing (S n)
local notation "U[" n "]" => Additive (K[n])ˣ
local notation "Q[" n "]" => FractionUnitQuotient (S n) (K[n])
local notation "D[" n "]" => (PrimeAssociates (S n) →₀ ℤ)

/-- At each factorial stage the fraction-unit quotient is the free divisor group. -/
def nestedStageDivisorEquiv (i : ℕ) : Q[i] ≃+ D[i] :=
  (QuotientAddGroup.quotientAddEquivOfEq (fractionDivisor_ker (S i) (K[i])).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (fractionDivisor (S i) (K[i])) (fractionDivisor_surjective (S i) (K[i])))

@[simp] theorem nestedStageDivisorEquiv_mk (i : ℕ) (x : U[i]) :
    nestedStageDivisorEquiv S i (nestedStageUnitQuotientMk S i x) =
      fractionDivisor (S i) (K[i]) x := by
  change nestedStageDivisorEquiv S i (QuotientAddGroup.mk x) = _
  rw [nestedStageDivisorEquiv, AddEquiv.trans_apply]
  rfl

/-- The transition on stage divisors transported from the fraction-unit quotient. -/
def nestedDivisorStageMap (i j : ℕ) (h : i ≤ j) : D[i] →+ D[j] :=
  (nestedStageDivisorEquiv S j).toAddMonoidHom.comp
    ((nestedStageFractionUnitQuotientMap S hS i j h).comp
      (nestedStageDivisorEquiv S i).symm.toAddMonoidHom)

private theorem nestedStageDivisorEquiv_compatible (i j : ℕ) (h : i ≤ j) :
    (nestedStageDivisorEquiv S j).toAddMonoidHom.comp (nestedStageFractionUnitQuotientMap S hS i j h) =
      (nestedDivisorStageMap S hS i j h).comp (nestedStageDivisorEquiv S i) := by
  apply AddMonoidHom.ext
  intro x
  change _ = (nestedStageDivisorEquiv S j)
    (nestedStageFractionUnitQuotientMap S hS i j h
      ((nestedStageDivisorEquiv S i).symm (nestedStageDivisorEquiv S i x)))
  rw [AddEquiv.symm_apply_apply]
  rfl

instance nestedDivisorStage_directedSystem :
    DirectedSystem (fun n => D[n]) (fun i j h => nestedDivisorStageMap S hS i j h) where
  map_self := by
    intro i d
    change (nestedStageDivisorEquiv S i) (nestedStageFractionUnitQuotientMap S hS i i le_rfl
      ((nestedStageDivisorEquiv S i).symm d)) = d
    rw [DirectedSystem.map_self' (nestedStageFractionUnitQuotientMap S hS), AddEquiv.apply_symm_apply]
  map_map := by
    intro k j i hij hjk d
    simp only [nestedDivisorStageMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    rw [DirectedSystem.map_map' (nestedStageFractionUnitQuotientMap S hS) hij hjk]

/-- The transported transition is the usual map sending a prime to the divisor of its image. -/
theorem nestedDivisorStageMap_eq (i j : ℕ) (h : i ≤ j) :
    nestedDivisorStageMap S hS i j h =
      fractionDivisorTransition (Subring.inclusion (hS h))
        (nestedStageFractionMap S hS i j h) (nestedStageFractionMap_algebraMap S hS i j h) := by
  apply fractionDivisorTransition_unique
  intro x
  rw [← nestedStageDivisorEquiv_mk S i x]
  change (nestedStageDivisorEquiv S j) (nestedStageFractionUnitQuotientMap S hS i j h
    ((nestedStageDivisorEquiv S i).symm (nestedStageDivisorEquiv S i (nestedStageUnitQuotientMk S i x)))) = _
  rw [AddEquiv.symm_apply_apply, nestedStageFractionUnitQuotientMap_mk, nestedStageDivisorEquiv_mk]
  rfl

variable (hcover : ∀ a : E, ∃ n, a ∈ S n)

/-- The direct limit of factorial stage divisor groups is the fraction-unit quotient. -/
def nestedDivisorLimitEquivFractionUnitQuotient :
    AddCommGroup.DirectLimit (fun n => D[n]) (nestedDivisorStageMap S hS) ≃+
      FractionUnitQuotient E F :=
  (AddCommGroup.DirectLimit.congr (nestedStageDivisorEquiv S)
    (nestedStageDivisorEquiv_compatible S hS)).symm.trans
      (nestedFractionUnitQuotientLimitEquiv S hS F hcover)

@[simp] theorem nestedDivisorLimitEquivFractionUnitQuotient_of (i : ℕ) (x : U[i]) :
    nestedDivisorLimitEquivFractionUnitQuotient S hS F hcover
        (AddCommGroup.DirectLimit.of (fun n => D[n]) (nestedDivisorStageMap S hS)
          i (fractionDivisor (S i) (K[i]) x)) =
      QuotientAddGroup.mk' (integralUnitSubgroup E F)
        (ringAdditiveUnitsMap (nestedAmbientFractionMap S F i) x) := by
  rw [nestedDivisorLimitEquivFractionUnitQuotient, AddEquiv.trans_apply,
    AddCommGroup.DirectLimit.congr_symm_apply_of, ← nestedStageDivisorEquiv_mk S i x,
    AddEquiv.symm_apply_apply]
  exact nestedFractionUnitQuotientLimitEquiv_of S hS F hcover i x

include hcover in
/-- The countably infinite free basis of the ambient fraction-unit quotient, under the
nonunit, squarefree, and disjointness conditions on prime images at adjacent stages. -/
theorem nonempty_nestedFractionUnitQuotientEquivNat
    [∀ n, Countable (PrimeAssociates (S n))] [Infinite (PrimeAssociates (S 0))]
    (hnonunit : ∀ i (a : S i), Irreducible a →
      ¬ IsUnit (Subring.inclusion (hS (Nat.le_succ i)) a))
    (hsquarefree : ∀ i (a : S i), Irreducible a →
      Squarefree (Subring.inclusion (hS (Nat.le_succ i)) a))
    (hcommon : ∀ i {a b : S i} {p : S (i + 1)}, Irreducible a → Irreducible b → Irreducible p →
      p ∣ Subring.inclusion (hS (Nat.le_succ i)) a →
      p ∣ Subring.inclusion (hS (Nat.le_succ i)) b → Associated a b) :
    Nonempty (FractionUnitQuotient E F ≃+ (ℕ →₀ ℤ)) := by
  obtain ⟨e⟩ := nonempty_sequentialFinsuppDivisorLimitEquivNat (nestedDivisorStageMap S hS)
    (fun i => by
      rw [nestedDivisorStageMap_eq]
      exact exists_fractionDivisorTransition_freeComplement _
        (nestedStageFractionMap S hS i (i + 1) (Nat.le_succ i))
        (nestedStageFractionMap_algebraMap S hS i (i + 1) (Nat.le_succ i))
        (hnonunit i) (hsquarefree i) (hcommon i))
  exact ⟨(nestedDivisorLimitEquivFractionUnitQuotient S hS F hcover).symm.trans e⟩

end DivisorLimit
end EValuesFactorization
