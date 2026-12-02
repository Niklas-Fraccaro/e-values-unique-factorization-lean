import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Galois.Infinite

/-! Finite Kummer pairings for independent power classes. -/

noncomputable section

open scoped BigOperators DirectSum

namespace EValuesFactorization

section Annihilator

private def zmodDivisorEmbedding {d n : ℕ} (h : d ∣ n) : ZMod d →+ ZMod n :=
  ZMod.lift d ⟨(nsmulAddMonoidHom (n / d) : ZMod n →+ ZMod n).comp
    (Int.castAddHom (ZMod n)), by
      change (n / d) • (((d : ℕ) : ℤ) : ZMod n) = 0
      rw [Int.cast_natCast, nsmul_eq_mul, ← Nat.cast_mul, Nat.div_mul_cancel h, ZMod.natCast_self]⟩

private theorem zmodDivisorEmbedding_intCast {d n : ℕ} (h : d ∣ n) (z : ℤ) :
    zmodDivisorEmbedding h (z : ZMod d) = (n / d) • (z : ZMod n) :=
  ZMod.lift_coe d _ z

private theorem zmodDivisorEmbedding_injective {d n : ℕ} [NeZero n] (h : d ∣ n) :
    Function.Injective (zmodDivisorEmbedding h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [zmodDivisorEmbedding_intCast] at hx
  have hcast : ((((n / d : ℕ) : ℤ) * z : ℤ) : ZMod n) = 0 := by
    rwa [Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hcast
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mpr
  have hn := Nat.div_mul_cancel h
  have hne : n / d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hn
    exact (NeZero.ne n) hn.symm
  refine ⟨k, mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hne) ?_⟩
  have hn' : (((n / d : ℕ) : ℤ) * (d : ℤ)) = (n : ℤ) := by exact_mod_cast hn
  rw [← mul_assoc, hn']
  exact hk

/-- Characters into `ZMod n` separate points of finite abelian groups of exponent dividing `n`. -/
theorem exists_addHom_zmod_ne_zero_of_finite_exponent {G : Type*} [AddCommGroup G] [Finite G]
    (n : ℕ) [NeZero n] (hexp : ∀ x : G, n • x = 0) {x : G} (hx : x ≠ 0) :
    ∃ χ : G →+ ZMod n, χ x ≠ 0 := by
  classical
  obtain ⟨J, _, d, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have hnz : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  obtain ⟨i, hi⟩ : ∃ i : J, e x i ≠ 0 := by
    by_contra! h
    apply hnz
    apply DFinsupp.ext
    exact h
  let proj : (⨁ j, ZMod (d j)) →+ ZMod (d i) :=
    { toFun := fun y => y i
      map_zero' := rfl
      map_add' _ _ := rfl }
  let y := e.symm (DirectSum.of (fun j => ZMod (d j)) i 1)
  have he : e (n • y) = 0 := by rw [hexp, map_zero]
  have hp := congrArg (fun w : ⨁ j, ZMod (d j) => w i) he
  rw [map_nsmul] at hp
  change n • (e y) i = 0 at hp
  rw [show e y = DirectSum.of (fun j => ZMod (d j)) i 1 from e.apply_symm_apply _,
    DirectSum.of_eq_same, nsmul_eq_mul, mul_one] at hp
  have hdn := (ZMod.natCast_zmod_eq_zero_iff_dvd n (d i)).mp hp
  refine ⟨(zmodDivisorEmbedding hdn).comp (proj.comp e.toAddMonoidHom), ?_⟩
  intro hz
  change zmodDivisorEmbedding hdn (e x i) = 0 at hz
  exact hi (zmodDivisorEmbedding_injective hdn (hz.trans (map_zero _).symm))

private theorem zmodPi_hom_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (φ : (ι → ZMod n) →+ ZMod n) (x : ι → ZMod n) :
    φ x = ∑ i, φ (Pi.single i 1) * x i := by
  classical
  have hsum : (∑ i, Pi.single i (x i)) = x := by
    ext i
    simp [Pi.single_apply]
  have hterm (i : ι) : φ (Pi.single i (x i)) = φ (Pi.single i 1) * x i := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (x i)
    have hsingle : (Pi.single i (z : ZMod n) : ι → ZMod n) =
        z • (Pi.single i (1 : ZMod n) : ι → ZMod n) := by
      ext j
      by_cases h : i = j <;> simp [Pi.single_apply, h, zsmul_eq_mul]
    rw [← hz, hsingle, map_zsmul, zsmul_eq_mul, mul_comm]
  calc
    _ = φ (∑ i, Pi.single i (x i)) := congrArg φ hsum.symm
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hterm i

/-- A proper subgroup of a finite residue product has a nonzero annihilating weight vector. -/
theorem exists_zmodVector_annihilator {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (H : AddSubgroup (ι → ZMod n)) (hH : H ≠ ⊤) :
    ∃ c : ι → ZMod n, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i * x i = 0 := by
  classical
  let G := ι → ZMod n
  let p : G →+ G ⧸ H := QuotientAddGroup.mk' H
  obtain ⟨a, ha⟩ : ∃ a : G, a ∉ H := by
    by_contra! h
    exact hH (top_unique fun z _ => h z)
  have ha' : p a ≠ 0 := fun hz => ha ((QuotientAddGroup.eq_zero_iff a).mp hz)
  have hexp (y : G ⧸ H) : n • y = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    change n • p x = 0
    rw [← map_nsmul]
    have hzero : n • x = 0 := by
      funext i
      change n • (x i) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hzero, map_zero]
  obtain ⟨χ, hχ⟩ := exists_addHom_zmod_ne_zero_of_finite_exponent n hexp ha'
  let ψ := χ.comp p
  let c : ι → ZMod n := fun i => ψ (Pi.single i 1)
  refine ⟨c, ?_, ?_⟩
  · intro hz
    have hc := zmodPi_hom_eval ψ a
    change ψ a = ∑ i, c i * a i at hc
    rw [hz] at hc
    exact hχ (by simpa using hc)
  · intro x hx
    rw [← zmodPi_hom_eval ψ x]
    change χ (p x) = 0
    have hx' : p x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [hx', map_zero]

end Annihilator

section Kummer

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]
  {n : ℕ} [NeZero n]

/-- A finite family of units is independent modulo `n`th powers when the only residue
vector whose monomial is an `n`th power is zero. -/
def KummerPowerIndependent (n : ℕ) (a : ι → Kˣ) : Prop :=
  ∀ c : ι → ZMod n, (∃ b : Kˣ, b ^ n = ∏ i, a i ^ (c i).val) → c = 0

/-- Distinct integer basis coordinates give independent power classes for every
positive exponent. -/
theorem kummerPowerIndependent_of_basisCoordinates {J : Type*}
    (q : Additive Kˣ →+ (J →₀ ℤ)) (r : ι ↪ J) (a : ι → Kˣ)
    (hq : ∀ i, q (Additive.ofMul (a i)) = Finsupp.single (r i) 1) :
    KummerPowerIndependent n a := by
  classical
  intro c hc
  obtain ⟨b, hb⟩ := hc
  funext i
  change c i = 0
  let f : Additive Kˣ →+ ZMod n :=
    (Int.castAddHom (ZMod n)).comp ((Finsupp.applyAddHom (r i)).comp q)
  have hf (j : ι) : f (Additive.ofMul (a j)) = if j = i then 1 else 0 := by
    change ((q (Additive.ofMul (a j)) (r i) : ℤ) : ZMod n) = _
    simp [hq, Finsupp.single_apply, r.injective.eq_iff]
  have he : n • Additive.ofMul b = ∑ j, (c j).val • Additive.ofMul (a j) := by
    calc
      _ = Additive.ofMul (∏ j, a j ^ (c j).val) := congrArg Additive.ofMul hb
      _ = _ := rfl
  have hz := congrArg f he
  simp only [map_nsmul, map_sum, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    ZMod.natCast_zmod_val] at hz
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hf j, if_neg hj, mul_zero]) (by simp),
    hf i, if_pos rfl, mul_one] at hz
  exact hz.symm


/-- Independence of the radicands forces every tuple of radical multipliers to occur
as the action of an automorphism. -/
theorem finiteKummerCoordinates_surjective [IsGalois K L]
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hind : KummerPowerIndependent n a) (ζ : L) (hζ : ζ ^ n = 1)
    (χ : (L ≃ₐ[K] L) →* Multiplicative (ι → ZMod n))
    (hχ : ∀ σ i, σ (α i : L) = ζ ^ ((χ σ).toAdd i).val * (α i : L)) :
    Function.Surjective χ := by
  classical
  by_contra hn
  let ψ : Additive (L ≃ₐ[K] L) →+ (ι → ZMod n) := MonoidHom.toAdditive' χ
  have hproper : ψ.range ≠ ⊤ := by
    intro h
    apply hn
    intro z
    have hz : z.toAdd ∈ ψ.range := by rw [h]; trivial
    obtain ⟨σ, hσ⟩ := AddMonoidHom.mem_range.mp hz
    exact ⟨Additive.toMul σ, Multiplicative.toAdd.injective hσ⟩
  obtain ⟨c, hc, hann⟩ := exists_zmodVector_annihilator ψ.range hproper
  let w (i : ι) := (c i).val
  let z : L := ∏ i, (α i : L) ^ w i
  have hz : z ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ _
    have hmem : (χ σ).toAdd ∈ ψ.range :=
      AddMonoidHom.mem_range.mpr ⟨Additive.ofMul σ, rfl⟩
    have hs := hann (χ σ).toAdd hmem
    have hcast : ((∑ i, ((χ σ).toAdd i).val * w i : ℕ) : ZMod n) = 0 := by
      simpa only [w, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm] using hs
    have hp : ζ ^ (∑ i, ((χ σ).toAdd i).val * w i) = 1 := by
      obtain ⟨r, hr⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      rw [hr, pow_mul, hζ, one_pow]
    calc
      σ z = ∏ i, (ζ ^ ((χ σ).toAdd i).val * (α i : L)) ^ w i := by
        simp only [z, map_prod, map_pow, hχ]
      _ = ζ ^ (∑ i, ((χ σ).toAdd i).val * w i) * z := by
        simp only [mul_pow, Finset.prod_mul_distrib, z, ← pow_mul, Finset.prod_pow_eq_pow_sum]
      _ = z := by rw [hp, one_mul]
  rw [InfiniteGalois.fixedField_bot] at hz
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hz
  have hzb : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (α i).ne_zero
  have hbn : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb
    exact hzb hb.symm
  apply hc
  refine hind c ⟨Units.mk0 b hbn, ?_⟩
  apply Units.ext
  apply (algebraMap K L).injective
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_prod, map_pow, hb, map_prod]
  change (∏ i, (α i : L) ^ w i) ^ n =
    ∏ i, (algebraMap K L (a i : K)) ^ w i
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm (w i) n, pow_mul, hα]

omit [Fintype ι] [NeZero n] in
/-- Radical multipliers determine the automorphism when the radicals generate the extension. -/
theorem finiteKummerCoordinates_injective (α : ι → Lˣ) (ζ : L)
    (χ : (L ≃ₐ[K] L) →* Multiplicative (ι → ZMod n))
    (hχ : ∀ σ i, σ (α i : L) = ζ ^ ((χ σ).toAdd i).val * (α i : L))
    (hgen : IntermediateField.adjoin K (Set.range fun i => (α i : L)) = ⊤) :
    Function.Injective χ := by
  intro σ τ h
  let T : IntermediateField K L := ⊤
  have he : σ.toAlgHom.comp T.val = τ.toAlgHom.comp T.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin K hgen.symm
    rintro _ ⟨i, rfl⟩
    change σ (α i : L) = τ (α i : L)
    rw [hχ σ i, hχ τ i, h]
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun he ⟨x, by simp [T]⟩

private def nthRootMultiplier (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (σ : L ≃ₐ[K] L) (i : ι) : rootsOfUnity n L :=
  rootsOfUnity.mkOfPowEq (σ (α i : L) / (α i : L)) (by
    rw [div_pow, ← map_pow, hα, AlgEquiv.commutes]
    exact div_self ((map_ne_zero (algebraMap K L)).mpr (a i).ne_zero))

omit [Fintype ι] in
private theorem nthRootMultiplier_mul_radical (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (σ : L ≃ₐ[K] L) (i : ι) :
    (((nthRootMultiplier a α hα σ i : Lˣ) : L)) * (α i : L) = σ (α i : L) := by
  rw [nthRootMultiplier, rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ (α i).ne_zero]

private theorem automorphism_fixes_rootsOfUnity {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (σ : L ≃ₐ[K] L) (η : rootsOfUnity n L) :
    σ ((η : Lˣ) : L) = (η : Lˣ) := by
  have hp : (primitiveRoots n K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩
  have hη := rootsOfUnityEquivOfPrimitiveRoots_symm_apply
    (algebraMap K L).injective hp η
  rw [← hη, σ.commutes]

private def nthRootMultiplierHom {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K)) :
    (L ≃ₐ[K] L) →* (ι → rootsOfUnity n L) where
  toFun σ := nthRootMultiplier a α hα σ
  map_one' := by
    funext i
    apply rootsOfUnity.coe_injective
    change (((nthRootMultiplier a α hα 1 i : Lˣ) : L)) = 1
    rw [nthRootMultiplier, rootsOfUnity.coe_mkOfPowEq]
    exact div_self (α i).ne_zero
  map_mul' σ τ := by
    funext i
    apply rootsOfUnity.coe_injective
    let r := nthRootMultiplier a α hα
    change ((r (σ * τ) i : Lˣ) : L) = ((r σ i : Lˣ) : L) * ((r τ i : Lˣ) : L)
    apply mul_right_cancel₀ (α i).ne_zero
    rw [nthRootMultiplier_mul_radical, AlgEquiv.mul_apply,
      ← nthRootMultiplier_mul_radical a α hα τ i, map_mul,
      automorphism_fixes_rootsOfUnity hζ,
      ← nthRootMultiplier_mul_radical a α hα σ i, ← mul_assoc, mul_comm _ ((r σ i : Lˣ) : L)]

private def zmodRootsEquiv (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ n) :
    ZMod n ≃+ Additive (rootsOfUnity n L) :=
  hζ.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive

private theorem zmodRootsEquiv_val (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ n) (x : ZMod n) :
    ((((zmodRootsEquiv ζ hζ x).toMul : Lˣ) : L)) = (ζ : L) ^ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp only [zmodRootsEquiv, AddEquiv.trans_apply, hζ.zmodEquivZPowers_apply_coe_nat]
  rfl

/-- The characters of a finite radical family in residue coordinates for a chosen
primitive root of unity. -/
def finiteKummerCoordinates {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K)) :
    (L ≃ₐ[K] L) →* Multiplicative (ι → ZMod n) :=
  let η := hζ.map_of_injective (algebraMap K L).injective
  let e := zmodRootsEquiv (η.isUnit (NeZero.pos n)).unit (η.isUnit_unit (NeZero.pos n))
  let r := nthRootMultiplierHom hζ a α hα
  { toFun := fun σ => Multiplicative.ofAdd fun i => e.symm (Additive.ofMul (r σ i))
    map_one' := by
      apply Multiplicative.toAdd.injective
      funext i
      change e.symm (Additive.ofMul (r 1 i)) = 0
      rw [map_one r]
      exact map_zero e.symm
    map_mul' := by
      intro σ τ
      apply Multiplicative.toAdd.injective
      funext i
      change e.symm (Additive.ofMul (r (σ * τ) i)) =
        e.symm (Additive.ofMul (r σ i)) + e.symm (Additive.ofMul (r τ i))
      rw [map_mul r]
      exact map_add e.symm _ _ }

omit [Fintype ι] in
/-- Each coordinate acts on its radical by the corresponding power of the
chosen primitive root. -/
theorem finiteKummerCoordinates_apply {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (σ : L ≃ₐ[K] L) (i : ι) :
    σ (α i : L) = (algebraMap K L ζ) ^
      ((finiteKummerCoordinates hζ a α hα σ).toAdd i).val * (α i : L) := by
  let η := hζ.map_of_injective (algebraMap K L).injective
  let e := zmodRootsEquiv (η.isUnit (NeZero.pos n)).unit (η.isUnit_unit (NeZero.pos n))
  let r := nthRootMultiplier a α hα σ i
  have he : e ((finiteKummerCoordinates hζ a α hα σ).toAdd i) = Additive.ofMul r :=
    e.apply_symm_apply _
  have hv := congrArg (fun x : Additive (rootsOfUnity n L) => ((x.toMul : Lˣ) : L)) he
  change (((e ((finiteKummerCoordinates hζ a α hα σ).toAdd i)).toMul : Lˣ) : L) =
    ((r : Lˣ) : L) at hv
  rw [zmodRootsEquiv_val, IsUnit.unit_spec] at hv
  rw [hv, nthRootMultiplier_mul_radical]

/-- The Galois group of a finite extension generated by independent radicals is
the product of the chosen residue coordinate groups. -/
def finiteKummerEquiv [IsGalois K L] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hind : KummerPowerIndependent n a)
    (hgen : IntermediateField.adjoin K (Set.range fun i => (α i : L)) = ⊤) :
    (L ≃ₐ[K] L) ≃* Multiplicative (ι → ZMod n) :=
  MulEquiv.ofBijective (finiteKummerCoordinates hζ a α hα)
    ⟨finiteKummerCoordinates_injective α _ _ (finiteKummerCoordinates_apply hζ a α hα) hgen,
      finiteKummerCoordinates_surjective a α hα hind _
        ((hζ.map_of_injective (algebraMap K L).injective).pow_eq_one) _
        (finiteKummerCoordinates_apply hζ a α hα)⟩

section RadicalAdjoin

open Polynomial

/-- A field generated by finitely many radicals is a splitting field of the
product of their power polynomials when the base contains a primitive root. -/
theorem finiteRadical_isSplittingField {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hgen : IntermediateField.adjoin K (Set.range fun i => (α i : L)) = ⊤) :
    (∏ i, (X ^ n - C (a i : K))).IsSplittingField K L := by
  classical
  let p (i : ι) : K[X] := X ^ n - C (a i : K)
  change (∏ i, p i).IsSplittingField K L
  apply isSplittingField_iff_intermediateField.mpr
  constructor
  · apply splits_prod
    intro i _
    change (X ^ n - C (a i : K)).Splits (algebraMap K L)
    rw [← splits_id_iff_splits, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (hζ.map_of_injective (algebraMap K L).injective) (hα i)
  · have hp : (∏ i, p i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => X_pow_sub_C_ne_zero (NeZero.pos n) _
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨i, rfl⟩
    rw [mem_rootSet_of_ne hp, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [p, aeval_X_pow, hα i])

/-- Over a characteristic-zero base, a finite radical family as above
generates a Galois extension. -/
theorem finiteRadical_isGalois [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hgen : IntermediateField.adjoin K (Set.range fun i => (α i : L)) = ⊤) :
    IsGalois K L := by
  let p : K[X] := ∏ i, (X ^ n - C (a i : K))
  letI : p.IsSplittingField K L := finiteRadical_isSplittingField hζ a α hα hgen
  letI := Polynomial.IsSplittingField.finiteDimensional L p
  letI : Normal K L := Normal.of_isSplittingField p
  exact ⟨⟩

/-- The residue-coordinate Kummer equivalence for a field generated by a
finite independent radical family. -/
def finiteRadicalEquiv [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hind : KummerPowerIndependent n a)
    (hgen : IntermediateField.adjoin K (Set.range fun i => (α i : L)) = ⊤) :
    (L ≃ₐ[K] L) ≃* Multiplicative (ι → ZMod n) :=
  letI := finiteRadical_isGalois hζ a α hα hgen
  finiteKummerEquiv hζ a α hα hind hgen

/-- The field obtained by adjoining a finite choice of radicals. -/
def finiteRadicalField (α : ι → Lˣ) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range fun i => (α i : L))

/-- The chosen radicals as units in the field they generate. -/
def finiteRadicalUnit (α : ι → Lˣ) (i : ι) : (finiteRadicalField (K := K) α)ˣ :=
  Units.mk0
    ⟨α i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    (fun h => (α i).ne_zero (congrArg Subtype.val h))

omit [Fintype ι] in
private theorem finiteRadicalUnit_adjoin_eq_top (α : ι → Lˣ) :
    IntermediateField.adjoin K
      (Set.range fun i => ((finiteRadicalUnit (K := K) α i :
        (finiteRadicalField (K := K) α)ˣ) : finiteRadicalField (K := K) α)) = ⊤ := by
  let F := finiteRadicalField (K := K) α
  apply IntermediateField.map_injective F.val
  change IntermediateField.lift _ = IntermediateField.lift _
  rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
  change IntermediateField.adjoin K _ =
    IntermediateField.adjoin K (Set.range fun i => (α i : L))
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨((finiteRadicalUnit (K := K) α i : Fˣ) : F), ⟨i, rfl⟩, ?_⟩
    rfl

/-- Kummer's finite multiradical equivalence for the actual intermediate field
generated by a chosen root of each radicand. -/
def finiteAdjoinRadicalsEquiv [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hind : KummerPowerIndependent n a) :
    (finiteRadicalField (K := K) α ≃ₐ[K] finiteRadicalField (K := K) α) ≃*
      Multiplicative (ι → ZMod n) :=
  finiteRadicalEquiv hζ a (finiteRadicalUnit α)
    (fun i => Subtype.ext (hα i)) hind (finiteRadicalUnit_adjoin_eq_top α)

/-- Evaluation of the finite Kummer coordinates on the chosen radicals. -/
theorem finiteAdjoinRadicalsEquiv_apply [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (hind : KummerPowerIndependent n a)
    (σ : finiteRadicalField (K := K) α ≃ₐ[K] finiteRadicalField (K := K) α) (i : ι) :
    (σ (finiteRadicalUnit (K := K) α i).val : L) = (algebraMap K L ζ) ^
      ((finiteAdjoinRadicalsEquiv hζ a α hα hind σ).toAdd i).val * (α i : L) := by
  let F := finiteRadicalField (K := K) α
  have h := finiteKummerCoordinates_apply (L := F) hζ a (finiteRadicalUnit α)
    (fun j => Subtype.ext (hα j)) σ i
  exact congrArg (fun x : F => (x : L)) h

omit [Fintype ι] in
/-- An algebraically closed overfield supplies a finite family of roots in its unit group. -/
theorem exists_finiteRadicalUnits [IsAlgClosed L] (a : ι → Kˣ) :
    ∃ α : ι → Lˣ, ∀ i, (α i : L) ^ n = algebraMap K L (a i : K) := by
  have h (i : ι) : ∃ α : Lˣ, (α : L) ^ n = algebraMap K L (a i : K) := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L (a i : K)) (NeZero.pos n)
    have hne : x ≠ 0 := by
      intro hz
      rw [hz, zero_pow (NeZero.ne n)] at hx
      exact (map_ne_zero (algebraMap K L)).mpr (a i).ne_zero hx.symm
    exact ⟨Units.mk0 x hne, hx⟩
  choose α hα using h
  exact ⟨α, hα⟩

end RadicalAdjoin

omit [Fintype ι] in
/-- Restricting an automorphism along compatible powers of radicals reduces each
residue coordinate and restricts the index family. -/
theorem finiteKummerCoordinates_restrict {M κ : Type*} [Field M] [Algebra K M]
    {m : ℕ} [NeZero m] (hmn : m ∣ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (a : ι → Kˣ) (α : ι → Lˣ)
    (hα : ∀ i, (α i : L) ^ n = algebraMap K L (a i : K))
    (r : κ → ι) (β : κ → Mˣ)
    (hβ : ∀ i, (β i : M) ^ m = algebraMap K M (a (r i) : K))
    (j : M →ₐ[K] L) (hroot : ∀ i, j (β i : M) = (α (r i) : L) ^ (n / m))
    (σ : L ≃ₐ[K] L) (τ : M ≃ₐ[K] M) (hστ : ∀ x, j (τ x) = σ (j x))
    (i : κ) :
    (finiteKummerCoordinates (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm)
      (a ∘ r) β hβ τ).toAdd i =
    ZMod.castHom hmn (ZMod m) ((finiteKummerCoordinates hζ a α hα σ).toAdd (r i)) := by
  let d := n / m
  have hζm : IsPrimitiveRoot (ζ ^ d) m :=
    hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hmn).symm
  let u := (finiteKummerCoordinates hζm (a ∘ r) β hβ τ).toAdd i
  let v := (finiteKummerCoordinates hζ a α hα σ).toAdd (r i)
  let η := (algebraMap K L ζ) ^ d
  have hτ' : σ ((α (r i) : L) ^ d) = η ^ u.val * ((α (r i) : L) ^ d) := by
    calc
      _ = σ (j (β i : M)) := by rw [hroot]
      _ = j (τ (β i : M)) := (hστ _).symm
      _ = _ := by
        rw [finiteKummerCoordinates_apply hζm (a ∘ r) β hβ, map_mul, map_pow,
          j.commutes, hroot, map_pow]
  have hσ' : σ ((α (r i) : L) ^ d) = η ^ v.val * ((α (r i) : L) ^ d) := by
    rw [map_pow, finiteKummerCoordinates_apply hζ a α hα, mul_pow]
    change ((algebraMap K L ζ) ^ v.val) ^ d * (α (r i) : L) ^ d =
      ((algebraMap K L ζ) ^ d) ^ v.val * (α (r i) : L) ^ d
    rw [← pow_mul, Nat.mul_comm v.val d, pow_mul]
  have heq := mul_right_cancel₀ (pow_ne_zero d (α (r i)).ne_zero) (hτ'.symm.trans hσ')
  have hη : IsPrimitiveRoot η m := by
    simpa only [η, map_pow] using hζm.map_of_injective (algebraMap K L).injective
  have hfin : IsOfFinOrder η :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, NeZero.pos m, hη.pow_eq_one⟩
  have hmod := hfin.pow_eq_pow_iff_modEq.mp heq
  rw [← hη.eq_orderOf] at hmod
  change u = ZMod.castHom hmn (ZMod m) v
  calc
    u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
    _ = (v.val : ZMod m) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    _ = ZMod.castHom hmn (ZMod m) (v.val : ZMod n) := (ZMod.cast_natCast hmn v.val).symm
    _ = _ := congrArg (ZMod.castHom hmn (ZMod m)) (ZMod.natCast_zmod_val v)

end Kummer
end EValuesFactorization
