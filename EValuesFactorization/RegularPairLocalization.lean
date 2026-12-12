import EValuesFactorization.RegularPairNormalizationPurity
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! Gluing algebra maps over the two principal opens of a regular pair.
The fraction argument follows the affine proof in `Pcf.Stacks.Purity.FormalEtaleLift`.
-/

namespace EValuesFactorization

noncomputable section

open scoped Pointwise nonZeroDivisors

private theorem regularScalar_map_nonZeroDivisors
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {x : R}
    (hx : IsSMulRegular S x) : algebraMap R S x ∈ S⁰ := by
  rw [mem_nonZeroDivisors_iff]
  intro a ha
  apply hx
  change x • a = x • (0 : S)
  rw [smul_zero, Algebra.smul_def, mul_comm, ha]

/-- Maps on the principal opens of a regular pair descend to the original
algebra if they agree on the intersection. -/
theorem exists_algHom_of_regularPair_localizations
    {R B S : Type*} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    {x y : R} (hx : IsSMulRegular S x) (hy : IsSMulRegular S y)
    (hxy : IsSMulRegular (S ⧸ (x • (⊤ : Submodule R S))) y)
    (fx : B →ₐ[R] Localization.Away (algebraMap R S x))
    (fy : B →ₐ[R] Localization.Away (algebraMap R S y))
    (hAgree : ∀ b,
      IsLocalization.Away.awayToAwayRight
        (P := Localization.Away (algebraMap R S x * algebraMap R S y))
        (algebraMap R S x) (algebraMap R S y) (fx b) =
      IsLocalization.Away.awayToAwayLeft
        (P := Localization.Away (algebraMap R S x * algebraMap R S y))
        (algebraMap R S y) (algebraMap R S x) (fy b)) :
    ∃ f : B →ₐ[R] S, ∀ b,
      algebraMap S (Localization.Away (algebraMap R S x)) (f b) = fx b ∧
      algebraMap S (Localization.Away (algebraMap R S y)) (f b) = fy b := by
  let Sx := Localization.Away (algebraMap R S x)
  let Sy := Localization.Away (algebraMap R S y)
  let Sxy := Localization.Away (algebraMap R S x * algebraMap R S y)
  let jx := IsLocalization.Away.awayToAwayRight (S := Sx) (P := Sxy)
    (algebraMap R S x) (algebraMap R S y)
  let jy := IsLocalization.Away.awayToAwayLeft (S := Sy) (P := Sxy)
    (algebraMap R S y) (algebraMap R S x)
  have hjx (s : S) : jx (algebraMap S Sx s) = algebraMap S Sxy s :=
    IsLocalization.Away.awayToAwayRight_eq _ _ _
  have hjy (s : S) : jy (algebraMap S Sy s) = algebraMap S Sxy s :=
    IsLocalization.Away.awayToAwayLeft_eq _ _ _
  have hInj {s : S} (hs : s ∈ S⁰) : Function.Injective (algebraMap S (Localization.Away s)) := by
    apply IsLocalization.injective (M := Submonoid.powers s)
    rintro _ ⟨n, rfl⟩
    exact pow_mem hs n
  have hxInj : Function.Injective (algebraMap S Sx) := hInj (regularScalar_map_nonZeroDivisors hx)
  have hxyInj : Function.Injective (algebraMap S Sxy) :=
    hInj (mul_mem (regularScalar_map_nonZeroDivisors hx) (regularScalar_map_nonZeroDivisors hy))
  have hValue (b : B) : ∃ c : S, algebraMap S Sx c = fx b ∧ algebraMap S Sy c = fy b := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap R S x) (fx b)
    obtain ⟨m, d, hd⟩ := IsLocalization.Away.surj (algebraMap R S y) (fy b)
    have hCross : y ^ m • a = x ^ n • d := by
      apply hxyInj
      have ha' := congrArg jx ha
      have hd' := congrArg jy hd
      rw [map_mul, map_pow, hjx, hjx, hAgree b] at ha'
      rw [map_mul, map_pow, hjy, hjy] at hd'
      simp only [Algebra.smul_def, map_mul, map_pow, ← ha', ← hd']
      ring
    obtain ⟨c, hc, hc'⟩ := exists_common_value_of_regularPair hx hxy m n hCross
    refine ⟨c, ?_, ?_⟩
    · apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Sx) (algebraMap R S x) n).mul_right_cancel
      rw [ha, hc, Algebra.smul_def, map_mul, map_pow, map_pow, mul_comm]
    · apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Sy) (algebraMap R S y) m).mul_right_cancel
      rw [hd, hc', Algebra.smul_def, map_mul, map_pow, map_pow, mul_comm]
  choose f hf using hValue
  have hfx (b : B) : algebraMap S Sx (f b) = fx b := (hf b).1
  let F : B →ₐ[R] S :=
    { toFun := f
      map_one' := hxInj (by rw [hfx, map_one, map_one])
      map_mul' := fun a b => hxInj (by simp only [hfx, map_mul])
      map_zero' := hxInj (by rw [hfx, map_zero, map_zero])
      map_add' := fun a b => hxInj (by simp only [hfx, map_add])
      commutes' := fun a => hxInj (by rw [hfx, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) }
  exact ⟨F, hf⟩

section Lifting

universe u

variable {R S T B : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing B]
  [Algebra R S] [Algebra R T] [Algebra R B]

private abbrev AwayScalar (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (x : R) :=
  Localization.Away (algebraMap R S x)

private def awayScalarMap (p : S →ₐ[R] T) (x : R) : AwayScalar R S x →ₐ[R] AwayScalar R T x := by
  letI : IsLocalization.Away (p (algebraMap R S x)) (AwayScalar R T x) := by
    rw [AlgHom.commutes]
    infer_instance
  exact IsLocalization.Away.mapₐ _ _ p (algebraMap R S x)

private theorem awayScalarMap_algebraMap (p : S →ₐ[R] T) (x : R) (s : S) :
    awayScalarMap p x (algebraMap S (AwayScalar R S x) s) = algebraMap T (AwayScalar R T x) (p s) := by
  letI : IsLocalization.Away (p.toRingHom (algebraMap R S x)) (AwayScalar R T x) := by
    change IsLocalization.Away (p (algebraMap R S x)) (AwayScalar R T x)
    rw [p.commutes]
    infer_instance
  unfold awayScalarMap
  rw [IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

private theorem awayScalarMap_surjective (p : S →ₐ[R] T) (x : R) (hp : Function.Surjective p) :
    Function.Surjective (awayScalarMap p x) := by
  letI : IsLocalization.Away (p (algebraMap R S x)) (AwayScalar R T x) := by
    rw [p.commutes]
    infer_instance
  unfold awayScalarMap
  exact IsLocalization.Away.mapₐ_surjective_of_surjective _ hp

private theorem awayScalarMap_ker_nilpotent (p : S →ₐ[R] T) (x : R) (hp : IsNilpotent (RingHom.ker p)) :
    IsNilpotent (RingHom.ker (awayScalarMap p x)) := by
  have hPowers : (Submonoid.powers (algebraMap R S x)).map p.toRingHom =
      Submonoid.powers (algebraMap R T x) := by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers (p.commutes x)
  have hKer : RingHom.ker (awayScalarMap p x) = (RingHom.ker p).map (algebraMap S (AwayScalar R S x)) := by
    exact IsLocalization.ker_map (AwayScalar R T x) p.toRingHom hPowers
  obtain ⟨n, hn⟩ := hp
  exact ⟨n, by rw [hKer, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩

private def liftScalarAway {P : Type*} [CommRing P] [Algebra R P]
    (x : R) (f : B →ₐ[R] P) (h : IsUnit (algebraMap R P x)) : AwayScalar R B x →ₐ[R] P :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap R B x)) (f := f) fun ⟨a, ha⟩ => by
    obtain ⟨n, hn⟩ := ha
    change IsUnit (f a)
    rw [← hn, map_pow, f.commutes]
    exact h.pow n

private theorem liftScalarAway_algebraMap {P : Type*} [CommRing P] [Algebra R P]
    (x : R) (f : B →ₐ[R] P) (h : IsUnit (algebraMap R P x)) (b : B) :
    liftScalarAway x f h (algebraMap B (AwayScalar R B x) b) = f b :=
  IsLocalization.lift_eq _ _

private theorem awayScalar_algHom_ext {P : Type*} [CommRing P] [Algebra R P]
    (x : R) {f g : AwayScalar R B x →ₐ[R] P}
    (he : ∀ b, f (algebraMap B (AwayScalar R B x) b) = g (algebraMap B (AwayScalar R B x) b)) : f = g :=
  AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers (algebraMap R B x)) (RingHom.ext he))

private theorem awayScalar_algebraMap_injective (x : R) (hx : IsSMulRegular S x) :
    Function.Injective (algebraMap S (AwayScalar R S x)) := by
  apply IsLocalization.injective (M := Submonoid.powers (algebraMap R S x))
  rintro _ ⟨n, rfl⟩
  exact pow_mem (regularScalar_map_nonZeroDivisors hx) n

private theorem scalar_unit_away (S : Type*) [CommRing S] [Algebra R S] (x : R) :
    IsUnit (algebraMap R (AwayScalar R S x) x) := by
  rw [IsScalarTower.algebraMap_apply R S (AwayScalar R S x)]
  exact IsLocalization.Away.algebraMap_isUnit _

set_option maxHeartbeats 850000 in
/-- A lift across a nilpotent thickening can be constructed on two principal
opens and glued over the target algebra using a regular pair. -/
theorem existsUnique_algHom_lift_of_regularPair
    (p : S →ₐ[R] T) (hp : Function.Surjective p) (hNil : IsNilpotent (RingHom.ker p))
    {x y : R}
    [Algebra.FormallyEtale R (AwayScalar R B x)]
    [Algebra.FormallyEtale R (AwayScalar R B y)]
    [Algebra.FormallyUnramified R (AwayScalar R B (x * y))]
    (hx : IsSMulRegular S x) (hy : IsSMulRegular S y)
    (hxy : IsSMulRegular (S ⧸ (x • (⊤ : Submodule R S))) y)
    (hxT : IsSMulRegular T x) (f₀ : B →ₐ[R] T) :
    ∃! f : B →ₐ[R] S, p.comp f = f₀ := by
  let localLift (z : R) [Algebra.FormallySmooth R (AwayScalar R B z)] :
      AwayScalar R B z →ₐ[R] AwayScalar R S z :=
    Algebra.FormallySmooth.liftOfSurjective (awayScalarMap f₀ z) (awayScalarMap p z)
      (awayScalarMap_surjective p z hp) (awayScalarMap_ker_nilpotent p z hNil)
  have hLocal (z : R) [Algebra.FormallySmooth R (AwayScalar R B z)] (b : B) :
      awayScalarMap p z (localLift z (algebraMap B (AwayScalar R B z) b)) =
        algebraMap T (AwayScalar R T z) (f₀ b) :=
    (Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _).trans (awayScalarMap_algebraMap f₀ z b)
  let restrict (z : R) [Algebra.FormallySmooth R (AwayScalar R B z)] : B →ₐ[R] AwayScalar R S z :=
    (localLift z).comp (IsScalarTower.toAlgHom R B (AwayScalar R B z))
  have compatible {z : R} (hDiv : z ∣ x * y) :
      ∃ (s : AwayScalar R S z →ₐ[R] AwayScalar R S (x * y))
        (t : AwayScalar R T z →ₐ[R] AwayScalar R T (x * y)),
        (∀ a, s (algebraMap S (AwayScalar R S z) a) = algebraMap S (AwayScalar R S (x * y)) a) ∧
        (∀ a, t (algebraMap T (AwayScalar R T z) a) = algebraMap T (AwayScalar R T (x * y)) a) ∧
        (awayScalarMap p (x * y)).comp s = t.comp (awayScalarMap p z) := by
    let s := liftScalarAway z (IsScalarTower.toAlgHom R S (AwayScalar R S (x * y)))
      (isUnit_of_dvd_unit (map_dvd (algebraMap R (AwayScalar R S (x * y))) hDiv) (scalar_unit_away S _))
    let t := liftScalarAway z (IsScalarTower.toAlgHom R T (AwayScalar R T (x * y)))
      (isUnit_of_dvd_unit (map_dvd (algebraMap R (AwayScalar R T (x * y))) hDiv) (scalar_unit_away T _))
    have hs (a : S) : s (algebraMap S (AwayScalar R S z) a) = algebraMap S (AwayScalar R S (x * y)) a :=
      liftScalarAway_algebraMap _ _ _ _
    have ht (a : T) : t (algebraMap T (AwayScalar R T z) a) = algebraMap T (AwayScalar R T (x * y)) a :=
      liftScalarAway_algebraMap _ _ _ _
    refine ⟨s, t, hs, ht, awayScalar_algHom_ext z fun a => ?_⟩
    simp only [AlgHom.comp_apply, hs, ht, awayScalarMap_algebraMap]
  obtain ⟨sx, tx, hsx, htx, hsquarex⟩ := compatible (dvd_mul_right x y)
  obtain ⟨sy, ty, hsy, hty, hsquarey⟩ := compatible (dvd_mul_left y x)
  let fx := liftScalarAway (x * y) (sx.comp (restrict x)) (scalar_unit_away S _)
  let fy := liftScalarAway (x * y) (sy.comp (restrict y)) (scalar_unit_away S _)
  have hfx (b : B) : fx (algebraMap B (AwayScalar R B (x * y)) b) = sx (restrict x b) :=
    liftScalarAway_algebraMap _ _ _ _
  have hfy (b : B) : fy (algebraMap B (AwayScalar R B (x * y)) b) = sy (restrict y b) :=
    liftScalarAway_algebraMap _ _ _ _
  have hEqual : fx = fy := by
    apply Algebra.FormallyUnramified.lift_unique' (awayScalarMap p (x * y)) (awayScalarMap_ker_nilpotent p _ hNil)
    apply awayScalar_algHom_ext (x * y)
    intro b
    change awayScalarMap p _ (fx _) = awayScalarMap p _ (fy _)
    rw [hfx, hfy]
    have h₁ := AlgHom.congr_fun hsquarex (restrict x b)
    have h₂ := AlgHom.congr_fun hsquarey (restrict y b)
    simp only [AlgHom.comp_apply] at h₁ h₂
    rw [h₁, h₂]
    change tx (awayScalarMap p x (localLift x (algebraMap B (AwayScalar R B x) b))) =
      ty (awayScalarMap p y (localLift y (algebraMap B (AwayScalar R B y) b)))
    rw [hLocal, hLocal, htx, hty]
  let U := Localization.Away (algebraMap R S x * algebraMap R S y)
  letI : IsLocalization.Away (algebraMap R S x * algebraMap R S y) (AwayScalar R S (x * y)) := by
    rw [← map_mul]
    infer_instance
  let e : AwayScalar R S (x * y) ≃ₐ[S] U := IsLocalization.algEquiv (.powers (algebraMap R S x * algebraMap R S y)) _ _
  have hSx : e.toRingHom.comp sx.toRingHom = IsLocalization.Away.awayToAwayRight
      (algebraMap R S x) (algebraMap R S y) := by
    apply IsLocalization.ringHom_ext (.powers (algebraMap R S x))
    ext a
    change e (sx (algebraMap S (AwayScalar R S x) a)) = IsLocalization.Away.awayToAwayRight
      (P := U) (algebraMap R S x) (algebraMap R S y) (algebraMap S (AwayScalar R S x) a)
    rw [hsx, e.commutes, IsLocalization.Away.awayToAwayRight_eq]
  have hSy : e.toRingHom.comp sy.toRingHom = IsLocalization.Away.awayToAwayLeft
      (algebraMap R S y) (algebraMap R S x) := by
    apply IsLocalization.ringHom_ext (.powers (algebraMap R S y))
    ext a
    change e (sy (algebraMap S (AwayScalar R S y) a)) = IsLocalization.Away.awayToAwayLeft
      (P := U) (algebraMap R S y) (algebraMap R S x) (algebraMap S (AwayScalar R S y) a)
    rw [hsy, e.commutes, IsLocalization.Away.awayToAwayLeft_eq]
  obtain ⟨f, hf⟩ := exists_algHom_of_regularPair_localizations hx hy hxy (restrict x) (restrict y) (fun b => by
    rw [← hSx, ← hSy]
    change e (sx (restrict x b)) = e (sy (restrict y b))
    rw [← hfx, ← hfy, hEqual])
  have hfp : p.comp f = f₀ := by
    ext b
    apply awayScalar_algebraMap_injective x hxT
    rw [AlgHom.comp_apply, ← awayScalarMap_algebraMap, (hf b).1]
    exact hLocal x b
  refine ⟨f, hfp, fun g hg => ?_⟩
  have hLocalEq : awayScalarMap g x = localLift x := by
    apply Algebra.FormallyUnramified.lift_unique' (awayScalarMap p x) (awayScalarMap_ker_nilpotent p x hNil)
    apply awayScalar_algHom_ext x
    intro b
    simp only [AlgHom.comp_apply, awayScalarMap_algebraMap, hLocal, show p (g b) = f₀ b from AlgHom.congr_fun hg b]
  ext b
  apply awayScalar_algebraMap_injective x hx
  rw [(hf b).1]
  change _ = localLift x (algebraMap B (AwayScalar R B x) b)
  rw [← hLocalEq, awayScalarMap_algebraMap]

end Lifting

end

end EValuesFactorization
