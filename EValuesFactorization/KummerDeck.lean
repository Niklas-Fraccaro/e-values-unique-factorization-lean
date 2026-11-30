import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import WideE.KummerCoordinates

/-! Compatible generators of the cyclic Kummer deck transformations in
Proposition 8. -/

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- Any specified primitive root downstairs has a primitive root upstairs
whose `e`th power is that root. -/
theorem exists_compatible_kummerGenerator [IsAlgClosed K] [CharZero K] {q e : ℕ}
    (hq : 0 < q) (he : 0 < e) {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ q) :
    ∃ ξ : Kˣ, IsPrimitiveRoot ξ (q * e) ∧ ξ ^ e = ζ := by
  have hqe := Nat.mul_pos hq he
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero (q * e) := ⟨hqe.ne'⟩
  letI : NeZero ((q * e : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr hqe.ne'⟩
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (q * e)
  obtain ⟨u', rfl⟩ := hu.isUnit hqe
  have hu' : IsPrimitiveRoot u' (q * e) := IsPrimitiveRoot.coe_units_iff.mp hu
  have hsmall : IsPrimitiveRoot (u' ^ e) q := hu'.pow hqe (Nat.mul_comm q e)
  obtain ⟨a, _, ha, hpow⟩ := hsmall.isPrimitiveRoot_iff'.mp hζ
  let hdiv : q ∣ q * e := dvd_mul_right q e
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective hdiv (ZMod.unitOfCoprime a ha)
  let i := (b : ZMod (q * e)).val
  have hCast : (i : ZMod q) = (a : ZMod q) := by
    have h := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hb
    change ZMod.castHom hdiv (ZMod q) (b : ZMod (q * e)) = (a : ZMod q) at h
    have hval : (i : ZMod (q * e)) = (b : ZMod (q * e)) := ZMod.natCast_zmod_val _
    rw [← hval, map_natCast] at h
    exact h
  refine ⟨u' ^ i, hu'.pow_of_coprime i (ZMod.val_coe_unit_coprime b), ?_⟩
  rw [pow_right_comm, ← hpow, pow_eq_pow_iff_modEq, ← hsmall.eq_orderOf]
  exact (ZMod.natCast_eq_natCast_iff i a q).mp hCast

/-- The two deck transformations intertwine the degree `e` cover map. -/
theorem kummerDeck_semiconj {e : ℕ} {ζ ξ : Kˣ} (h : ξ ^ e = ζ) :
    Function.Semiconj (fun x : Kˣ => x ^ e) (Equiv.mulRight ξ) (Equiv.mulRight ζ) := by
  intro x
  change (x * ξ) ^ e = x ^ e * ζ
  rw [mul_pow, h]

/-- A deck transformation has the required period when its multiplier
does. -/
theorem kummerDeck_pow_eq_one {q : ℕ} {ζ : Kˣ} (h : ζ ^ q = 1) :
    (Equiv.mulRight ζ : Equiv.Perm Kˣ) ^ q = 1 := by
  have hPow (n : ℕ) (x : Kˣ) : ((Equiv.mulRight ζ : Equiv.Perm Kˣ) ^ n) x = x * ζ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ]
        change (x * ζ ^ n) * ζ = x * (ζ ^ n * ζ)
        exact mul_assoc _ _ _
  exact Equiv.ext fun x => by simp [hPow, h]

/-- The same intertwining identity holds on Laurent coordinate algebras. -/
theorem kummerDeck_coordinate_commutes {e : ℕ} {ζ ξ : Kˣ} (h : ξ ^ e = ζ) :
    (WideE.laurentScale ξ).toAlgHom.comp (WideE.kummerAlgHom K e) =
      (WideE.kummerAlgHom K e).comp (WideE.laurentScale ζ).toAlgHom := by
  apply WideE.laurentAlgHom_ext
  have hz : (ξ : K) ^ e = (ζ : K) := congrArg Units.val h
  have hscale : WideE.laurentScale ζ (LaurentPolynomial.T 1) =
      LaurentPolynomial.C (ζ : K) * LaurentPolynomial.T 1 := by
    simpa only [Nat.cast_one, pow_one] using WideE.laurentScale_T_nat ζ 1
  change WideE.laurentScale ξ (WideE.kummer K e (LaurentPolynomial.T 1)) =
    WideE.kummer K e (WideE.laurentScale ζ (LaurentPolynomial.T 1))
  rw [WideE.kummer_T, mul_one, WideE.laurentScale_T_nat, hscale, map_mul,
    WideE.kummer_C, WideE.kummer_T, mul_one, hz]

end EValuesFactorization
