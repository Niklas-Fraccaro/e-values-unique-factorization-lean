import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic.Ring

/-! Unit roots of invertible order lift uniquely across square-zero quotients. -/

noncomputable section

namespace EValuesFactorization

variable {B : Type*} [CommRing B]

private theorem one_add_pow_of_sq_zero (x : B) (hx : x * x = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + (n : B) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      calc
        _ = 1 + ((n : B) + 1) * x + (n : B) * (x * x) := by ring
        _ = _ := by rw [hx, mul_zero, add_zero]

private theorem ideal_mul_self_eq_zero {I : Ideal B} (hI : I ^ 2 = ⊥) {x : B} (hx : x ∈ I) :
    x * x = 0 := by
  have h : x * x ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hx hx
  rw [hI, Ideal.mem_bot] at h
  exact h

set_option maxHeartbeats 1300000 in
/-- Given the lifted value of the power, a unit of invertible-order power
has a unique compatible lift from a square-zero quotient. -/
theorem existsUnique_unitRoot_lift_of_squareZero (I : Ideal B) (hI : I ^ 2 = ⊥)
    (n : ℕ) (hn : IsUnit (n : B)) (a : (B ⧸ I)ˣ) (b : Bˣ)
    (hab : Units.map (Ideal.Quotient.mk I).toMonoidHom b = a ^ n) :
    ∃! z : Bˣ, Units.map (Ideal.Quotient.mk I).toMonoidHom z = a ∧ z ^ n = b := by
  let r := Ideal.Quotient.mk I
  let R := Units.map r.toMonoidHom
  let hNil : IsNilpotent I := ⟨2, hI⟩
  obtain ⟨u₀, hu₀⟩ := Ideal.Quotient.mk_surjective (a : B ⧸ I)
  have hu : IsUnit u₀ :=
    (IsNilpotent.isUnit_quotient_mk_iff hNil).mp (hu₀.symm ▸ a.isUnit)
  let u := hu.unit
  have hRu : R u = a := by
    apply Units.ext
    change r (↑u : B) = ↑a
    rw [hu.unit_spec]
    exact hu₀
  let v := b * (u ^ n)⁻¹
  have hRv : R v = 1 := by
    change R (b * (u ^ n)⁻¹) = 1
    rw [map_mul R, map_inv R, map_pow R, hRu, show R b = a ^ n from hab, mul_inv_cancel]
  let δ := (v : B) - 1
  have hδ : δ ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r ((v : B) - 1) = 0
    rw [map_sub, map_one, show r (v : B) = 1 from congrArg Units.val hRv, sub_self]
  let x := (↑(hn.unit⁻¹) : B) * δ
  have hx : x ∈ I := I.mul_mem_left _ hδ
  have hxmap : r x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hw : IsUnit (1 + x) := (IsNilpotent.isUnit_quotient_mk_iff hNil).mp (by
    change IsUnit (r (1 + x))
    rw [map_add, map_one, hxmap, add_zero]
    exact isUnit_one)
  let w := hw.unit
  have hRw : R w = 1 := by
    apply Units.ext
    change r (↑w : B) = 1
    rw [hw.unit_spec, map_add, map_one, hxmap, add_zero]
  have hPow : w ^ n = v := by
    apply Units.ext
    change (↑w : B) ^ n = ↑v
    rw [hw.unit_spec, one_add_pow_of_sq_zero x (ideal_mul_self_eq_zero hI hx)]
    have hNx : (n : B) * x = δ := by
      change (n : B) * ((↑(hn.unit⁻¹) : B) * δ) = δ
      rw [← mul_assoc, show (n : B) * (↑(hn.unit⁻¹) : B) = 1 from
        (congrArg (· * (↑(hn.unit⁻¹) : B)) hn.unit_spec.symm).trans (Units.mul_inv hn.unit), one_mul]
    rw [hNx]
    change 1 + ((v : B) - 1) = ↑v
    ring
  let z := w * u
  have hz : R z = a := by
    change R (w * u) = a
    rw [map_mul R, hRw, hRu, one_mul]
  have hzPow : z ^ n = b := by
    change (w * u) ^ n = b
    rw [mul_pow, hPow]
    change b * (u ^ n)⁻¹ * u ^ n = b
    rw [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨z, ⟨hz, hzPow⟩, fun y hy => ?_⟩
  let t := y * z⁻¹
  have ht : R t = 1 := by
    change R (y * z⁻¹) = 1
    rw [map_mul R, map_inv R, hz, show R y = a from hy.1, mul_inv_cancel]
  have htPower : t ^ n = 1 := by
    change (y * z⁻¹) ^ n = 1
    rw [mul_pow, inv_pow, hzPow, hy.2, mul_inv_cancel]
  let η := (t : B) - 1
  have hη : η ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r ((t : B) - 1) = 0
    rw [map_sub, map_one, show r (t : B) = 1 from congrArg Units.val ht, sub_self]
  have hT : (t : B) = 1 + η := by simp [η]
  have hProd : (n : B) * η = 0 := by
    have hh : (t : B) ^ n = 1 := congrArg Units.val htPower
    rw [hT, one_add_pow_of_sq_zero η (ideal_mul_self_eq_zero hI hη)] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  have hp : η = 0 := hn.mul_left_cancel (hProd.trans (mul_zero _).symm)
  have ht₁ : t = 1 := Units.ext (by rw [hT, hp, add_zero]; rfl)
  exact (mul_inv_eq_one.mp ht₁)

end EValuesFactorization
