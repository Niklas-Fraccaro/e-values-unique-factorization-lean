import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Basic

/-! A flat first-order deformation of a formally smooth affine algebra splits. -/

namespace EValuesFactorization

noncomputable section

open Function TrivSqZeroExt
open scoped DualNumber TensorProduct

universe u

section Flatness

variable {k P : Type u} [CommRing k] [CommRing P] [Algebra (DualNumber k) P]

/-- In a flat algebra over the dual numbers, the annihilator of the
infinitesimal parameter is its principal ideal. -/
theorem dualNumber_flat_annihilator [Module.Flat (DualNumber k) P] (x : P) :
    algebraMap (DualNumber k) P (ε : DualNumber k) * x = 0 ↔
      ∃ y : P, algebraMap (DualNumber k) P (ε : DualNumber k) * y = x := by
  let R := DualNumber k
  let f := LinearMap.mulLeft R (ε : R)
  let e := algebraMap R P (ε : R)
  let g := LinearMap.mulLeft R e
  have hf : Exact f f := by
    intro r
    change (ε : R) * r = 0 ↔ ∃ s : R, (ε : R) * s = r
    constructor
    · intro hr
      have hfst : r.fst = 0 := by
        simpa [DualNumber.snd_mul] using congrArg (fun z : R => z.snd) hr
      refine ⟨inl r.snd, ?_⟩
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, hfst]
      · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
          TrivSqZeroExt.fst_inl, zero_mul, one_mul, zero_add]
    · rintro ⟨s, rfl⟩
      rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
  let r := TensorProduct.rid R P
  have hcomm : r.toLinearMap.comp (f.lTensor P) = g.comp r.toLinearMap := by
    apply TensorProduct.ext'
    intro p z
    change ((ε : R) * z) • p = e * (z • p)
    rw [Algebra.smul_def ((ε : R) * z), map_mul, mul_assoc, ← Algebra.smul_def z]
  have h (z : P ⊗[R] R) : r (f.lTensor P z) = g (r z) := LinearMap.congr_fun hcomm z
  have hExact := Module.Flat.lTensor_exact P hf
  change g x = 0 ↔ ∃ y : P, g y = x
  constructor
  · intro hx
    have hx' : f.lTensor P (r.symm x) = 0 := by
      apply r.injective
      rw [h, r.apply_symm_apply, hx, map_zero]
    obtain ⟨y, hy⟩ := (hExact (r.symm x)).mp hx'
    exact ⟨r y, (h y).symm.trans ((congrArg r hy).trans (r.apply_symm_apply x))⟩
  · rintro ⟨y, rfl⟩
    change e * (e * y) = 0
    rw [← mul_assoc, ← map_mul, DualNumber.eps_mul_eps, map_zero, zero_mul]

end Flatness

section Lift

variable {k P K : Type u} [CommRing k] [CommRing P] [CommRing K]
  [Algebra k P] [Algebra k K] [Algebra (DualNumber k) P]
  [Module.Flat (DualNumber k) P]
  [Algebra.FormallySmooth k K]

/-- A point of a formally smooth special fiber lifts to a point over the
dual numbers, with the infinitesimal parameter fixed. -/
theorem exists_dualNumber_point_lift (π : P →ₐ[k] K) (hπ : Surjective π)
    (hKer : RingHom.ker π = Ideal.span {algebraMap (DualNumber k) P (ε : DualNumber k)})
    (x : K →ₐ[k] k) :
    ∃ y : P →ₐ[k] DualNumber k,
      (∀ a, (y a).fst = x (π a)) ∧ y (algebraMap (DualNumber k) P (ε : DualNumber k)) = ε := by
  let e := algebraMap (DualNumber k) P (ε : DualNumber k)
  have hSquare : e * e = 0 := by
    change algebraMap (DualNumber k) P _ * algebraMap (DualNumber k) P _ = 0
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hNil : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [hKer, Ideal.span_singleton_pow, pow_two, hSquare]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k K) π hπ hNil
  have hs (a : K) : π (s a) = a := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  have hε : π e = 0 := by
    change e ∈ RingHom.ker π
    rw [hKer]
    exact Ideal.mem_span_singleton_self e
  let f : DualNumber K →ₐ[k] P :=
    DualNumber.lift ⟨(s, e), hSquare, fun _ => Commute.all _ _⟩
  have hf (a : DualNumber K) : f a = s a.fst + s a.snd * e := DualNumber.lift_apply_apply _ _
  have hfπ (a : DualNumber K) : π (f a) = a.fst := by
    rw [hf, map_add, map_mul, hs, hε, mul_zero, add_zero]
  have hDiv (a : P) : π a = 0 ↔ ∃ b : P, e * b = a := by
    change a ∈ RingHom.ker π ↔ _
    rw [hKer, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have hDecompose (a : P) : ∃ b : P, a = s (π a) + e * b := by
    obtain ⟨b, hb⟩ := (hDiv (a - s (π a))).mp (by rw [map_sub, hs, sub_self])
    exact ⟨b, by rw [hb, add_sub_cancel]⟩
  have hfs : Surjective f := by
    intro a
    obtain ⟨b, hb⟩ := hDecompose a
    obtain ⟨c, hc⟩ := hDecompose b
    have hProd : e * b = s (π b) * e := by
      calc
        e * b = e * (s (π b) + e * c) := congrArg (e * ·) hc
        _ = s (π b) * e := by rw [mul_add, ← mul_assoc e e, hSquare, zero_mul, add_zero, mul_comm]
    refine ⟨inl (π a) + inr (π b), ?_⟩
    rw [hf, fst_add, snd_add, fst_inl, fst_inr, add_zero, snd_inl, snd_inr, zero_add, ← hProd, ← hb]
  have hfi : Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    have hfst : a.fst = 0 := by rw [← hfπ, ha, map_zero]
    have hMul : e * s a.snd = 0 := by
      rw [hf, hfst, map_zero, zero_add, mul_comm] at ha
      exact ha
    obtain ⟨b, hb⟩ := (dualNumber_flat_annihilator (s a.snd)).mp hMul
    have hsnd : a.snd = 0 := by
      calc
        a.snd = π (s a.snd) := (hs _).symm
        _ = π (e * b) := congrArg π hb.symm
        _ = 0 := by rw [map_mul, hε, zero_mul]
    exact TrivSqZeroExt.ext hfst hsnd
  let F := AlgEquiv.ofBijective f ⟨hfi, hfs⟩
  let g : DualNumber K →ₐ[k] DualNumber k :=
    DualNumber.lift ⟨((inlAlgHom k k k).comp x, ε), DualNumber.eps_mul_eps,
      fun _ => Commute.all _ _⟩
  have hg (a : DualNumber K) : (g a).fst = x a.fst := by
    change ((inl (x a.fst) : DualNumber k) + inl (x a.snd) * ε).fst = _
    simp
  let y := g.comp F.symm.toAlgHom
  refine ⟨y, ?_, ?_⟩
  · intro a
    change (g (F.symm a)).fst = _
    rw [hg, ← hfπ]
    exact congrArg (x ∘ π) (F.apply_symm_apply a)
  · have hF : F (ε : DualNumber K) = e := DualNumber.lift_apply_eps _
    change g (F.symm e) = ε
    rw [← hF, F.symm_apply_apply]
    exact DualNumber.lift_apply_eps _

end Lift

end

end EValuesFactorization
