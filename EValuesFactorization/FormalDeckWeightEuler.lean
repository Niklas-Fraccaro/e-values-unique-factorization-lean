import EValuesFactorization.TateLaurentTaylor
import LaurentEulerDerivation
import Mathlib.Data.Int.DivMod

/-! The deck columns retain their Euler equation in the original coordinate. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Matrix BigOperators

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k

omit [CharZero k] in
private theorem formalDeckColumn_coeff {q : ℕ} (hq : 0 < q) (f : L) (n : ℤ) (i j : Fin q) :
    (TateDisk.formalLaurentExpand k q hq f * single (i.val : ℤ) 1).coeff ((q : ℤ) * n + j.val) =
      if i = j then f.coeff n else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [coeff_mul_single_add, mul_one, TateDisk.formalLaurentExpand_coeff_mul, if_pos rfl]
  · rw [if_neg hij, show (q : ℤ) * n + j.val = ((q : ℤ) * n + j.val - i.val) + i.val by omega,
      coeff_mul_single_add, mul_one]
    apply TateDisk.formalLaurentExpand_coeff_notin_range _ hq
    rintro ⟨m, hm⟩
    change (q : ℤ) * m = (q : ℤ) * n + j.val - i.val at hm
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hm' : (q : ℤ) * m + i.val = (q : ℤ) * n + j.val := by omega
    have hMod := congrArg (fun z : ℤ => z % (q : ℤ)) hm'
    have hReduce (a : ℤ) (b : Fin q) : ((q : ℤ) * a + b.val) % (q : ℤ) = b.val := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt]
      · exact Int.ofNat_nonneg _
      · exact_mod_cast b.isLt
    change ((q : ℤ) * m + i.val) % (q : ℤ) = ((q : ℤ) * n + j.val) % (q : ℤ) at hMod
    rw [hReduce, hReduce] at hMod
    exact hij (Fin.ext (Int.ofNat.inj hMod))

omit [CharZero k] in
private theorem coeff_algebraMap_mul (a : k) (f : L) (n : ℤ) :
    (algebraMap k L a * f).coeff n = a * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, C_apply]
  simpa only [add_zero] using (coeff_single_mul_add (r := a) (x := f) (a := n) (b := (0 : ℤ)))

omit [CharZero k] in
private theorem coeff_mul_algebraMap (a : k) (f : L) (n : ℤ) :
    (f * algebraMap k L a).coeff n = f.coeff n * a := by
  rw [mul_comm, coeff_algebraMap_mul, mul_comm]

set_option maxHeartbeats 1350000 in
/-- The deck weights contribute their rational diagonal Euler exponents. The
right residue retains exactly the entries within each equal-weight block. -/
theorem formalDeckWeight_euler_equation
    {q : ℕ} (hq : 0 < q) (w : ι → Fin q) (U F C : Matrix ι ι L) (N : Matrix ι ι k)
    (hC : C = F.map (TateDisk.formalLaurentExpand k q hq) *
      Matrix.diagonal (fun j => single ((w j).val : ℤ) 1))
    (hEq : (algebraMap k L ((q : k)⁻¹)) • C.map laurentEuler + C * N.map (algebraMap k L) =
      U.map (TateDisk.formalLaurentExpand k q hq) * C) :
    let M : Matrix ι ι k := Matrix.of (fun i j => if w i = w j then N i j else 0) +
      Matrix.diagonal (fun j => ((w j).val : k) / (q : k))
    F.map laurentEuler + F * M.map (algebraMap k L) = U * F := by
  classical
  let e := TateDisk.formalLaurentExpand k q hq
  let r := algebraMap k L
  let N' : Matrix ι ι k := Matrix.of (fun i j => if w i = w j then N i j else 0)
  let W : Matrix ι ι k := Matrix.diagonal (fun j => ((w j).val : k) / (q : k))
  have hEntry (i j : ι) : C i j = e (F i j) * single ((w j).val : ℤ) 1 := by
    rw [hC, Matrix.mul_diagonal]
    rfl
  have hCoeff (i l j : ι) (n : ℤ) :
      (C i l).coeff ((q : ℤ) * n + (w j).val) = if w l = w j then (F i l).coeff n else 0 := by
    rw [hEntry]
    exact formalDeckColumn_coeff hq (F i l) n (w l) (w j)
  have hRight (i l j : ι) (n : ℤ) :
      (e (U i l) * C l j).coeff ((q : ℤ) * n + (w j).val) = (U i l * F l j).coeff n := by
    rw [hEntry, ← mul_assoc, ← map_mul]
    simpa only [if_pos rfl] using formalDeckColumn_coeff hq (U i l * F l j) n (w j) (w j)
  have hN (i l j : ι) (n : ℤ) :
      (C i l * r (N l j)).coeff ((q : ℤ) * n + (w j).val) =
        (F i l * r (N' l j)).coeff n := by
    rw [coeff_mul_algebraMap, coeff_mul_algebraMap, hCoeff]
    by_cases h : w l = w j <;> simp [N', h]
  have hScale (n : ℤ) (j : ι) : (q : k)⁻¹ * (((q : ℤ) * n + (w j).val : ℤ) : k) =
      (n : k) + ((w j).val : k) / (q : k) := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
    ring
  have hLeft (i j : ι) (n : ℤ) :
      (r ((q : k)⁻¹) * laurentEuler (C i j)).coeff ((q : ℤ) * n + (w j).val) =
      ((n : k) + ((w j).val : k) / (q : k)) * (F i j).coeff n := by
    change (algebraMap k L ((q : k)⁻¹) * laurentEuler (C i j)).coeff _ = _
    rw [coeff_algebraMap_mul, laurentEuler_coeff, hCoeff, if_pos rfl, ← mul_assoc, hScale]
  have hRight' (i l j : ι) (n : ℤ) :
      (TateDisk.formalLaurentExpand k q hq (U i l) * C l j).coeff ((q : ℤ) * n + (w j).val) =
        (U i l * F l j).coeff n := hRight i l j n
  change F.map laurentEuler + F * r.mapMatrix (N' + W) = U * F
  rw [map_add, mul_add, ← add_assoc]
  apply Matrix.ext
  intro i j
  apply HahnSeries.ext
  funext n
  have h := congrArg (fun A : Matrix ι ι L => (A i j).coeff ((q : ℤ) * n + (w j).val)) hEq
  change (((r ((q : k)⁻¹)) • C.map laurentEuler + C * r.mapMatrix N) i j).coeff
    ((q : ℤ) * n + (w j).val) = _ at h
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
    RingHom.mapMatrix_apply, smul_eq_mul, coeff_add, coeff_sum, hLeft, hN, hRight', add_mul] at h
  rw [Matrix.add_apply, Matrix.add_apply, HahnSeries.coeff_add, HahnSeries.coeff_add,
    Matrix.map_apply, laurentEuler_coeff]
  have hW : (r.mapMatrix W) = Matrix.diagonal (fun j => r (((w j).val : k) / (q : k))) :=
    Matrix.diagonal_map (map_zero r)
  rw [hW, Matrix.mul_diagonal, coeff_mul_algebraMap]
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, coeff_sum]
  rw [mul_comm ((F i j).coeff n) (((w j).val : k) / (q : k))]
  simpa only [add_assoc, add_left_comm, add_comm] using h

end EValuesFactorization
