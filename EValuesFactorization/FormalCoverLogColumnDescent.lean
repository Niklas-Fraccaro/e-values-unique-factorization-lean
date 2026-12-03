import EValuesFactorization.FormalCoverDeckPrefactor
import Mathlib.Algebra.Polynomial.Lifts

/-! Each deck column descends with its whole polynomial logarithm. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

variable {k : Type*} [Field k]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

set_option maxHeartbeats 600000 in
/-- Removing the prescribed deck monomial keeps every logarithmic coefficient
and recovers the original coordinate, including negative Laurent exponents. -/
theorem exists_formalLogPrefactor_of_rescale_eigen
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (w : ℤ) (f : B)
    (hEigen : formalLogRescale ζ f = f * algebraMap k B ((ζ : k) ^ w)) :
    ∃ p : B, f = Polynomial.C (single w 1) * stage38_logRamification q hq.ne' p ∧
      ∀ j n, (p.coeff j).coeff n = (f.coeff j).coeff ((q : ℤ) * n + w) := by
  let e := TateDisk.formalLaurentExpand k q hq
  let x (n : ℤ) : L := single n 1
  have hInv : x w * x (-w) = 1 := by
    change (single w (1 : k) * single (-w) 1) = 1
    rw [single_mul_single, add_neg_cancel, one_mul, single_zero_one]
  have hDesc (j : ℕ) : ∃ c : L, f.coeff j = x w * e c := by
    apply exists_formalLaurentExpand_of_rescale_eigen hq ζ hζ w
    have h := congrArg (fun p : B => p.coeff j) hEigen
    change (f.map (formalLaurentRescale ζ)).coeff j =
      (f * algebraMap k B ((ζ : k) ^ w)).coeff j at h
    rw [Polynomial.coeff_map, formalLaurentLog_algebraMap, Polynomial.coeff_mul_C,
      ← C_apply] at h
    rwa [mul_comm, HahnSeries.C_mul_eq_smul] at h
  choose c hc using hDesc
  let f₀ := Polynomial.C (x (-w)) * f
  have hLift : f₀ ∈ Polynomial.lifts e := by
    apply (Polynomial.lifts_iff_coeff_lifts f₀).mpr
    intro j
    refine ⟨c j, ?_⟩
    change e (c j) = (Polynomial.C (x (-w)) * f).coeff j
    rw [Polynomial.coeff_C_mul, hc, ← mul_assoc, mul_comm (x (-w)), hInv, one_mul]
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts f₀).mp hLift
  have hβ : stage38_logRamification q hq.ne' p = f₀ := hp
  have hF : f = Polynomial.C (x w) * stage38_logRamification q hq.ne' p := by
    rw [hβ]
    change f = Polynomial.C (x w) * (Polynomial.C (x (-w)) * f)
    rw [← mul_assoc, ← Polynomial.C_mul, hInv, map_one, one_mul]
  refine ⟨p, hF, fun j n => ?_⟩
  have hCoeff := congrArg (fun g : B => g.coeff j) hF
  change f.coeff j = (Polynomial.C (x w) * p.map e).coeff j at hCoeff
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hCoeff
  rw [hCoeff, coeff_single_mul_add, one_mul, TateDisk.formalLaurentExpand_coeff_mul]

end EValuesFactorization
