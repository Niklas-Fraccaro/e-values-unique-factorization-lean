import EValuesFactorization.RamifiedStageRefinement

/-! Iterated ramification retains the same substitution on the actual stages. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k] {p q r : ℕ} (hp : 0 < p) (hpq : p ∣ q) (hqr : q ∣ r)

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k
local notation "K" => KummerExtension k

include hp hpq hqr in
private theorem ramificationRatio_mul :
    (r / q) * (q / p) = r / p := by
  have hr : r = q * (r / q) := (Nat.mul_div_cancel' hqr).symm
  have hq : q = p * (q / p) := (Nat.mul_div_cancel' hpq).symm
  calc
    (r / q) * (q / p) = (p * ((r / q) * (q / p))) / p := by
      rw [Nat.mul_comm p, Nat.mul_div_cancel _ hp]
    _ = r / p := by
      have h : p * (r / q * (q / p)) = r := by
        calc
          _ = (p * (q / p)) * (r / q) := by ac_rfl
          _ = q * (r / q) := congrArg (· * (r / q)) hq.symm
          _ = _ := hr.symm
      rw [h]

include hp in
/-- Refining the log base twice has the direct power substitution. -/
theorem ramifiedLogBaseRefinement_comp :
    (ramifiedLogBaseRefinement k hqr).comp (ramifiedLogBaseRefinement k hpq) =
      ramifiedLogBaseRefinement k (dvd_trans hpq hqr) := by
  have hK : (ramifiedKummerRefinement k hqr).comp (ramifiedKummerRefinement k hpq) =
      ramifiedKummerRefinement k (dvd_trans hpq hqr) := by
    let m (n : ℕ) := kummerAlgHom k n
    have h : (m (r / q)).comp (m (q / p)) = m (r / p) := by
      apply WideE.laurentAlgHom_ext
      simp only [m, AlgHom.comp_apply, kummerAlgHom_apply, kummer_T, mul_one]
      rw [← Nat.cast_mul, ramificationRatio_mul hp hpq hqr]
    ext b
    apply (KummerExtension.toLaurent k r).injective
    change (kummer k (r / q)) ((kummer k (q / p)) (KummerExtension.toLaurent k p b)) =
      (kummer k (r / p)) (KummerExtension.toLaurent k p b)
    exact DFunLike.congr_fun h (KummerExtension.toLaurent k p b)
  apply AlgHom.ext
  intro a
  apply Polynomial.ext
  intro n
  change (((a.map (ramifiedKummerRefinement k hpq).toRingHom).map
    (ramifiedKummerRefinement k hqr).toRingHom).coeff n) =
    (a.map (ramifiedKummerRefinement k (dvd_trans hpq hqr)).toRingHom).coeff n
  simp only [Polynomial.coeff_map]
  exact DFunLike.congr_fun hK (a.coeff n)

variable {S : Type*} [CommRing S] [Algebra (LaurentPolynomial k) S]

include hp in
/-- The substitutions of the actual relative stages compose without changing
the original prefactors. -/
theorem ramifiedRelativeStageRefinement_comp :
    (ramifiedRelativeStageRefinement k hqr (AlgHom.id R S)).comp
        (ramifiedRelativeStageRefinement k hpq (AlgHom.id R S)) =
      ramifiedRelativeStageRefinement k (dvd_trans hpq hqr) (AlgHom.id R S) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [AlgHom.comp_apply, ramifiedRelativeStageRefinement, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  exact congrArg (a ⊗ₜ[R] ·) (DFunLike.congr_fun (ramifiedLogBaseRefinement_comp k hp hpq hqr) b)

end EValuesFactorization
