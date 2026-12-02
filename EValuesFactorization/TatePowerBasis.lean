import EValuesFactorization.TateRotationRowDescent
import Mathlib.LinearAlgebra.StdBasis

/-! A power cover of closed Tate disks is finite free in the coordinate powers. -/

noncomputable section

open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  {r : ℝ≥0} [Fact (0 < r)]

omit [CharZero K] [CompleteSpace K] in
/-- Iterating coordinate multiplication multiplies each entry by the corresponding power. -/
theorem coordinateRow_pow_apply {ι : Type*} (n : ℕ) (v : ι → TateDisk K r) (j : ι) :
    ((coordinateRow (K := K) (r := r)) ^ n) v j = coordinate r ^ n * v j := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_mul]
  | succ n ih =>
    rw [pow_succ']
    change coordinate r * (((coordinateRow (K := K) (r := r)) ^ n) v j) =
      coordinate r ^ (n + 1) * v j
    rw [ih, pow_succ', mul_assoc]

set_option maxHeartbeats 1100000 in
private theorem bijective_powerCoverExpansion {m : ℕ} [Fact (0 < r ^ m)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hu : ‖ζ‖₊ = 1) :
    Function.Bijective (fun a : Fin m → TateDisk K (r ^ m) =>
      ∑ i : Fin m, expand K r m hm (a i) * coordinate r ^ (i : ℕ)) := by
  let R := TateDisk K (r ^ m)
  let S := TateDisk K r
  let f : R →+* S := expand K r m hm
  let L (a : Fin m → R) : S := ∑ i : Fin m, f (a i) * coordinate r ^ (i : ℕ)
  let row (a : S) : Fin 1 → S := fun _ => a
  let B : Matrix (Fin 1) (Fin 1) S := 1
  let Y : Matrix (Fin 1) (Fin 1) K⟦X⟧ := 1
  have hrw (v : Fin 1 → S) : rotationTransportRow hu B v = rotate hu ∘ v := by
    change Matrix.vecMul (rotate hu ∘ v) (1 : Matrix (Fin 1) (Fin 1) S) = _
    exact Matrix.vecMul_one (rotate hu ∘ v)
  have hf (a : R) : rotate hu (f a) = f a :=
    (rotate_eq_self_iff_mem_range_expand hu hζ hm _).mpr ⟨a, rfl⟩
  have hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1 := map_one _
  have hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y := by
    simp [B, Y]
  have hRows (a : S) := existsUnique_coordinateRows_of_rotationTransport hu hζ hm B Y
    (show IsUnit Y from isUnit_one) hY₀ hBY (row a)
  have hComb (a : Fin m → R) :
      (∀ n, rotationTransportRow hu B (row (f (a n))) = row (f (a n))) ∧
      (∑ n : Fin m, (coordinateRow (K := K) (r := r) ^ (n : ℕ)) (row (f (a n)))) = row (L a) := by
    constructor
    · intro n
      rw [hrw]
      exact funext fun _ => hf (a n)
    · funext j
      simp only [Finset.sum_apply, coordinateRow_pow_apply, row]
      change (∑ n : Fin m, coordinate r ^ (n : ℕ) * f (a n)) =
        ∑ n : Fin m, f (a n) * coordinate r ^ (n : ℕ)
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  show Function.Bijective L
  constructor
  · intro a b hab
    obtain ⟨w, _, hUnique⟩ := hRows (L a)
    have ha := hUnique _ (hComb a)
    have hb := hUnique _ (by rw [hab]; exact hComb b)
    have h := ha.trans hb.symm
    exact funext fun i => (expand_isometry K r m hm).injective (congrFun (congrFun h i) (0 : Fin 1))
  · intro a
    obtain ⟨w, ⟨hw, hs⟩, _⟩ := hRows a
    have hFixed (n : Fin m) : rotate hu (w n 0) = w n 0 := by
      have h := hw n
      rw [hrw] at h
      exact congrFun h 0
    choose b hb using fun n => (rotate_eq_self_iff_mem_range_expand hu hζ hm _).mp (hFixed n)
    have h := congrFun hs (0 : Fin 1)
    simp only [Finset.sum_apply, coordinateRow_pow_apply, row] at h
    refine ⟨b, ?_⟩
    change (∑ n : Fin m, f (b n) * coordinate r ^ (n : ℕ)) = a
    calc
      _ = ∑ n : Fin m, coordinate r ^ (n : ℕ) * w n 0 :=
        Finset.sum_congr rfl fun n _ => by rw [show f (b n) = w n 0 from hb n, mul_comm]
      _ = a := h

/-- A family with a bijective finite linear-combination map is a basis. -/
theorem exists_basis_of_bijective_sum {R M η : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype η] (v : η → M)
    (h : Function.Bijective (fun a : η → R => ∑ i, a i • v i)) :
    ∃ b : Basis η R M, ∀ i, b i = v i := by
  classical
  let L : (η → R) →ₗ[R] M :=
    { toFun := fun a => ∑ i, a i • v i
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  refine ⟨(Pi.basisFun R η).map (LinearEquiv.ofBijective L h), fun i => ?_⟩
  rw [Basis.map_apply, Pi.basisFun_apply]
  change (∑ j : η, (Pi.single i (1 : R) : η → R) j • v j) = v i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The powers below the cover degree form a basis over the smaller Tate
algebra. Here the coefficient field contains a primitive root of the degree. -/
theorem exists_basis_expand_coordinatePow {m : ℕ} [Fact (0 < r ^ m)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hu : ‖ζ‖₊ = 1) :
    letI : Algebra (TateDisk K (r ^ m)) (TateDisk K r) := (expand K r m hm).toAlgebra
    ∃ b : Basis (Fin m) (TateDisk K (r ^ m)) (TateDisk K r),
      ∀ n : Fin m, b n = coordinate r ^ (n : ℕ) := by
  let R := TateDisk K (r ^ m)
  let S := TateDisk K r
  let f : R →+* S := expand K r m hm
  letI : Algebra R S := f.toAlgebra
  exact exists_basis_of_bijective_sum (R := R) (M := S)
    (fun n : Fin m => (coordinate r : S) ^ (n : ℕ)) (bijective_powerCoverExpansion hζ hm hu)

end EValuesFactorization.TateDisk
