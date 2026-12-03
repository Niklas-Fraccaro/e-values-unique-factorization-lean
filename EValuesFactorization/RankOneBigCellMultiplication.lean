import EValuesFactorization.RankOneGaussExchange

/-! Left multiplication by a simple root in Gauss coordinates. -/

noncomputable section

namespace EValuesFactorization

open LieAlgebra
open scoped Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "exp" => IsNilpotent.exp

/-- In the Gauss coordinates, a positive simple-root multiplication changes
the torus coordinate by the coroot at one plus the product of the two parameters.
The omitted-root factor is conjugated and the original torus rescales the last root factor. -/
theorem simpleRoot_mul_bigCell_coordinates (w : ι → ℤ) (E F Q Q' D P : Mat)
    (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : k))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (a b scale : k) (u : kˣ) (hu : (u : k) = 1 + a * b)
    (hQ : exp (a • E) * Q = Q' * exp (a • E))
    (hD : ∀ c : k, exp (c • E) * D = D * exp ((scale * c) • E)) :
    exp (a • E) * (Q * exp (b • F) * D * P) =
      (Q' * exp ((b / ↑u) • F)) * (integralWeightDiagonal w u * D) *
        (exp ((scale * (a / ↑u)) • E) * P) := by
  calc
    _ = (exp (a • E) * Q) * exp (b • F) * D * P := by noncomm_ring
    _ = Q' * (exp (a • E) * exp (b • F)) * D * P := by
      rw [hQ]
      noncomm_ring
    _ = (Q' * exp ((b / ↑u) • F)) * integralWeightDiagonal w u * (exp ((a / ↑u) • E) * D) * P := by
      rw [rankOneGaussExchange_over_field w E F h hE hF a b u hu]
      noncomm_ring
    _ = _ := by
      rw [hD]
      noncomm_ring

end EValuesFactorization
