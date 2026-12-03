import EValuesFactorization.RankOneBigCellMultiplication
import WideE.HopfPointGroup

/-! The rank-one Gauss formula in actual affine group points over a field. -/

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

variable {k J H ι : Type*} [Field k] [Field J] [CharZero J] [Algebra k J]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

local notation "G" => (H →ₐ[k] J)
local notation "Mat" => Matrix ι ι J
local notation "exp" => IsNilpotent.exp

/-- In the faithful coordinate representation, the root Gauss formula
identifies the translated group point, with the torus multiplier given by
the selected coroot over the same coefficient field. -/
theorem root_mul_gaussPoint
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (w : ι → ℤ) (E F : Mat) (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : J))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (x y : J → G) (z : Jˣ → G)
    (hx : ∀ t, U.val.map (x t) = exp (t • E))
    (hy : ∀ t, U.val.map (y t) = exp (t • F))
    (hz : ∀ v, U.val.map (z v) = integralWeightDiagonal w v)
    (Q Q' D P : G) (a b scale : J) (v : Jˣ) (hv : (v : J) = 1 + a * b)
    (hQ : hopfPointMul (x a) Q = hopfPointMul Q' (x a))
    (hD : ∀ c, hopfPointMul (x c) D = hopfPointMul D (x (scale * c))) :
    letI : Group G := hopfPointGroup
    x a * (Q * y b * D * P) = (Q' * y (b / ↑v)) * (z v * D) * (x (scale * (a / ↑v)) * P) := by
  letI : Group G := hopfPointGroup
  let ρ := hopfPointMatrix (A := J) U hΔ hε
  have hMul (p q : G) : U.val.map (p * q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul ρ p q)
  have hMatQ : exp (a • E) * U.val.map Q = U.val.map Q' * exp (a • E) := by
    change x a * Q = Q' * x a at hQ
    have hh := congrArg (fun p : G => U.val.map p) hQ
    simpa only [hMul, hx] using hh
  have hMatD (c : J) : exp (c • E) * U.val.map D =
      U.val.map D * exp ((scale * c) • E) := by
    have hh := congrArg (fun p : G => U.val.map p) (hD c)
    change U.val.map (x c * D) = U.val.map (D * x (scale * c)) at hh
    simpa only [hMul, hx] using hh
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have hMat := simpleRoot_mul_bigCell_coordinates w E F (U.val.map Q) (U.val.map Q')
    (U.val.map D) (U.val.map P) h hE hF a b scale v hv hMatQ hMatD
  have he : U.val.map (x a * (Q * y b * D * P)) =
      U.val.map ((Q' * y (b / ↑v)) * (z v * D) * (x (scale * (a / ↑v)) * P)) := by
    simpa only [hMul, hx, hy, hz] using hMat
  exact congrArg (fun M : Mat => M i j) he

end EValuesFactorization
