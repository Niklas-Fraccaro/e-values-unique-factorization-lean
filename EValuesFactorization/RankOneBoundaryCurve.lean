import EValuesFactorization.BruhatDoubleCosets

/-! The punctured Weyl root curve has an explicitly parametrized torus factor. -/

namespace EValuesFactorization

variable {k G : Type*} [Field k] [Group G]

/-- The square of the Weyl word is the inverse coroot at `-1`. -/
theorem bruhatSimple_square_eq_coroot_inv (n : G) (x y : k → G) (z : kˣ → G)
    (hx : x (-1) = (x 1)⁻¹) (hy : y 1 = (y (-1))⁻¹) (hn : n = x 1 * y (-1) * x 1)
    (hExchange : ∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * z t * n * x (-↑t)) :
    n * n = (z (-1))⁻¹ := by
  have hRel : y 1 = x 1 * z (-1) * n * x 1 := by
    simpa using hExchange (-1 : kˣ)
  have hInv : n⁻¹ = x (-1) * y 1 * x (-1) := by
    rw [hn, hx, hy]
    group
  have hK : n⁻¹ = z (-1) * n := by
    rw [hInv, hRel, hx]
    group
  calc
    n * n = (z (-1))⁻¹ * (z (-1) * n) * n := by group
    _ = _ := by rw [← hK, mul_assoc, inv_mul_cancel, mul_one]

/-- The rank-one specialization along the negative-coweight orientation
has middle factor exactly the coroot at the curve parameter. -/
theorem rankOneBoundaryCurve_gaussFactorization
    (n : G) (x y : k → G) (z : kˣ →* G)
    (hSquare : n * n = (z (-1))⁻¹)
    (hConj : ∀ t : kˣ, n * z t * n⁻¹ = z t⁻¹)
    (hExchange : ∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * z t * n * x (-↑t))
    (s : kˣ) :
    n * y (s : k) = (n * x (↑s⁻¹) * n⁻¹) * z s * x (↑s⁻¹) := by
  let t : kˣ := -s⁻¹
  have ht₁ : -(↑t⁻¹ : k) = (s : k) := by simp [t]
  have ht₂ : -(↑t : k) = (↑s⁻¹ : k) := by simp [t]
  have ht₃ : t⁻¹ * (-1 : kˣ)⁻¹ = s := by simp [t]
  have he := hExchange t
  rw [ht₁, ht₂] at he
  rw [he]
  calc
    n * (x (↑s⁻¹) * z t * n * x (↑s⁻¹)) =
        (n * x (↑s⁻¹) * n⁻¹) * ((n * z t * n⁻¹) * (n * n)) * x (↑s⁻¹) := by group
    _ = _ := by rw [hConj, hSquare, ← map_inv, ← map_mul, ht₃]

end EValuesFactorization
