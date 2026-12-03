import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Group

/-! The rank-one exchange gives the two alternatives in multiplication of Bruhat cells. -/

namespace EValuesFactorization

variable {G k : Type*} [Group G]

/-- The square of a rank-one Weyl word is in the Borel subgroup containing
its coroot family. -/
theorem bruhatSimple_square_of_exchange [Field k] (B : Subgroup G) (n : G)
    (x y : k → G) (z : kˣ → G) (hz : ∀ t, z t ∈ B)
    (hx : x (-1) = (x 1)⁻¹) (hy : y 1 = (y (-1))⁻¹)
    (hn : n = x 1 * y (-1) * x 1)
    (hExchange : ∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * z t * n * x (-↑t)) :
    n * n ∈ B := by
  have hRel : y 1 = x 1 * z (-1) * n * x 1 := by
    simpa using hExchange (-1 : kˣ)
  have hInv : n⁻¹ = x (-1) * y 1 * x (-1) := by
    rw [hn, hx, hy]
    group
  have hK : n⁻¹ = z (-1) * n := by
    rw [hInv, hRel, hx]
    group
  have hCancel : z (-1) * (n * n) = 1 := by
    rw [← mul_assoc, ← hK, inv_mul_cancel]
  have hSquare : n * n = (z (-1))⁻¹ := by
    calc
      n * n = (z (-1))⁻¹ * (z (-1) * (n * n)) := by group
      _ = (z (-1))⁻¹ := by rw [hCancel, mul_one]
  rw [hSquare]
  exact B.inv_mem (hz (-1))

/-- Left multiplication by a Weyl representative sends a double coset
into the double cosets indexed by multiplication by that reflection and the original element. -/
theorem bruhatDoubleCoset_mul_simple [Field k] (B : Subgroup G) (n w : G)
    (x y : k → G) (z : kˣ → G)
    (hx : ∀ t, x t ∈ B) (hz : ∀ t, z t ∈ B) (hZero : x 0 = 1)
    (hMove : ∀ a ∈ B, ∃ b ∈ B, ∃ t, n * a = b * n * x t)
    (hExchange : ∀ t : kˣ, y (-↑t⁻¹) = x (-↑t) * z t * n * x (-↑t))
    (hWeight : (∀ t, w⁻¹ * x t * w ∈ B) ∨ ∀ t, w⁻¹ * y t * w ∈ B)
    {a b : G} (ha : a ∈ B) (hb : b ∈ B) :
    (∃ u ∈ B, ∃ v ∈ B, n * (a * w * b) = u * (n * w) * v) ∨
      ∃ u ∈ B, ∃ v ∈ B, n * (a * w * b) = u * w * v := by
  obtain ⟨c, hc, t, ht⟩ := hMove a ha
  have hStart : n * (a * w * b) = c * n * x t * w * b := by
    rw [← ht]
    group
  rcases hWeight with hPos | hNeg
  · refine Or.inl ⟨c, hc, (w⁻¹ * x t * w) * b, B.mul_mem (hPos t) hb, ?_⟩
    rw [hStart]
    group
  by_cases h : t = 0
  · exact Or.inl ⟨c, hc, b, hb, by rw [hStart, h, hZero, mul_one, mul_assoc c]⟩
  let r := Units.mk0 (-t) (neg_ne_zero.mpr h)
  have hr : -(↑r : k) = t := neg_neg t
  have he := hExchange r
  rw [hr] at he
  let d := x t * z r
  have hd : d ∈ B := B.mul_mem (hx t) (hz r)
  have hnx : n * x t = d⁻¹ * y (-↑r⁻¹) := by
    rw [he]
    change n * x t = d⁻¹ * (d * n * x t)
    group
  refine Or.inr ⟨c * d⁻¹, B.mul_mem hc (B.inv_mem hd), (w⁻¹ * y (-↑r⁻¹) * w) * b,
    B.mul_mem (hNeg _) hb, ?_⟩
  rw [hStart, mul_assoc c n, hnx]
  group

/-- The two alternatives for the simple representatives and group generation
cover the group by the Weyl double cosets. -/
theorem exists_bruhatDoubleCoset_of_generation (B N : Subgroup G) (S : Set G)
    (hSN : S ⊆ N) (hSquare : ∀ n ∈ S, n * n ∈ B)
    (hGen : Subgroup.closure ((B : Set G) ∪ S) = ⊤)
    (hStep : ∀ n ∈ S, ∀ w ∈ N, ∀ a ∈ B, ∀ b ∈ B,
      (∃ u ∈ B, ∃ v ∈ B, n * (a * w * b) = u * (n * w) * v) ∨
        ∃ u ∈ B, ∃ v ∈ B, n * (a * w * b) = u * w * v)
    (g : G) : ∃ w ∈ N, ∃ a ∈ B, ∃ b ∈ B, g = a * w * b := by
  let C (x : G) := ∃ w ∈ N, ∃ a ∈ B, ∃ b ∈ B, x = a * w * b
  have hB (a : G) (ha : a ∈ B) (g : G) (hg : C g) : C (a * g) := by
    obtain ⟨w, hw, u, hu, v, hv, rfl⟩ := hg
    exact ⟨w, hw, a * u, B.mul_mem ha hu, v, hv, by simp only [mul_assoc]⟩
  have hS (n : G) (hn : n ∈ S) (g : G) (hg : C g) : C (n * g) := by
    obtain ⟨w, hw, a, ha, b, hb, rfl⟩ := hg
    rcases hStep n hn w hw a ha b hb with ⟨u, hu, v, hv, he⟩ | ⟨u, hu, v, hv, he⟩
    · exact ⟨n * w, N.mul_mem (hSN hn) hw, u, hu, v, hv, he⟩
    · exact ⟨w, hw, u, hu, v, hv, he⟩
  have hg : g ∈ Subgroup.closure ((B : Set G) ∪ S) := hGen ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction_left (p := fun g _ => C g) ?_ ?_ ?_ hg
  · exact ⟨1, N.one_mem, 1, B.one_mem, 1, B.one_mem, by simp only [one_mul]⟩
  · intro a ha b _ hb
    exact ha.elim (fun h => hB a h b hb) (fun h => hS a h b hb)
  · intro a ha b _ hb
    rcases ha with ha | ha
    · exact hB a⁻¹ (B.inv_mem ha) b hb
    have h := hB (a * a)⁻¹ (B.inv_mem (hSquare a ha)) (a * b) (hS a ha b hb)
    have he : (a * a)⁻¹ * (a * b) = a⁻¹ * b := by group
    exact he ▸ h

end EValuesFactorization
