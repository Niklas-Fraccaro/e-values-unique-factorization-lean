import EValuesFactorization.GeometricIntegrality
import WideE.HopfPointGroup

/-! A tensor product with one factor replaced by its function field embeds in the product function field. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k S K : Type*} [Field k] [IsAlgClosed k] [CommRing S] [IsDomain S] [Algebra k S]
  [Field K] [Algebra k K] [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]

local notation "B" => (S ⊗[k] S)
local notation "J" => (FractionRing B)

/-- The two factor maps into the product function field extend to the left
factor's function field, giving an exact embedding of that tensor localization. -/
theorem exists_fractionTensorEmbedding :
    letI : IsDomain B := tensorProduct_isDomain_of_isAlgClosed
    let j := IsScalarTower.toAlgHom k S K
    let t := Algebra.TensorProduct.map j (AlgHom.id k S)
    ∃ f : K ⊗[k] S →ₐ[k] J, f.comp t = IsScalarTower.toAlgHom k B J ∧ Function.Injective f := by
  letI : IsDomain B := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (K ⊗[k] S) := tensorProduct_isDomain_of_isAlgClosed
  intro j t
  let l : S →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[k] B := Algebra.TensorProduct.includeRight
  let z := IsScalarTower.toAlgHom k B J
  have hl : Function.Injective l := Algebra.TensorProduct.includeLeft_injective (algebraMap k S).injective
  let l₀ := z.comp l
  have hl₀ : Function.Injective l₀ := (IsFractionRing.injective B J).comp hl
  let g : K →ₐ[k] J := IsFractionRing.liftAlgHom (g := l₀) hl₀
  have hg (a : S) : g (j a) = z (l a) := IsFractionRing.lift_algebraMap (g := l₀.toRingHom) hl₀ a
  let f := tensorPoint g (z.comp r)
  have hf : f.comp t = z := by
    apply Algebra.TensorProduct.ext'
    intro a b
    have h : l a * r b = a ⊗ₜ[k] b := by
      change (a ⊗ₜ[k] (1 : S)) * ((1 : S) ⊗ₜ[k] b) = _
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    simp only [f, t, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      tensorPoint_tmul, hg, ← map_mul, h]
  let i : K →ₐ[k] K ⊗[k] S := Algebra.TensorProduct.includeLeft
  have hi : Function.Injective i := Algebra.TensorProduct.includeLeft_injective (algebraMap k S).injective
  have hj : Function.Injective j := IsFractionRing.injective S K
  have hj₀ {a : S} (ha : a ≠ 0) : j a ≠ 0 := fun h => ha (hj (h.trans (map_zero j).symm))
  have ht (a : S) : t (l a) = i (j a) := by
    change Algebra.TensorProduct.map j (AlgHom.id k S) (a ⊗ₜ[k] (1 : S)) = j a ⊗ₜ[k] (1 : S)
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hClear (x : K ⊗[k] S) : ∃ a : S, a ≠ 0 ∧ ∃ y : B, i (j a) * x = t y := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul x y =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
      have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hb₁ : j b ≠ 0 := hj₀ hb₀
      refine ⟨b, hb₀, a ⊗ₜ[k] y, ?_⟩
      change ((j b) ⊗ₜ[k] (1 : S)) * ((j a / j b) ⊗ₜ[k] y) =
        Algebra.TensorProduct.map j (AlgHom.id k S) (a ⊗ₜ[k] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        one_mul, mul_comm (j b), div_mul_cancel₀ _ hb₁]
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨a₁, ha₁, y₁, hy₁⟩ := hx₁
      obtain ⟨a₂, ha₂, y₂, hy₂⟩ := hx₂
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, l a₂ * y₁ + l a₁ * y₂, ?_⟩
      rw [map_mul, map_mul, mul_add, map_add, map_mul, map_mul, ht, ht, ← hy₁, ← hy₂]
      ac_rfl
  refine ⟨f, hf, (injective_iff_map_eq_zero f).mpr fun x hx => ?_⟩
  obtain ⟨a, ha, y, hy⟩ := hClear x
  have hza : z y = 0 := by
    rw [← AlgHom.congr_fun hf y, AlgHom.comp_apply, ← hy, map_mul, hx, mul_zero]
  have hy₀ : y = 0 := (IsFractionRing.injective B J) (hza.trans (map_zero z).symm)
  rw [hy₀, map_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_left (by
    simpa only [map_zero] using hi.ne (hj₀ ha))

end EValuesFactorization
