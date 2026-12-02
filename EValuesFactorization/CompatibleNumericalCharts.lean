import EValuesFactorization.HopfPointTower

/-! Compatible points and charts from maps that work over all marked fibers. -/

namespace EValuesFactorization

noncomputable section

open Function

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k]
  {V : ℕ → Type v} {H : ℕ → Type u} [∀ n, CommRing (V n)] [∀ n, Algebra k (V n)]
  [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k (H n)]

/-- Point-compatible transitions automatically provide a simultaneous choice
of compatible charts through any specified first point. -/
theorem exists_compatibleNumericalCharts
    (f : ∀ n, V n →ₐ[k] V (n + 1)) (hf : ∀ n, Injective (f n))
    (p₀ : V 0 →ₐ[k] k) (p₁ : ∀ n, V n →ₐ[k] k)
    (e : ∀ n, (V n →ₐ[k] k) → V n ≃ₐ[k] H n)
    (h : ∀ n, ∃ j : H n →ₐc[k] H (n + 1), Injective j ∧
      ∀ p : V n →ₐ[k] k, ∀ t : V (n + 1) →ₐ[k] k,
        t.comp (f n) = p → ∀ v, e (n + 1) t (f n v) = j (e n p v)) :
    ∃ (j : ∀ n, H n →ₐc[k] H (n + 1)) (p : ∀ n, V n →ₐ[k] k), p 0 = p₀ ∧
      (∀ n, (p (n + 1)).comp (f n) = p n) ∧ (∀ n, Injective (j n)) ∧
      ∀ n v, e (n + 1) (p (n + 1)) (f n v) = j n (e n (p n) v) := by
  choose j hj he using h
  have hs (n : ℕ) : Surjective (fun t : V (n + 1) →ₐ[k] k => t.comp (f n)) := by
    let t := p₁ (n + 1)
    let p := t.comp (f n)
    have hc : (e (n + 1) t).toAlgHom.comp (f n) = (j n : H n →ₐ[k] H (n + 1)).comp
        (e n p).toAlgHom :=
      AlgHom.ext (he n p t rfl)
    exact pointRestriction_surjective_of_hopf_coordinates
      (k := k) (Q := H n) (H := H (n + 1)) (R := V n) (S := V (n + 1))
      (f n) (hf n) (e n p) (e (n + 1) t) (j n) hc
  obtain ⟨p, hp₀, hp⟩ := exists_compatiblePoints_of_surjective V f p₀ hs
  exact ⟨j, p, hp₀, hp, hj, fun n => he n (p n) (p (n + 1)) (hp n)⟩

end

end EValuesFactorization
