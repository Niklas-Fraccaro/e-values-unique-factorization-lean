import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Stable finite-dimensional truncations compute the dimension of a cokernel. -/

noncomputable section

namespace EValuesFactorization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For an injective linear operator, the exact preimages of an exhausting
filtration give finite-dimensional quotient stages. An eventual dimension
difference is the dimension of the entire cokernel. -/
theorem finiteDimensional_quotient_range_and_finrank_of_filtered
    (D : V →ₗ[K] V) (hD : Function.Injective D)
    (B C : ℕ → Submodule K V) (hMono : Monotone C) (hExhaustive : (⨆ n, C n) = ⊤)
    (N d : ℕ) (hFinite : ∀ n ≥ N, FiniteDimensional K (C n))
    (hPreimage : ∀ n ≥ N, (C n).comap D = B n)
    (hRank : ∀ n ≥ N, Module.finrank K (C n) - Module.finrank K (B n) = d) :
    FiniteDimensional K (V ⧸ LinearMap.range D) ∧
      Module.finrank K (V ⧸ LinearMap.range D) = d := by
  let Q := V ⧸ LinearMap.range D
  let π : V →ₗ[K] Q := (LinearMap.range D).mkQ
  let w (n : ℕ) : C n →ₗ[K] Q := π.comp (C n).subtype
  let F (n : ℕ) := (C n).map π
  have hRange (n : ℕ) : LinearMap.range (w n) = F n := by
    rw [show w n = π.comp (C n).subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  have hFFinite (n : ℕ) (hn : N ≤ n) : FiniteDimensional K (F n) := by
    letI : FiniteDimensional K (C n) := hFinite n hn
    rw [← hRange n]
    infer_instance
  have hKer (n : ℕ) (hn : N ≤ n) :
      Module.finrank K (LinearMap.ker (w n)) = Module.finrank K (B n) := by
    have hInto (x : B n) : D x ∈ C n := by
      have hx : (x : V) ∈ (C n).comap D := (hPreimage n hn).symm ▸ x.property
      exact hx
    let g : B n →ₗ[K] C n := (D.comp (B n).subtype).codRestrict (C n) hInto
    have hg (x : B n) : g x ∈ LinearMap.ker (w n) := by
      change π (D x) = 0
      change D x ∈ LinearMap.ker π
      rw [show π = (LinearMap.range D).mkQ from rfl, Submodule.ker_mkQ]
      exact LinearMap.mem_range_self D (x : V)
    let g' : B n →ₗ[K] LinearMap.ker (w n) := g.codRestrict _ hg
    have hinj : Function.Injective g' := by
      intro x y he
      apply Subtype.ext
      apply hD
      exact congrArg (fun z : LinearMap.ker (w n) => ((z : C n) : V)) he
    have hsurj : Function.Surjective g' := by
      intro z
      have hz : ((z : C n) : V) ∈ LinearMap.range D :=
        (Submodule.Quotient.mk_eq_zero (p := LinearMap.range D)).mp z.property
      obtain ⟨x, hx⟩ := hz
      have hxB : x ∈ B n := by
        rw [← hPreimage n hn]
        change D x ∈ C n
        rw [hx]
        exact (z : C n).property
      refine ⟨⟨x, hxB⟩, ?_⟩
      exact Subtype.ext (Subtype.ext hx)
    exact (LinearEquiv.ofBijective g' ⟨hinj, hsurj⟩).finrank_eq.symm
  have hFRank (n : ℕ) (hn : N ≤ n) : Module.finrank K (F n) = d := by
    letI : FiniteDimensional K (C n) := hFinite n hn
    have hNullity := (w n).finrank_range_add_finrank_ker
    rw [hRange n, hKer n hn] at hNullity
    have hDifference := hRank n hn
    omega
  have hFMono : Monotone F := fun _ _ h => Submodule.map_mono (hMono h)
  have hFStable (n : ℕ) (hn : N ≤ n) : F N = F n := by
    letI := hFFinite n hn
    apply Submodule.eq_of_le_of_finrank_eq (hFMono hn)
    rw [hFRank N le_rfl, hFRank n hn]
  have hFExhaustive : (⨆ n, F n) = ⊤ := by
    change (⨆ n, (C n).map π) = ⊤
    rw [← Submodule.map_iSup, hExhaustive, Submodule.map_top]
    exact Submodule.range_mkQ _
  have hFTop : F N = ⊤ := by
    apply top_unique
    rw [← hFExhaustive]
    apply iSup_le
    intro n
    rcases le_total n N with hn | hn
    · exact hFMono hn
    · exact (hFStable n hn).ge
  letI : FiniteDimensional K (C N) := hFinite N le_rfl
  have hSurj : Function.Surjective (w N) := LinearMap.range_eq_top.mp ((hRange N).trans hFTop)
  refine ⟨FiniteDimensional.of_surjective _ hSurj, ?_⟩
  calc
    Module.finrank K Q = Module.finrank K (⊤ : Submodule K Q) :=
      (Submodule.topEquiv (R := K) (M := Q)).finrank_eq.symm
    _ = Module.finrank K (F N) := by rw [hFTop]
    _ = d := hFRank N le_rfl

end EValuesFactorization
