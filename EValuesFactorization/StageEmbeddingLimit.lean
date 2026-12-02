import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-! Compatible algebra maps defined on a nested family of embedded stages
extend uniquely to its exhaustive union. -/

namespace EValuesFactorization

noncomputable section

open Function

variable {k A C : Type*} [CommRing k] [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
  {H : ℕ → Type*} [∀ n, CommRing (H n)] [∀ n, Algebra k (H n)]
  (j : ∀ n, H n →ₐ[k] A) (hj : ∀ n, Injective (j n))
  (cover : ∀ a : A, ∃ (n : ℕ) (x : H n), j n x = a)
  (f : ∀ n m, n ≤ m → H n →ₐ[k] H m)
  (hf : ∀ n m h, (j m).comp (f n m h) = j n)
  (g : ∀ n, H n →ₐ[k] C)
  (hg : ∀ n m h, (g m).comp (f n m h) = g n)

/-- Extend the compatible maps on abstract stages using their actual images
in the ambient algebra. -/
def algHomOfExhaustiveStageEmbeddings :
    {φ : A →ₐ[k] C // ∀ n, φ.comp (j n) = g n} := by
  let D (n : ℕ) := (j n).range
  let e (n : ℕ) : H n ≃ₐ[k] D n := AlgEquiv.ofInjective (j n) (hj n)
  let t (n : ℕ) : D n →ₐ[k] C := (g n).comp (e n).symm.toAlgHom
  have hD : Monotone D := by
    intro n m h
    rintro a ⟨x, rfl⟩
    exact ⟨f n m h x, DFunLike.congr_fun (hf n m h) x⟩
  have htop : (⊤ : Subalgebra k A) = ⨆ n, D n := by
    apply le_antisymm ?_ le_top
    intro a _
    obtain ⟨n, x, rfl⟩ := cover a
    exact le_iSup D n ⟨x, rfl⟩
  have he (n : ℕ) (x : D n) : j n ((e n).symm x) = (x : A) :=
    congrArg Subtype.val ((e n).apply_symm_apply x)
  have ht (n m : ℕ) (h : D n ≤ D m) : t n = (t m).comp (Subalgebra.inclusion h) := by
    apply AlgHom.ext
    intro z
    let a := (e n).symm z
    let b := (e m).symm (Subalgebra.inclusion h z)
    let l := max n m
    let hn : n ≤ l := le_max_left n m
    let hm : m ≤ l := le_max_right n m
    have hab : f n l hn a = f m l hm b := by
      apply hj l
      exact (DFunLike.congr_fun (hf n l hn) a).trans
        ((he n z).trans ((he m (Subalgebra.inclusion h z)).symm.trans
          (DFunLike.congr_fun (hf m l hm) b).symm))
    change g n a = g m b
    exact (DFunLike.congr_fun (hg n l hn) a).symm.trans
      ((congrArg (g l) hab).trans (DFunLike.congr_fun (hg m l hm) b))
  let u := Subalgebra.iSupLift D hD.directed_le t ht ⊤ htop
  refine ⟨u.comp (Subalgebra.topEquiv : (⊤ : Subalgebra k A) ≃ₐ[k] A).symm, fun n => ?_⟩
  apply AlgHom.ext
  intro x
  change u (Subalgebra.inclusion (le_top : D n ≤ ⊤) (e n x)) = g n x
  rw [Subalgebra.iSupLift_inclusion D]
  change g n ((e n).symm (e n x)) = g n x
  rw [AlgEquiv.symm_apply_apply]

include cover in
theorem algHomOfExhaustiveStageEmbeddings_unique {p q : A →ₐ[k] C}
    (h : ∀ n, p.comp (j n) = q.comp (j n)) : p = q := by
  apply AlgHom.ext
  intro x
  obtain ⟨n, a, rfl⟩ := cover x
  exact DFunLike.congr_fun (h n) a

end

end EValuesFactorization
