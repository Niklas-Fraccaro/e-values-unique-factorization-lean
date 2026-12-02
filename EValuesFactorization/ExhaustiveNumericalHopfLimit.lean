import EValuesFactorization.ExhaustiveStageHopfAlgebra
import EValuesFactorization.BialgHomTower

/-! A Hopf limit with its original evaluation map and stage embeddings. -/

namespace EValuesFactorization

noncomputable section

open Function

variable {k A C : Type*} [CommRing k] [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
  {H : ℕ → Type*} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]

/-- The Hopf structure on an exhaustive union retains the given embeddings as
functions and keeps the original numerical evaluation. -/
theorem exists_exhaustiveNumericalHopfLimit
    (f : ∀ n, H n →ₐc[k] H (n + 1)) (j : ∀ n, H n →ₐ[k] A)
    (hj : ∀ n, Injective (j n)) (cover : ∀ a : A, ∃ n x, j n x = a)
    (hstep : ∀ n, (j (n + 1)).comp (f n : H n →ₐ[k] H (n + 1)) = j n)
    (eval : A →ₐ[k] C) :
    ∃ hp : HopfAlgebra k A,
      letI : HopfAlgebra k A := hp
      letI : Algebra k A := hp.toBialgebra.toAlgebra
      ∃ (e : A →ₐ[k] C) (i : ∀ n, H n →ₐc[k] A),
        (∀ x, e x = eval x) ∧ (∀ n x, i n x = j n x) ∧
        (∀ n, Injective (i n)) ∧ (∀ a : A, ∃ n x, i n x = a) ∧
        (∀ n, (i (n + 1)).comp (f n) = i n) := by
  let g := bialgHomTowerTransition f
  have hg (n m : ℕ) (h : n ≤ m) : (j m).comp (g n m h : H n →ₐ[k] H m) = j n :=
    algHom_comp_bialgHomTowerTransition f j hstep h
  let hp := exhaustiveStageHopfAlgebra j hj cover g hg
  letI : HopfAlgebra k A := hp
  letI : Algebra k A := hp.toBialgebra.toAlgebra
  let i (n : ℕ) := exhaustiveStageBialgHom j hj cover g hg n
  have hi (n : ℕ) (x : H n) : i n x = j n x := rfl
  refine ⟨hp, eval, i, fun _ => rfl, hi, ?_, ?_, ?_⟩
  · intro n x y h
    apply hj n
    simpa only [hi] using h
  · intro a
    obtain ⟨n, x, hx⟩ := cover a
    exact ⟨n, x, (hi n x).trans hx⟩
  · intro n
    apply DFunLike.ext
    intro x
    exact (hi (n + 1) (f n x)).trans ((DFunLike.congr_fun (hstep n) x).trans (hi n x).symm)

end

end EValuesFactorization
