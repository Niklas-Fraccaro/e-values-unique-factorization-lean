import EValuesFactorization.StageEmbeddingLimit
import EValuesFactorization.ExhaustiveHopfOperations
import WideE.GaloisKernelReduction

/-! Compatible Hopf coordinates on an exhaustive union make that union the
coordinate algebra of the inverse limit of the stage groups. -/

namespace EValuesFactorization

noncomputable section

open Function StrictEUnit WideE
open scoped TensorProduct

variable {k C D : Type*} [CommRing k] [CommRing C] [CommRing D]
  [HopfAlgebra k C] [HopfAlgebra k D]

private theorem hopfAntipode_comp_bialgHom (f : C →ₐc[k] D) :
    (hopfAntipodeAlgHom k D).comp (f : C →ₐ[k] D) =
      (f : C →ₐ[k] D).comp (hopfAntipodeAlgHom k C) := by
  letI : Group (D →ₐ[k] D) := hopfPointGroup
  letI : Group (C →ₐ[k] D) := hopfPointGroup
  exact (hopfPointPrecompose (A := D) f).map_inv (AlgHom.id k D)

variable {A : Type*} [CommRing A] [Algebra k A]
  {H : ℕ → Type*} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  (j : ∀ n, H n →ₐ[k] A) (hj : ∀ n, Injective (j n))
  (cover : ∀ a : A, ∃ (n : ℕ) (x : H n), j n x = a)
  (f : ∀ n m, n ≤ m → H n →ₐc[k] H m)

local notation "f₀" => (fun (n m : ℕ) (h : n ≤ m) => (f n m h : H n →ₐ[k] H m))
variable (hf : ∀ n m h, (j m).comp (f n m h : H n →ₐ[k] H m) = j n)

private def exhaustiveStageCounit :
    {ε : A →ₐ[k] k // ∀ n x, ε (j n x) = Coalgebra.counit (R := k) x} := by
  let ε := algHomOfExhaustiveStageEmbeddings j hj cover f₀ hf (fun n => Bialgebra.counitAlgHom k (H n))
    (fun n m h => BialgHomClass.counitAlgHom_comp (f n m h))
  exact ⟨ε.1, fun n x => DFunLike.congr_fun (ε.2 n) x⟩

private def exhaustiveStageComul :
    {Δ : A →ₐ[k] A ⊗[k] A // ∀ n x, Δ (j n x) =
      TensorProduct.map (j n).toLinearMap (j n).toLinearMap (Coalgebra.comul (R := k) x)} := by
  let g (n : ℕ) := (Algebra.TensorProduct.map (j n) (j n)).comp (Bialgebra.comulAlgHom k (H n))
  have hg (n m : ℕ) (h : n ≤ m) : (g m).comp (f₀ n m h) = g n := by
    dsimp only [g]
    rw [AlgHom.comp_assoc, ← BialgHomClass.map_comp_comulAlgHom (f n m h), ← AlgHom.comp_assoc]
    have he : (Algebra.TensorProduct.map (j m) (j m)).comp
        (Algebra.TensorProduct.map (f₀ n m h) (f₀ n m h)) =
        Algebra.TensorProduct.map (j n) (j n) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
      exact congrArg₂ (TensorProduct.tmul k) (DFunLike.congr_fun (hf n m h) a)
        (DFunLike.congr_fun (hf n m h) b)
    rw [he]
  let Δ := algHomOfExhaustiveStageEmbeddings j hj cover f₀ hf g hg
  exact ⟨Δ.1, fun n x => DFunLike.congr_fun (Δ.2 n) x⟩

private def exhaustiveStageAntipode :
    {S : A →ₐ[k] A // ∀ n x, S (j n x) = j n (HopfAlgebra.antipode (R := k) x)} := by
  let g (n : ℕ) := (j n).comp (hopfAntipodeAlgHom k (H n))
  have hg (n m : ℕ) (h : n ≤ m) : (g m).comp (f₀ n m h) = g n := by
    dsimp only [g]
    rw [AlgHom.comp_assoc, hopfAntipode_comp_bialgHom (f n m h), ← AlgHom.comp_assoc, hf]
  let S := algHomOfExhaustiveStageEmbeddings j hj cover f₀ hf g hg
  refine ⟨S.1, fun n x => ?_⟩
  have hx : S.1 (j n x) = j n (hopfAntipodeAlgHom k (H n) x) :=
    DFunLike.congr_fun (S.2 n) x
  simpa only [hopfAntipodeAlgHom_apply] using hx

/-- The actual algebra exhausted by the embedded stages inherits their Hopf structure. -/
def exhaustiveStageHopfAlgebra : HopfAlgebra k A :=
  let ε := exhaustiveStageCounit j hj cover f hf
  let Δ := exhaustiveStageComul j hj cover f hf
  let S := exhaustiveStageAntipode j hj cover f hf
  hopfAlgebraOfExhaustiveOperations j cover ε.1 Δ.1 S.1 ε.2 Δ.2 S.2

/-- Every stage embedding preserves the Hopf coordinates of the union. -/
def exhaustiveStageBialgHom (n : ℕ) :
    letI := exhaustiveStageHopfAlgebra j hj cover f hf
    H n →ₐc[k] A := by
  letI := exhaustiveStageHopfAlgebra j hj cover f hf
  refine BialgHom.ofAlgHom (j n) ?_ ?_
  · apply LinearMap.ext
    exact (exhaustiveStageCounit j hj cover f hf).2 n
  · apply LinearMap.ext
    intro x
    exact ((exhaustiveStageComul j hj cover f hf).2 n x).symm

end

end EValuesFactorization
