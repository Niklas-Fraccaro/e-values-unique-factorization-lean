import EValuesFactorization.StageEmbeddingLimit
import EValuesFactorization.CharacterTowerSections
import EValuesFactorization.SplitHopfTensor

/-! Compatible coefficient maps and sections split the entire exhaustive algebra
as the character algebra tensored with the coordinate ring of its kernel. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

section ExhaustiveMorphisms

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [HopfAlgebra k A] [HopfAlgebra k B] {D : ℕ → Type*}
  [∀ n, CommRing (D n)] [∀ n, HopfAlgebra k (D n)]
  (j : ∀ n, D n →ₐc[k] A)
  (cover : ∀ a : A, ∃ (n : ℕ) (u : D n), j n u = a)
  (F : A →ₐ[k] B) (g : ∀ n, D n →ₐc[k] B)
  (hF : ∀ n, F.comp (j n : D n →ₐ[k] A) = (g n : D n →ₐ[k] B))

/-- An algebra map preserves the Hopf coordinates when it does so on
every stage of an exhaustive family of Hopf maps. -/
def bialgHomOfExhaustiveStages : A →ₐc[k] B := by
  refine BialgHom.ofAlgHom F ?_ ?_
  · apply LinearMap.ext
    intro a
    obtain ⟨n, x, rfl⟩ := cover a
    change (Bialgebra.counitAlgHom k B) (F (j n x)) = (Bialgebra.counitAlgHom k A) (j n x)
    rw [show F (j n x) = g n x from DFunLike.congr_fun (hF n) x]
    exact (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp (g n)) x).trans
      (DFunLike.congr_fun (BialgHomClass.counitAlgHom_comp (j n)) x).symm
  · apply LinearMap.ext
    intro a
    obtain ⟨n, x, rfl⟩ := cover a
    change TensorProduct.map F.toLinearMap F.toLinearMap (Coalgebra.comul (R := k) (j n x)) =
      Coalgebra.comul (R := k) (F (j n x))
    have hcomp : F.toLinearMap.comp (j n : D n →ₗ[k] A) = (g n : D n →ₗ[k] B) := by
      apply LinearMap.ext
      intro y
      exact DFunLike.congr_fun (hF n) y
    rw [← CoalgHomClass.map_comp_comul_apply (R := k) (j n), ← LinearMap.comp_apply,
      ← TensorProduct.map_comp]
    change TensorProduct.map (F.toLinearMap.comp (j n : D n →ₗ[k] A))
      (F.toLinearMap.comp (j n : D n →ₗ[k] A)) (Coalgebra.comul (R := k) x) = _
    rw [hcomp, show F (j n x) = g n x from DFunLike.congr_fun (hF n) x]
    exact CoalgHomClass.map_comp_comul_apply (R := k) (g n) x

end ExhaustiveMorphisms

section Split

variable {k G A : Type*} [CommRing k] [AddCommGroup G] [CommRing A] [HopfAlgebra k A]
  {H : ℕ → Type*} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  (V : ℕ → AddSubgroup G) (hV : Monotone V)
  (coverV : ∀ a : G, ∃ n, a ∈ V n)
  (j : ∀ n, H n →ₐc[k] A) (hj : ∀ n, Injective (j n))
  (coverA : ∀ a : A, ∃ (n : ℕ) (x : H n), j n x = a)
  (φ : ∀ n m, n ≤ m → H n →ₐc[k] H m)
  (hφ : ∀ n m h, (j m).comp (φ n m h) = j n)

local notation "K" => AddMonoidAlgebra k
local notation "M" => AddMonoidAlgebra.mapDomainBialgHom k
local notation "v" => (fun (n m : ℕ) (h : n ≤ m) => AddSubgroup.inclusion (hV h))

include coverV hj coverA hφ in
/-- Stagewise character inclusions and compatible sections give a section of
the quotient by all characters on the full algebra. -/
theorem exists_globalCharacterHopfSection
    (b : ∀ n, K (V n) →ₐc[k] H n)
    (hb : ∀ n m h, (φ n m h).comp (b n) = (b m).comp (M (v n m h)))
    (s : ∀ n, H n →ₐc[k] K G)
    (hs : ∀ n m h, (s m).comp (φ n m h) = s n)
    (hsb : ∀ n, (s n).comp (b n) = M (V n).subtype) :
    ∃ (i : K G →ₐc[k] A) (r : A →ₐc[k] K G),
      r.comp i = BialgHom.id k (K G) ∧
      ∀ n, i.comp (M (V n).subtype) = (j n).comp (b n) := by
  let jV (n : ℕ) := M (V n).subtype
  let φV (n m : ℕ) (h : n ≤ m) := M (v n m h)
  have hφV (n m : ℕ) (h : n ≤ m) : (jV m).comp (φV n m h) = jV n := by
    change (M (V m).subtype).comp (M (v n m h)) = M (V n).subtype
    rw [← AddMonoidAlgebra.mapDomainBialgHom_comp]
    rfl
  have hjV (n : ℕ) : Injective (jV n) :=
    Finsupp.mapDomain_injective (show Injective (V n).subtype from Subtype.val_injective)
  have hcoverV (x : K G) : ∃ (n : ℕ) (y : K (V n)), jV n y = x :=
    exists_subgroupGroupAlgebra_stage V hV coverV x
  let g (n : ℕ) := (j n).comp (b n)
  have hg (n m : ℕ) (h : n ≤ m) : (g m).comp (φV n m h) = g n := by
    dsimp only [g, φV]
    rw [BialgHom.comp_assoc, ← hb n m h, ← BialgHom.comp_assoc, hφ n m h]
  let jV₀ (n : ℕ) : K (V n) →ₐ[k] K G := jV n
  let φV₀ (n m : ℕ) (h : n ≤ m) : K (V n) →ₐ[k] K (V m) := φV n m h
  let g₀ (n : ℕ) : K (V n) →ₐ[k] A := g n
  let i₀ := algHomOfExhaustiveStageEmbeddings jV₀ hjV hcoverV φV₀
    (fun n m h => congrArg (fun u : K (V n) →ₐc[k] K G => (u : K (V n) →ₐ[k] K G)) (hφV n m h))
    g₀
    (fun n m h => congrArg (fun u : K (V n) →ₐc[k] A => (u : K (V n) →ₐ[k] A)) (hg n m h))
  let i := bialgHomOfExhaustiveStages jV hcoverV i₀.1 g i₀.2
  let j₀ (n : ℕ) : H n →ₐ[k] A := j n
  let φ₀ (n m : ℕ) (h : n ≤ m) : H n →ₐ[k] H m := φ n m h
  let s₀ (n : ℕ) : H n →ₐ[k] K G := s n
  let r₀ := algHomOfExhaustiveStageEmbeddings j₀ hj coverA φ₀
    (fun n m h => congrArg (fun u : H n →ₐc[k] A => (u : H n →ₐ[k] A)) (hφ n m h))
    s₀
    (fun n m h => congrArg (fun u : H n →ₐc[k] K G => (u : H n →ₐ[k] K G)) (hs n m h))
  let r := bialgHomOfExhaustiveStages j coverA r₀.1 s r₀.2
  have hi (n : ℕ) : i.comp (jV n) = g n := by
    apply DFunLike.ext
    intro x
    exact DFunLike.congr_fun (i₀.2 n) x
  have hr (n : ℕ) : r.comp (j n) = s n := by
    apply DFunLike.ext
    intro x
    exact DFunLike.congr_fun (r₀.2 n) x
  refine ⟨i, r, ?_, hi⟩
  apply DFunLike.ext
  intro x
  obtain ⟨n, y, rfl⟩ := hcoverV x
  have h₀ : (r.comp i).comp (jV n) = jV n := by
    rw [BialgHom.comp_assoc, hi]
    change r.comp ((j n).comp (b n)) = jV n
    rw [← BialgHom.comp_assoc, hr, hsb]
  exact DFunLike.congr_fun h₀ y

include coverV hj coverA hφ in
/-- The compatible character section gives the tensor decomposition over
the full coefficient group algebra. -/
theorem exists_globalCharacterHopfTensor
    (b : ∀ n, K (V n) →ₐc[k] H n)
    (hb : ∀ n m h, (φ n m h).comp (b n) = (b m).comp (M (v n m h)))
    (s : ∀ n, H n →ₐc[k] K G)
    (hs : ∀ n m h, (s m).comp (φ n m h) = s n)
    (hsb : ∀ n, (s n).comp (b n) = M (V n).subtype) :
    ∃ i : K G →ₐc[k] A,
      (∀ n, i.comp (M (V n).subtype) = (j n).comp (b n)) ∧
      letI : Algebra (K G) A := (i : K G →ₐ[k] A).toRingHom.toAlgebra
      Nonempty (A ≃ₐ[K G] K G ⊗[k] (A ⧸ WideE.hopfKernelIdeal i)) := by
  obtain ⟨i, r, hr, hi⟩ :=
    exists_globalCharacterHopfSection V hV coverV j hj coverA φ hφ b hb s hs hsb
  have hr₀ : (r : A →ₐ[k] K G).comp (i : K G →ₐ[k] A) = AlgHom.id k (K G) :=
    congrArg (fun u : K G →ₐc[k] K G => (u : K G →ₐ[k] K G)) hr
  exact ⟨i, hi, ⟨splitHopfTensorOfRetraction i r hr₀⟩⟩

end Split

end

end EValuesFactorization
