import EValuesFactorization.BialgHomTower
import WideE.AffineGroupQuotient
import WideE.GaloisKernelReduction

/-! Membership in the relative kernel ideal can be tested at any finite stage
containing the coordinate. -/

namespace EValuesFactorization

open Function WideE

universe u

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {H : ℕ → Type u} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k (H n)]
  (i : ∀ n, H n →ₐc[k] H (n + 1)) (j : ∀ n, H n →ₐc[k] A)
  (hj : ∀ n, Injective (j n)) (hStep : ∀ n, (j (n + 1)).comp (i n) = j n)
  (hCover : ∀ a : A, ∃ n x, j n x = a)

local notation "φ" => bialgHomTowerTransition i
local notation "j₀" => (fun n => (j n : H n →ₐ[k] A))
local notation "t" => (fun n m (h : n ≤ m) => AlgHom.toRingHom (φ n m h : H n →ₐ[k] H m))

include hStep in
private theorem hopfTower_apply (n m : ℕ) (h : n ≤ m) (x : H n) : j m (φ n m h x) = j n x :=
  DFunLike.congr_fun (algHom_comp_bialgHomTowerTransition i j₀
    (fun r => congrArg (fun f : H r →ₐc[k] A => (f : H r →ₐ[k] A)) (hStep r)) h) x

include hStep hCover in
private theorem exists_stage_mem_mapped_ideal (n : ℕ) (I : Ideal (H n)) {a : A}
    (ha : a ∈ I.map (j₀ n).toRingHom) :
    ∃ (m : ℕ) (h : n ≤ m) (y : H m), y ∈ I.map (t n m h) ∧ j m y = a := by
  have push {m l : ℕ} (hm : n ≤ m) (hl : m ≤ l) {x : H m}
      (hx : x ∈ I.map (t n m hm)) : φ m l hl x ∈ I.map (t n l (hm.trans hl)) := by
    have hc : (t m l hl).comp (t n m hm) = t n l (hm.trans hl) :=
      congrArg (fun f : H n →ₐc[k] H l => (f : H n →ₐ[k] H l).toRingHom)
        (bialgHomTowerTransition_comp i hm hl)
    rw [← hc, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem (t m l hl) hx
  change a ∈ Submodule.span A ((j₀ n).toRingHom '' (I : Set (H n))) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨n, le_rfl, φ n n le_rfl y, Ideal.mem_map_of_mem _ hy, hopfTower_apply i j hStep n n le_rfl y⟩
  | zero => exact ⟨n, le_rfl, 0, Ideal.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, a, ha, rfl⟩ := hx
    obtain ⟨l, hl, b, hb, rfl⟩ := hy
    let hm' : m ≤ max m l := le_max_left m l
    let hl' : l ≤ max m l := le_max_right m l
    refine ⟨max m l, hm.trans hm', φ m _ hm' a + φ l _ hl' b,
      Ideal.add_mem _ (push hm hm' ha) (push hl hl' hb), ?_⟩
    rw [map_add, hopfTower_apply i j hStep, hopfTower_apply i j hStep]
  | smul r x _ hx =>
    obtain ⟨m, hm, a, ha, rfl⟩ := hx
    obtain ⟨l, b, rfl⟩ := hCover r
    let hm' : m ≤ max m l := le_max_left m l
    let hl' : l ≤ max m l := le_max_right m l
    refine ⟨max m l, hm.trans hm', φ l _ hl' b * φ m _ hm' a,
      Ideal.mul_mem_left _ _ (push hm hm' ha), ?_⟩
    rw [map_mul, hopfTower_apply i j hStep, hopfTower_apply i j hStep, smul_eq_mul]

variable [IsAlgClosed k] [∀ n, IsDomain (H n)] [∀ n, Algebra.FiniteType k (H n)]

include hj hStep hCover in
/-- Extension to the full group preserves the relative kernel ideal on a finite stage. -/
theorem mem_hopfKernelIdeal_of_mem_exhaustive
    (n m : ℕ) (h : n ≤ m) (x : H m) (hx : j m x ∈ hopfKernelIdeal (j n)) :
    x ∈ hopfKernelIdeal (φ n m h) := by
  let I := RingHom.ker (Bialgebra.counitAlgHom k (H n)).toRingHom
  obtain ⟨l, hl, y, hy, hxy⟩ := exists_stage_mem_mapped_ideal i j hStep hCover n I hx
  let m' := max m l
  let hm' : m ≤ m' := le_max_left m l
  let hl' : l ≤ m' := le_max_right m l
  have hEq : φ m m' hm' x = φ l m' hl' y := (hj m') (by
    rw [hopfTower_apply i j hStep, hopfTower_apply i j hStep, hxy])
  let f := φ m m' hm'
  letI : Algebra (H m) (H m') := (f : H m →ₐ[k] H m').toRingHom.toAlgebra
  have hf : Injective f := fun a b he => (hj m) (by
    rw [← hopfTower_apply i j hStep m m' hm' a, ← hopfTower_apply i j hStep m m' hm' b, he])
  letI : Module.FaithfullyFlat (H m) (H m') := affineGroupQuotient_faithfullyFlat f hf
  have hc : (t m m' hm').comp (t n m h) = (t l m' hl').comp (t n l hl) := by
    have h₁ := bialgHomTowerTransition_comp i h hm'
    have h₂ := bialgHomTowerTransition_comp i hl hl'
    exact congrArg (fun f : H n →ₐc[k] H m' => (f : H n →ₐ[k] H m').toRingHom)
      (h₁.trans h₂.symm)
  let J := I.map (t n m h)
  have hx' : f x ∈ J.map (algebraMap (H m) (H m')) := by
    change φ m m' hm' x ∈ (I.map (t n m h)).map (t m m' hm')
    rw [hEq, Ideal.map_map, hc, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem (t l m' hl') hy
  have hcomap := J.comap_map_eq_self_of_faithfullyFlat (B := H m')
  change x ∈ J
  rw [← hcomap]
  exact hx'

end EValuesFactorization
