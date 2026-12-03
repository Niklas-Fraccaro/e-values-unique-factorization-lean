import EValuesFactorization.RamifiedStageDerivation
import DifferentialConstantsIndependence
import PVConstantSurjectivity
import AlgebraicPoint

/-! Comparison of a generated differential algebra with a second
fundamental matrix over a differential field with the same constants. -/

noncomputable section

open scoped TensorProduct
open StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000

section Constants

variable {k E T : Type*} [Field k] [IsAlgClosed k] [Field E] [CommRing T] [Nontrivial T]
  [Algebra k E] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
  (dE : Derivation k E E) (dT : Derivation k T T)

/-- A finite-type subalgebra of constants whose scalar extension generates
the entire algebra provides a differential specialization over the field. -/
theorem exists_differentialPoint_of_constants
    (hcomp : ∀ a, dT (algebraMap E T a) = algebraMap E T (dE a))
    (hE : ∀ a, dE a = 0 → ∃ c : k, algebraMap k E c = a)
    (C : Subalgebra k T) [Algebra.FiniteType k C]
    (hC : ∀ c : C, dT (c : T) = 0)
    (hgen : Function.Surjective (constantsTensorMap (E := E) C)) :
    ∃ p : T →ₐ[E] E, ∀ t, dE (p t) = p (dT t) := by
  let μ := constantsTensorMap (E := E) C
  have hμ : Function.Injective μ :=
    differential_constants_tensor_injective (dE.restrictScalars ℤ)
      (dT.restrictScalars ℤ) hcomp hE C hC
  let e := AlgEquiv.ofBijective μ ⟨hμ, hgen⟩
  obtain ⟨c⟩ := nonempty_algebraic_point (k := k) (S := C)
  let v : E ⊗[k] C →ₐ[E] E :=
    Algebra.TensorProduct.lift (AlgHom.id E E) ((Algebra.ofId k E).comp c)
      (fun _ _ => Commute.all _ _)
  let p := v.comp e.symm.toAlgHom
  have hp (z : E ⊗[k] C) : p (μ z) = v z := by
    change v (e.symm (e z)) = v z
    rw [e.symm_apply_apply]
  refine ⟨p, ?_⟩
  intro t
  obtain ⟨z, rfl⟩ := hgen t
  change dE (p (μ z)) = p (dT (μ z))
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a b =>
    have hd : dT (μ (a ⊗ₜ[k] b)) = μ (dE a ⊗ₜ[k] b) := by
      simp only [μ, constantsTensorMap_tmul, dT.leibniz, hC, hcomp, smul_eq_mul,
        mul_zero, zero_mul, zero_add, add_zero, mul_comm]
    rw [hd, hp, hp]
    simp only [v, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
      Algebra.ofId_apply, dE.leibniz, dE.map_algebraMap, smul_eq_mul, mul_zero,
      zero_mul, zero_add, add_zero, mul_comm]

end Constants

section Matrices

variable {k B E R n : Type*} [Field k] [IsAlgClosed k] [CommRing B]
  [Field E] [CommRing R] [Algebra k B] [Algebra k E] [Algebra k R]
  [Algebra B E] [Algebra B R] [IsScalarTower k B E] [IsScalarTower k B R]
  [Nontrivial (E ⊗[B] R)] [Fintype n] [DecidableEq n]
  (dB : Derivation k B B) (dE : Derivation k E E) (dR : Derivation k R R)
  (hE : ∀ b, dE (algebraMap B E b) = algebraMap B E (dB b))
  (hR : ∀ b, dR (algebraMap B R b) = algebraMap B R (dB b))

local notation "T" => E ⊗[B] R
local notation "dT" => mixedRelativeTensorDerivation dB dE dR hE hR

omit [IsAlgClosed k] [Nontrivial T] in
private theorem mixedPV_map_matrixDerivative
    {Q : Type*} [CommRing Q] [Algebra k Q] [Algebra B Q]
    (dQ : Derivation k Q Q) (i : Q →ₐ[B] T)
    (hi : ∀ q, dT (i q) = i (dQ q)) (A : Matrix n n B) (Y : Matrix n n Q)
    (hY : matrixDerivative dQ Y = (algebraMap B Q).mapMatrix A * Y) :
    matrixDerivative dT (i.toRingHom.mapMatrix Y) =
      (algebraMap B T).mapMatrix A * i.toRingHom.mapMatrix Y := by
  have hAp : i.toRingHom.mapMatrix ((algebraMap B Q).mapMatrix A) =
      (algebraMap B T).mapMatrix A :=
    Matrix.ext fun a b => i.commutes (A a b)
  have hd : matrixDerivative dT (i.toRingHom.mapMatrix Y) =
      i.toRingHom.mapMatrix (matrixDerivative dQ Y) :=
    Matrix.ext fun a b => hi (Y a b)
  rw [hd, hY, map_mul, hAp]

omit [IsAlgClosed k] [Nontrivial T] in
private theorem mixedPV_constants_surjective
    (U : (Matrix n n E)ˣ) (Y : (Matrix n n R)ˣ)
    (hgen : Algebra.adjoin B
      (insert (Matrix.det (↑Y⁻¹ : Matrix n n R))
        (Set.range (fun ij : n × n => (Y : Matrix n n R) ij.1 ij.2))) = ⊤) :
    let L := Units.map (algebraMap E T).mapMatrix.toMonoidHom U
    let V := Units.map (Algebra.TensorProduct.includeRight : R →ₐ[B] T).toRingHom.mapMatrix.toMonoidHom Y
    let W := L⁻¹ * V
    let C := Algebra.adjoin k
      (Set.range (fun ij : n × n => (W : Matrix n n T) ij.1 ij.2) ∪
        Set.range (fun ij : n × n => (↑W⁻¹ : Matrix n n T) ij.1 ij.2))
    Function.Surjective (constantsTensorMap (E := E) C) := by
  dsimp only
  let l := algebraMap E T
  let r : R →ₐ[B] T := Algebra.TensorProduct.includeRight
  let L := Units.map l.mapMatrix.toMonoidHom U
  let V := Units.map r.toRingHom.mapMatrix.toMonoidHom Y
  let W := L⁻¹ * V
  let C := Algebra.adjoin k
    (Set.range (fun ij : n × n => (W : Matrix n n T) ij.1 ij.2) ∪
      Set.range (fun ij : n × n => (↑W⁻¹ : Matrix n n T) ij.1 ij.2))
  let μ := constantsTensorMap (E := E) C
  change Function.Surjective μ
  let K := μ.range
  have hl (a : E) : l a ∈ K :=
    ⟨algebraMap E _ a, μ.commutes a⟩
  have hc (c : T) (hc : c ∈ C) : c ∈ K :=
    ⟨(1 : E) ⊗ₜ[k] (⟨c, hc⟩ : C), by
      change μ ((1 : E) ⊗ₜ[k] (⟨c, hc⟩ : C)) = c
      simp only [μ, constantsTensorMap_tmul, map_one, one_mul]⟩
  have hW (i j : n) : (W : Matrix n n T) i j ∈ K :=
    hc _ (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩))
  have hWi (i j : n) : (↑W⁻¹ : Matrix n n T) i j ∈ K :=
    hc _ (Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩))
  have hV : L * W = V := by simp only [W, ← mul_assoc, mul_inv_cancel, one_mul]
  have hVi : W⁻¹ * L⁻¹ = V⁻¹ := by rw [← mul_inv_rev, hV]
  have hentries (i j : n) : r ((Y : Matrix n n R) i j) ∈ K := by
    change (V : Matrix n n T) i j ∈ K
    rw [← hV, Units.val_mul, Matrix.mul_apply]
    exact K.sum_mem fun a _ => K.mul_mem (hl ((U : Matrix n n E) i a)) (hW a j)
  have hinverse (i j : n) : r ((↑Y⁻¹ : Matrix n n R) i j) ∈ K := by
    change (↑V⁻¹ : Matrix n n T) i j ∈ K
    rw [← hVi, Units.val_mul, Matrix.mul_apply]
    exact K.sum_mem fun a _ => K.mul_mem (hWi i a) (hl ((↑U⁻¹ : Matrix n n E) a j))
  let K₀ := (K.restrictScalars B).comap r
  have hK : K₀ = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with hdet | ⟨⟨i, j⟩, rfl⟩
    · subst a
      change r (Matrix.det (↑Y⁻¹ : Matrix n n R)) ∈ K
      rw [r.map_det]
      exact matrix_det_mem_subalgebra K _ hinverse
    · exact hentries i j
  have hr (a : R) : r a ∈ K := by
    change a ∈ K₀
    rw [hK]
    trivial
  intro z
  change z ∈ K
  induction z using TensorProduct.induction_on with
  | zero => exact K.zero_mem
  | add z w hz hw => exact K.add_mem hz hw
  | tmul a b =>
    have hprod : l a * r b = a ⊗ₜ[B] b := by
      change (a ⊗ₜ[B] (1 : R)) * ((1 : E) ⊗ₜ[B] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hprod]
    exact K.mul_mem (hl a) (hr b)

include dB hE hR in
/-- A second fundamental matrix over a field with exact constants gives a
marked differential realization of the original generated algebra. -/
theorem exists_mixedPVPoint
    (hconst : ∀ a, dE a = 0 → ∃ c : k, algebraMap k E c = a)
    (A : Matrix n n B) (U : (Matrix n n E)ˣ) (Y : (Matrix n n R)ˣ)
    (hU : matrixDerivative dE (U : Matrix n n E) =
      (algebraMap B E).mapMatrix A * (U : Matrix n n E))
    (hY : matrixDerivative dR (Y : Matrix n n R) =
      (algebraMap B R).mapMatrix A * (Y : Matrix n n R))
    (hgen : Algebra.adjoin B
      (insert (Matrix.det (↑Y⁻¹ : Matrix n n R))
        (Set.range (fun ij : n × n => (Y : Matrix n n R) ij.1 ij.2))) = ⊤) :
    ∃ (f : R →ₐ[B] E) (G : (Matrix n n k)ˣ),
      (∀ a, dE (f a) = f (dR a)) ∧
      Units.map f.toRingHom.mapMatrix.toMonoidHom Y =
        U * Units.map (algebraMap k E).mapMatrix.toMonoidHom G := by
  let l : E →ₐ[B] T := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[B] T := Algebra.TensorProduct.includeRight
  let L := Units.map l.toRingHom.mapMatrix.toMonoidHom U
  let V := Units.map r.toRingHom.mapMatrix.toMonoidHom Y
  let W := L⁻¹ * V
  let generators : Set T :=
    Set.range (fun ij : n × n => (W : Matrix n n T) ij.1 ij.2) ∪
      Set.range (fun ij : n × n => (↑W⁻¹ : Matrix n n T) ij.1 ij.2)
  let C := Algebra.adjoin k generators
  let D := differentialConstantsSubalgebra (k := k) ((dT).restrictScalars ℤ) (dT).map_algebraMap
  have hl (a : E) : dT (l a) = l (dE a) := by
    change dT (a ⊗ₜ[B] (1 : R)) = dE a ⊗ₜ[B] (1 : R)
    rw [mixedRelativeTensorDerivation_tmul, dR.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]
  have hr (a : R) : dT (r a) = r (dR a) := by
    change dT ((1 : E) ⊗ₜ[B] a) = (1 : E) ⊗ₜ[B] dR a
    rw [mixedRelativeTensorDerivation_tmul, dE.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  have hL : matrixDerivative dT (L : Matrix n n T) =
      (algebraMap B T).mapMatrix A * (L : Matrix n n T) :=
    mixedPV_map_matrixDerivative dB dE dR hE hR dE l hl A _ hU
  have hV : matrixDerivative dT (V : Matrix n n T) =
      (algebraMap B T).mapMatrix A * (V : Matrix n n T) :=
    mixedPV_map_matrixDerivative dB dE dR hE hR dR r hr A _ hY
  have hW (i j : n) : dT ((W : Matrix n n T) i j) = 0 :=
    fundamental_matrix_transition_entry_constant dT _ L V hL hV i j
  have hWi (i j : n) : dT ((↑W⁻¹ : Matrix n n T) i j) = 0 := by
    rw [show W⁻¹ = V⁻¹ * L by simp only [W, mul_inv_rev, inv_inv]]
    exact fundamental_matrix_transition_entry_constant dT _ V L hV hL i j
  have hCD : C ≤ D := by
    apply Algebra.adjoin_le
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hW i j
    · exact hWi i j
  have hgfin : generators.Finite := (Set.finite_range _).union (Set.finite_range _)
  letI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).mp ⟨hgfin.toFinset, by
    rw [hgfin.coe_toFinset]⟩
  obtain ⟨p, hp⟩ := exists_differentialPoint_of_constants dE dT hl hconst C
    (fun c => hCD c.property) (mixedPV_constants_surjective U Y hgen)
  let f := (p.restrictScalars B).comp r
  let Wₑ := Units.map p.toRingHom.mapMatrix.toMonoidHom W
  have hWₑ (i j : n) : ∃ c : k, algebraMap k E c = (Wₑ : Matrix n n E) i j := by
    apply hconst
    change dE (p ((W : Matrix n n T) i j)) = 0
    rw [hp, hW, map_zero]
  have hWₑi (i j : n) : ∃ c : k, algebraMap k E c = (↑Wₑ⁻¹ : Matrix n n E) i j := by
    apply hconst
    change dE (p ((↑W⁻¹ : Matrix n n T) i j)) = 0
    rw [hp, hWi, map_zero]
  choose g hg using hWₑ
  choose g' hg' using hWₑi
  let j : Matrix n n k →+* Matrix n n E := (algebraMap k E).mapMatrix
  have hj : Function.Injective j := by
    intro P Q h
    exact Matrix.ext fun i j₀ => (algebraMap k E).injective (congrArg (fun M => M i j₀) h)
  have hjg : j g = (Wₑ : Matrix n n E) := Matrix.ext hg
  have hjg' : j g' = (↑Wₑ⁻¹ : Matrix n n E) := Matrix.ext hg'
  let G : (Matrix n n k)ˣ :=
    ⟨g, g', hj (by rw [map_mul, hjg, hjg', Units.mul_inv, map_one]),
      hj (by rw [map_mul, hjg', hjg, Units.inv_mul, map_one])⟩
  have hG : Units.map j.toMonoidHom G = Wₑ := Units.ext hjg
  have hL' : Units.map p.toRingHom.mapMatrix.toMonoidHom L = U := by
    apply Units.ext
    exact Matrix.ext fun i j₀ => p.commutes ((U : Matrix n n E) i j₀)
  have hV' : Units.map p.toRingHom.mapMatrix.toMonoidHom V =
      Units.map f.toRingHom.mapMatrix.toMonoidHom Y := by
    apply Units.ext
    rfl
  have heq : L * W = V := by simp only [W, ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨f, G, fun a => ?_, ?_⟩
  · exact (hp (r a)).trans (congrArg p (hr a))
  · rw [hG, ← hV', ← heq, map_mul, hL']

end Matrices

end EValuesFactorization
