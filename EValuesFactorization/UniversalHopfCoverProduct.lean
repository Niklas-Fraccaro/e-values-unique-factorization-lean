import EValuesFactorization.FiniteHopfCoverLieEquivalence
import EValuesFactorization.HopfTensorProductLift
import EValuesFactorization.UniversalFiniteHopfCoverBaseMap

/-! A universal finite Hopf cover of two factors is the product of their
universal finite covers. The maps to and from the factors lie over the
original tensor inclusions and projections. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k A B : Type} [Field k]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

private def hopfTensorProjectLeft : (A ⊗[k] B) →ₐc[k] A :=
  (Bialgebra.TensorProduct.rid k A).toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id k A) (Bialgebra.counitBialgHom k B))

private def hopfTensorProjectRight : (A ⊗[k] B) →ₐc[k] B :=
  (Bialgebra.TensorProduct.lid k B).toBialgHom.comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k A) (BialgHom.id k B))

private theorem hopfTensorProjectLeft_apply (a : A) (b : B) :
    hopfTensorProjectLeft (k := k) (a ⊗ₜ[k] b) = (Bialgebra.counitAlgHom k B b) • a := by
  change Bialgebra.TensorProduct.rid k A
    (Bialgebra.TensorProduct.map (BialgHom.id k A) (Bialgebra.counitBialgHom k B) (a ⊗ₜ[k] b)) = _
  rw [Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.rid_tmul]
  rfl

private theorem hopfTensorProjectRight_apply (a : A) (b : B) :
    hopfTensorProjectRight (k := k) (a ⊗ₜ[k] b) = (Bialgebra.counitAlgHom k A a) • b := by
  change Bialgebra.TensorProduct.lid k B
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k A) (BialgHom.id k B) (a ⊗ₜ[k] b)) = _
  rw [Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.lid_tmul]
  rfl

private theorem hopfTensorPoint_split :
    let T := A ⊗[k] B
    let f : T →ₐc[k] T := hopfTensorIncludeLeft.comp hopfTensorProjectLeft
    let g : T →ₐc[k] T := hopfTensorIncludeRight.comp hopfTensorProjectRight
    hopfPointMul (f : T →ₐ[k] T) (g : T →ₐ[k] T) = AlgHom.id k T := by
  let T := A ⊗[k] B
  let l : A →ₐc[k] T := hopfTensorIncludeLeft
  let r : B →ₐc[k] T := hopfTensorIncludeRight
  let f := l.comp (hopfTensorProjectLeft (k := k) (B := B))
  let g := r.comp (hopfTensorProjectRight (k := k) (A := A))
  letI := hopfPointGroup (k := k) (H := T) (A := T)
  letI := hopfPointGroup (k := k) (H := A) (A := T)
  letI := hopfPointGroup (k := k) (H := B) (A := T)
  have hl : (hopfPointPrecompose (A := T) l) (f : T →ₐ[k] T) = (l : A →ₐ[k] T) := by
    apply AlgHom.ext
    intro a
    change l (hopfTensorProjectLeft (k := k) (l a)) = l a
    apply congrArg l
    rw [show l a = a ⊗ₜ[k] (1 : B) from hopfTensorIncludeLeft_apply a,
      hopfTensorProjectLeft_apply, map_one, one_smul]
  have hr : (hopfPointPrecompose (A := T) r) (g : T →ₐ[k] T) = (r : B →ₐ[k] T) := by
    apply AlgHom.ext
    intro b
    change r (hopfTensorProjectRight (k := k) (r b)) = r b
    apply congrArg r
    rw [show r b = (1 : A) ⊗ₜ[k] b from hopfTensorIncludeRight_apply b,
      hopfTensorProjectRight_apply, map_one, one_smul]
  have hgl : (hopfPointPrecompose (A := T) l) (g : T →ₐ[k] T) = 1 := by
    apply AlgHom.ext
    intro a
    change r (hopfTensorProjectRight (k := k) (l a)) = algebraMap k T (Bialgebra.counitAlgHom k A a)
    rw [hopfTensorIncludeLeft_apply, hopfTensorProjectRight_apply, Algebra.smul_def, mul_one]
    exact (r : B →ₐ[k] T).commutes _
  have hfr : (hopfPointPrecompose (A := T) r) (f : T →ₐ[k] T) = 1 := by
    apply AlgHom.ext
    intro b
    change l (hopfTensorProjectLeft (k := k) (r b)) = algebraMap k T (Bialgebra.counitAlgHom k B b)
    rw [hopfTensorIncludeRight_apply, hopfTensorProjectLeft_apply, Algebra.smul_def, mul_one]
    exact (l : A →ₐ[k] T).commutes _
  have hMul : (f : T →ₐ[k] T) * (g : T →ₐ[k] T) = hopfPointMul (f : T →ₐ[k] T) (g : T →ₐ[k] T) := rfl
  change hopfPointMul (f : T →ₐ[k] T) (g : T →ₐ[k] T) = AlgHom.id k T
  rw [← hMul]
  apply Algebra.TensorProduct.ext
  · change hopfPointPrecompose (A := T) l _ = (l : A →ₐ[k] T)
    rw [map_mul, hl, hgl, mul_one]
  · change hopfPointPrecompose (A := T) r _ = (r : B →ₐ[k] T)
    rw [map_mul, hr, hfr, one_mul]

variable {D E P : Type} [CharZero k] [IsAlgClosed k]
  [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D]
  [CommRing E] [HopfAlgebra k E] [IsDomain E] [Algebra.FiniteType k E]
  [CommRing P] [HopfAlgebra k P] [IsDomain P] [Algebra.FiniteType k P]
  [IsDomain A] [Algebra.FiniteType k A] [IsDomain B] [Algebra.FiniteType k B]
  [IsDomain (A ⊗[k] B)] [Algebra.FiniteType k (A ⊗[k] B)]
  [IsDomain (D ⊗[k] E)] [Algebra.FiniteType k (D ⊗[k] E)]

set_option maxHeartbeats 3200000 in
/-- The product of the unique coordinate lifts of the two factors gives
an isomorphism onto the prescribed universal cover of their product. -/
theorem exists_productIso_of_universalFiniteHopfCovers
    (j : A →ₐc[k] D) (l : B →ₐc[k] E) (q : (A ⊗[k] B) →ₐc[k] P)
    (hj : IsUniversalFiniteHopfCover j) (hl : IsUniversalFiniteHopfCover l)
    (hq : IsUniversalFiniteHopfCover q) :
    ∃ (f : (D ⊗[k] E) →ₐc[k] P), Bijective f ∧ f.comp (Bialgebra.TensorProduct.map j l) = q := by
  let J := A ⊗[k] B
  let T := D ⊗[k] E
  let a : A →ₐc[k] J := hopfTensorIncludeLeft
  let b : B →ₐc[k] J := hopfTensorIncludeRight
  let c : D →ₐc[k] T := hopfTensorIncludeLeft
  let d : E →ₐc[k] T := hopfTensorIncludeRight
  let π : J →ₐc[k] A := hopfTensorProjectLeft
  let ρ : J →ₐc[k] B := hopfTensorProjectRight
  obtain ⟨jP, hjP, _, _⟩ := hq.exists_lift_over_baseMap j hj.1 hj.2.1 a
  obtain ⟨lP, hlP, _, _⟩ := hq.exists_lift_over_baseMap l hl.1 hl.2.1 b
  obtain ⟨rD, hrD, _, _⟩ := hj.exists_lift_over_baseMap q hq.1 hq.2.1 π
  obtain ⟨rE, hrE, _, _⟩ := hl.exists_lift_over_baseMap q hq.1 hq.2.1 ρ
  let f := hopfTensorProductLift jP lP
  let t := Bialgebra.TensorProduct.map j l
  have hBase : f.comp t = q := by
    apply BialgHom.coe_algHom_injective
    apply Algebra.TensorProduct.ext'
    intro x y
    change f (t (x ⊗ₜ[k] y)) = q (x ⊗ₜ[k] y)
    rw [Bialgebra.TensorProduct.map_tmul, hopfTensorProductLift_tmul]
    have hx : jP (j x) = q (a x) := DFunLike.congr_fun hjP x
    have hy : lP (l y) = q (b y) := DFunLike.congr_fun hlP y
    rw [hx, hy, ← map_mul, hopfTensorIncludeLeft_apply, hopfTensorIncludeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have htA : t.comp a = c.comp j := by
    apply BialgHom.ext
    intro x
    change t (a x) = c (j x)
    rw [hopfTensorIncludeLeft_apply, hopfTensorIncludeLeft_apply, Bialgebra.TensorProduct.map_tmul, map_one]
  have htB : t.comp b = d.comp l := by
    apply BialgHom.ext
    intro x
    change t (b x) = d (l x)
    rw [hopfTensorIncludeRight_apply, hopfTensorIncludeRight_apply, Bialgebra.TensorProduct.map_tmul, map_one]
  have hLieT : Injective (hopfInvariantDerivationsMap t) := by
    intro x y hxy
    apply hopfTensorLie_ext
    · apply (hopfInvariantDerivationsMap_bijective_of_injective_finite j hj.1 hj.2.1).1
      rw [← hopfInvariantDerivationsMap_comp_apply, ← hopfInvariantDerivationsMap_comp_apply, ← htA,
        hopfInvariantDerivationsMap_comp_apply, hopfInvariantDerivationsMap_comp_apply, hxy]
    · apply (hopfInvariantDerivationsMap_bijective_of_injective_finite l hl.1 hl.2.1).1
      rw [← hopfInvariantDerivationsMap_comp_apply, ← hopfInvariantDerivationsMap_comp_apply, ← htB,
        hopfInvariantDerivationsMap_comp_apply, hopfInvariantDerivationsMap_comp_apply, hxy]
  have hf : Injective f := by
    apply injective_hopfMap_of_surjective_differential
    intro x
    obtain ⟨y, hy⟩ := (hopfInvariantDerivationsMap_bijective_of_injective_finite q hq.1 hq.2.1).2
      (hopfInvariantDerivationsMap t x)
    refine ⟨y, hLieT ?_⟩
    rwa [← hopfInvariantDerivationsMap_comp_apply, hBase]
  let F : T →ₐ[k] P := f
  let s : P →ₐ[k] T := hopfPointMul (c.comp rD : P →ₐc[k] T) (d.comp rE : P →ₐc[k] T)
  let pD := jP.comp rD
  let pE := lP.comp rE
  have hF : F.comp s = hopfPointMul (pD : P →ₐ[k] P) (pE : P →ₐ[k] P) := by
    rw [hopfPointMul_postcompose]
    change hopfPointMul ((f.comp (c.comp rD) : P →ₐc[k] P) : P →ₐ[k] P)
      ((f.comp (d.comp rE) : P →ₐc[k] P) : P →ₐ[k] P) = _
    rw [← BialgHom.comp_assoc, ← BialgHom.comp_assoc, hopfTensorProductLift_comp_left,
      hopfTensorProductLift_comp_right]
  have hD : pD.comp q = q.comp (a.comp π) := by
    rw [BialgHom.comp_assoc, hrD, ← BialgHom.comp_assoc, hjP, BialgHom.comp_assoc]
  have hE : pE.comp q = q.comp (b.comp ρ) := by
    rw [BialgHom.comp_assoc, hrE, ← BialgHom.comp_assoc, hlP, BialgHom.comp_assoc]
  let ε := Bialgebra.counitAlgHom k P
  letI := hopfPointGroup (k := k) (H := P) (A := P)
  letI := hopfPointGroup (k := k) (H := J) (A := P)
  have hPoint : ε.comp (F.comp s) = ε.comp (AlgHom.id k P) := by
    rw [hF, hopfPointMul_postcompose, BialgHomClass.counitAlgHom_comp, BialgHomClass.counitAlgHom_comp]
    exact hopfPointMul_one_left (Bialgebra.counitAlgHom k P)
  have hAgree : (F.comp s).comp (q : J →ₐ[k] P) = (AlgHom.id k P).comp (q : J →ₐ[k] P) := by
    rw [hF]
    have hPrecompose :
        (hopfPointMul (pD : P →ₐ[k] P) (pE : P →ₐ[k] P)).comp (q : J →ₐ[k] P) =
          hopfPointMul ((pD.comp q : J →ₐc[k] P) : J →ₐ[k] P)
            ((pE.comp q : J →ₐc[k] P) : J →ₐ[k] P) :=
      (hopfPointPrecompose (A := P) q).map_mul (pD : P →ₐ[k] P) (pE : P →ₐ[k] P)
    rw [hPrecompose]
    rw [hD, hE]
    change hopfPointMul ((q : J →ₐ[k] P).comp (a.comp π : J →ₐc[k] J))
      ((q : J →ₐ[k] P).comp (b.comp ρ : J →ₐc[k] J)) = _
    rw [← hopfPointMul_postcompose, hopfTensorPoint_split, AlgHom.comp_id]
  letI : Module.Finite k (P ⧸ hopfKernelIdeal q) := coverKernel_finite_of_finite q hq.2.1
  have hInv := pointed_maps_eq_of_agree_mod_finiteHopfKernel q ε (F.comp s) (AlgHom.id k P) hPoint hAgree
  exact ⟨f, ⟨hf, fun x => ⟨s x, DFunLike.congr_fun hInv x⟩⟩, hBase⟩

end

end EValuesFactorization
