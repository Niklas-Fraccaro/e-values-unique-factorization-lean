import EValuesFactorization.DifferentialDeckBranches

/-! The selected connected branch of the absolute torsor keeps the original coaction. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 85000

set_option maxHeartbeats 1300000 in
/-- The absolute affine torsor built from the deck chart has a surjective
coordinate restriction to each branch, compatible with the original
connected coaction on that branch. -/
theorem exists_absoluteCoverBranchMap
    {k B S H ι : Type*} [Field k] [CommRing B] [CommRing S] [CommRing H] [Nontrivial S]
    [Fintype ι] [DecidableEq ι] [Algebra k B] [Algebra k S] [Algebra k H]
    [Algebra B S] [IsScalarTower k B S] [Module.FaithfullyFlat B S] [Algebra.FiniteType k (ι → H)]
    (dB : Derivation k B B) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap B S a) = algebraMap B S (dB a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k S c = a)
    (g : ι → S →ₐ[k] S) (hg : ∀ i a, D (g i a) = g i (D a))
    (ρ : S →ₐ[k] S ⊗[k] H) (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a))
    (E : (S ⊗[B] S) ≃ₐ[S] (ι → S ⊗[k] H))
    (hE : ∀ (a b : S) (i : ι), E (a ⊗ₜ[B] b) i = ((a ⊗ₜ[k] (1 : H)) * ρ (g i b))) :
    ∃ m : Function.Bijective (pvConstantMultiplication dB D hD),
      letI := pvConstantHopfAlgebra dB D hD m hC
      ∃ X : AffineHopfTorsor k B S (pvConstantAlgebra dB D hD),
        (∀ s, tensorDerivation D (X.coaction s) = X.coaction (D s)) ∧
        ∀ i, ∃ f : pvConstantAlgebra dB D hD →ₐ[k] H,
          Function.Surjective f ∧
          ∀ s, Algebra.TensorProduct.map (AlgHom.id k S) f (X.coaction s) = ρ (g i s) := by
  let P := Algebra.TensorProduct.piRight k S S (fun _ : ι => H)
  have hP (z : S ⊗[k] (ι → H)) (i : ι) :
      P (tensorDerivation D z) i = tensorDerivation D (P z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul a b => simp only [P, tensorDerivation_tmul, Algebra.TensorProduct.piRight_tmul]
  have hRel (z : S ⊗[B] S) (i : ι) :
      E (relativeTensorDerivation dB D hD z) i = tensorDerivation D (E z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul a b =>
      rw [relativeTensorDerivation_tmul, map_add, Pi.add_apply, hE, hE, hE, Derivation.leibniz,
        tensorDerivation_tmul, hρ, hg, smul_eq_mul, smul_eq_mul]
      ring
  let e := P.trans E.symm
  have he (z : S ⊗[k] (ι → H)) :
      relativeTensorDerivation dB D hD (e z) = e (tensorDerivation D z) := by
    apply E.injective
    ext i
    rw [hRel, show E (e z) = P z from E.apply_symm_apply _, ← hP]
    exact congrFun (E.apply_symm_apply _) i |>.symm
  obtain ⟨m, X, hX, hChart⟩ := exists_affineHopfTorsor_of_differentialChart dB D hD e he hC
  letI := pvConstantHopfAlgebra dB D hD m hC
  let J := pvConstantAlgebra dB D hD
  let j := pvConstantChartEquiv dB D hD e he hC
  have hOne (x : J) (i : ι) : E (X.chart ((1 : S) ⊗ₜ[k] x)) i = (1 : S) ⊗ₜ[k] (j.symm x) i := by
    obtain ⟨y, rfl⟩ := j.surjective x
    rw [hChart, j.symm_apply_apply]
    change (E (E.symm (P ((1 : S) ⊗ₜ[k] y)))) i = _
    rw [E.apply_symm_apply]
    simp only [P, Algebra.TensorProduct.piRight_tmul]
  refine ⟨m, X, hX, fun i => ?_⟩
  let f : J →ₐ[k] H := (Pi.evalAlgHom k (fun _ : ι => H) i).comp j.symm.toAlgHom
  have hF : Function.Surjective f := by
    intro a
    refine ⟨j (fun _ => a), ?_⟩
    change (j.symm (j (fun _ => a))) i = a
    rw [j.symm_apply_apply]
  let F := Algebra.TensorProduct.map (AlgHom.id k S) f
  let Q : (S ⊗[k] J) ≃ₐ[S] (ι → S ⊗[k] H) := X.chart.trans E
  let R : (S ⊗[k] J) →ₐ[k] S ⊗[k] H :=
    (Pi.evalAlgHom k (fun _ : ι => S ⊗[k] H) i).comp (Q.restrictScalars k).toAlgHom
  have hFR : F = R := by
    apply Algebra.TensorProduct.ext'
    intro a x
    change (a ⊗ₜ[k] f x) = Q (a ⊗ₜ[k] x) i
    have hLeft : Q (a ⊗ₜ[k] (1 : J)) i = a ⊗ₜ[k] (1 : H) :=
      congrFun (Q.commutes a) i
    have hRight : Q ((1 : S) ⊗ₜ[k] x) i = (1 : S) ⊗ₜ[k] f x := hOne x i
    have hSplit : (a ⊗ₜ[k] x) = (a ⊗ₜ[k] (1 : J)) * ((1 : S) ⊗ₜ[k] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hMul := map_mul Q (a ⊗ₜ[k] (1 : J)) ((1 : S) ⊗ₜ[k] x)
    have hEval := congrFun ((congrArg Q hSplit).trans hMul) i
    change Q (a ⊗ₜ[k] x) i = Q (a ⊗ₜ[k] (1 : J)) i * Q ((1 : S) ⊗ₜ[k] x) i at hEval
    rw [hEval, hLeft, hRight, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hMap (z : S ⊗[k] J) : F z = E (X.chart z) i := AlgHom.congr_fun hFR z
  refine ⟨f, hF, fun s => ?_⟩
  have h : X.chart (X.coaction s) = (1 : S) ⊗ₜ[B] s := by
    apply X.chart.symm.injective
    rw [AlgEquiv.symm_apply_apply, X.chart_symm_apply,
      show (1 : S) ⊗ₜ[k] (1 : pvConstantAlgebra dB D hD) = 1 from rfl, one_mul]
  rw [show Algebra.TensorProduct.map (AlgHom.id k S) f = F from rfl, hMap,
    h, hE, show (1 : S) ⊗ₜ[k] (1 : H) = 1 from rfl, one_mul]

end EValuesFactorization
