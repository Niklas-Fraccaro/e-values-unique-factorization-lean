import EValuesFactorization.AbelianCoverUpperFrame
import EValuesFactorization.ActualCoverDeckArithmetic
import EValuesFactorization.MarkedWidePVFormalCoverPoints
import EValuesFactorization.ProperLowerFourierDeck
import EValuesFactorization.NoetherianSmoothFlat

/-! Arithmetic of an equivariant finite abelian cover of a value-stage quotient. -/

namespace EValuesFactorization

noncomputable section

open Function HahnSeries StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix TensorProduct BigOperators WideE

local notation "k" => WideE.AlgebraicComplex
local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R" => LaurentPolynomial k
local notation "Q" => LaurentLogBase κ

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

private theorem exists_coverArithmeticPrimitiveRoot {q : ℕ} (hq : 0 < q) :
    ∃ ζ : kˣ, IsPrimitiveRoot (ζ : k) q := by
  letI : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero (q : k) := ⟨Nat.cast_ne_zero.mpr hq.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k q
  exact ⟨Units.mk0 ζ (hζ.ne_zero hq.ne'), hζ⟩

variable {d : ℕ} {F : BroadArithmeticFrame (Fin d)}
  {Y : Matrix (Fin d) (Fin d) (subfieldEntireFunctionAlgebra κ)}
  (W : RamifiedFundamental F Y)

local instance abelianCoverCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance abelianCoverCandidateGround : Algebra k W.candidate :=
  (W.candidate.restrictScalars κ).algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 165000 in
set_option maxRecDepth 4096 in
/-- An arbitrary finite abelian differential cover of an embedded value-stage
quotient has a formal deck frame whose original prefactor and inverse
belong to the same Laurent E-class as the starting stage. -/
theorem ActualUpperTorsorData.exists_arithmeticDeckFrame_over_valueStage
    {A S H J : Type} [CommRing A] [CommRing S] [IsDomain S] [CommRing H] [CommRing J]
    [Algebra k A] [Algebra k S] [Algebra k H] [Algebra R A] [Algebra R S] [Algebra A S]
    [IsScalarTower k R A] [IsScalarTower k A S] [IsScalarTower R A S]
    [HopfAlgebra k J] [Module.Finite A S] [Algebra.Etale A S]
    {C : Subalgebra R WidePunctured} (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (hFC : wideFrobeniusAlgebra F ≤ C) (hInf : HasArithmeticInfinityFrame F.system)
    (T : AffineHopfTorsor k R A J) (δ : Derivation k A A)
    (hT : ∀ a, tensorDerivation δ (T.coaction a) = T.coaction (δ a))
    (j : A →ₐ[k] W.candidate) (hj : Injective j)
    (hjD : ∀ a, widePVCandidateDerivation W (j a) = j (δ a))
    (hjBase : ∀ a : R, j (algebraMap R A a) =
      algebraMap Q W.candidate (stage17_laurentBasePullback k W.degree a))
    {D : Derivation k S S} {ρ : S →ₐ[k] S ⊗[k] H}
    (upper : ActualUpperTorsorData (A := A) D ρ)
    (hD : ∀ a, D (algebraMap A S a) = algebraMap A S (δ a)) :
    ∃ deck : FourierCoverDeckFrame k upper.rank,
      deck.connection = (((LaurentPolynomial.T (-1) : R) • upper.system)ᵀ) ∧
      ∀ i j, ∃ u v : C, wideLaurentTaylor u.val = deck.prefactor.val i j ∧
        wideLaurentTaylor v.val = (deck.prefactor⁻¹).val i j := by
  letI : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed
  letI : Algebra.FiniteType k J := T.group_finiteType
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing k
  obtain ⟨d₀, U₀, Y₀, C₀, hGenU, hU, hY₀⟩ := exists_absoluteCoverPositiveFundamentalFrame T δ hT
  have hGen₀ := coverFrame_entries_generate T U₀ Y₀ hGenU hU
  let q := W.degree
  let hq : 0 < q := Nat.pos_of_ne_zero W.positive
  let m := Module.finrank k upper.kernel
  letI : Nontrivial upper.kernel :=
    (Bialgebra.counitAlgHom k upper.kernel).toRingHom.domain_nontrivial
  have hm : 0 < m := Module.finrank_pos («R» := k) (M := upper.kernel)
  have hqm : 0 < q * m := Nat.mul_pos hq hm
  let z : A := algebraMap R A (LaurentPolynomial.T (-1))
  letI : Algebra κ A := inferInstanceAs (Algebra k A)
  letI : Algebra κ S := inferInstanceAs (Algebra k S)
  letI : Algebra κ W.candidate := (W.candidate.restrictScalars κ).algebra
  letI : Algebra (LaurentPolynomial κ) A := inferInstanceAs (Algebra R A)
  letI : Algebra (LaurentPolynomial κ) S := inferInstanceAs (Algebra R S)
  letI : IsScalarTower κ A S := inferInstanceAs (IsScalarTower k A S)
  letI : IsScalarTower (LaurentPolynomial κ) A S := inferInstanceAs (IsScalarTower R A S)
  letI : HopfAlgebra κ upper.kernel := inferInstanceAs (HopfAlgebra k upper.kernel)
  letI : Module.Finite κ upper.kernel := inferInstanceAs (Module.Finite k upper.kernel)
  let jκ : A →ₐ[κ] W.candidate := j
  have hFormal :=
    exists_markedWidePVFormalCoverPoints W (H := upper.kernel) («R» := A) («S» := S)
      upper.torsor upper.abelian δ z jκ hj hjD (hjBase _) hjBase hInf hm dvd_rfl
  obtain ⟨qi, ν, hqi, wt, D', b, s, si, hwt, hb, hbD, hD', hsMatch, hsD, _,
    hsiD, hsBase, hsiBase⟩ := hFormal
  have hDD' : D' = D := ExistsUnique.unique
    (existsUnique_derivationOverConstants_of_formallyEtale («S» := S) δ) hD' hD
  rw [hDD'] at hsD hsiD
  obtain ⟨ζ, hζ⟩ := exists_coverArithmeticPrimitiveRoot hq
  obtain ⟨lower, V₀, hDegree, _, hNorm₀, hTaylor₀⟩ :=
    exists_properLowerFourierDeck W δ jκ hjD hjBase hInf ζ hζ b hbD hb Y₀ C₀ hY₀
  let b₀ := stage38_logAmbient.comp b
  let b₁ := stage38_logAmbient.comp s
  obtain ⟨hb₀D, hb₁D, hMatch⟩ :=
    selectedCoverOrigin_to_ambient (Rold := A) («S» := S) (q := q) (m := m)
      hq hm δ D b s hbD hsD hsMatch
  have hBase (x : R) : b₀ (algebraMap R A x) =
      formalBaseEmbedding (stage17_laurentBasePullback k q x) := by
    change stage38_logAmbient (b (algebraMap R A x)) = _
    rw [hb, hjBase]
    rfl
  have hOrd (v : upper.index) : upper.orders v ∣ m := by
    change upper.orders v ∣ Module.finrank k upper.kernel
    rw [← upper.orders_product]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  have hsiEuler (x : S) :
      phaseDerivation (formalInfinityLaurentLogDerivation qi) wt (si x) =
        si (algebraMap R S (LaurentPolynomial.T (-1)) * D x) := by
    rw [hsiD, IsScalarTower.algebraMap_apply R A S]
  obtain ⟨ζ₀, hζ₀⟩ := exists_coverArithmeticPrimitiveRoot hqm
  obtain ⟨ζi, hζi⟩ := exists_coverArithmeticPrimitiveRoot hqi
  let A₁ := (((LaurentPolynomial.T (-1) : R) • upper.system)ᵀ)
  let YOrigin := Units.map s.toRingHom.mapMatrix.toMonoidHom upper.frame
  let YInf := Units.map si.toRingHom.mapMatrix.toMonoidHom upper.frame
  have hEq := evaluatedCoverFrame_equations D upper.frame upper.system upper.equation hqm hqi
    wt s si hsD hsiEuler hsBase hsiBase
  have hReal := exists_realizedCoverDeckFrame_of_formalCoverPoints
    (d₀ := d₀) (d₁ := upper.rank) (Base := R) («R» := A) («S» := S) (H := upper.kernel)
    (ι := upper.index) (α := Fin ν)
  have hLift := hReal lower upper.torsor upper.orders upper.splitIn upper.splitOut
    upper.split upper.splitTensor (m := m) hm hOrd δ D hD upper.differential b₀ b₁
    (by simpa only [hDegree] using hb₀D) (by simpa only [hDegree] using hb₁D) hMatch
    (stage17_laurentBasePullback k q) hBase Y₀.val hGen₀ 1 V₀
    (by simpa only [hDegree, Units.val_one, Matrix.map_one, map_zero, map_one, one_mul] using hNorm₀)
    upper.kernelMatrix upper.frame upper.kernelEquivariance hqi ζ₀ ζi
    (by simpa only [hDegree] using hζ₀) hζi wt hwt A₁ YOrigin YInf
    (Matrix.ext fun _ _ => rfl) (by simpa only [hDegree] using hEq.1) hEq.2
  obtain ⟨deck, _, _, _, hSystem, _, hStrict, hWide⟩ := hLift
  refine ⟨deck, hSystem, ?_⟩
  have hLower (i j) : ∃ u : C, wideLaurentTaylor u.val = lower.prefactor.val i j := by
    obtain ⟨u, hu⟩ := hTaylor₀ i j
    exact ⟨⟨u.val, hFC u.property⟩, hu⟩
  rcases hClass with rfl | rfl
  · obtain ⟨hForward, hInverse⟩ := hStrict hLower
    intro i j
    obtain ⟨u, hu⟩ := hForward i j
    obtain ⟨v, hv⟩ := hInverse i j
    exact ⟨u, v, hu, hv⟩
  · obtain ⟨hForward, hInverse⟩ := hWide (fun i j => by
      obtain ⟨u, hu⟩ := hLower i j
      exact ⟨u.val, hu⟩)
    intro i j
    obtain ⟨u, hu⟩ := hForward i j
    obtain ⟨v, hv⟩ := hInverse i j
    exact ⟨⟨u, trivial⟩, ⟨v, trivial⟩, hu, hv⟩

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 165000 in
/-- An equivariant finite étale cover with abelian kernel has a faithful
upper frame whose Laurent prefactor and inverse are realized in the
arithmetic class of the embedded starting stage. -/
theorem exists_equivariantAbelianCoverArithmetic
    {A S J G : Type} [CommRing A] [CommRing S] [IsDomain S] [CommRing J] [CommRing G]
    [Algebra k A] [Algebra k S] [Algebra R A] [Algebra R S]
    [IsScalarTower k R A] [IsScalarTower k R S]
    [HopfAlgebra k J] [HopfAlgebra k G]
    {C : Subalgebra R WidePunctured} (hClass : C = strictInWideLaurent ∨ C = ⊤)
    (hFC : wideFrobeniusAlgebra F ≤ C) (hInf : HasArithmeticInfinityFrame F.system)
    (T : AffineHopfTorsor k R A J) (U : AffineHopfTorsor k R S G)
    (i : A →ₐ[R] S) (hi : Injective i) (j : J →ₐc[k] G)
    (hEquiv : ∀ a, U.coaction (i a) =
      Algebra.TensorProduct.map (i.restrictScalars k) (j : J →ₐ[k] G) (T.coaction a))
    (hFinite : letI : Algebra A S := i.toAlgebra; Module.Finite A S)
    (hEtale : letI : Algebra A S := i.toAlgebra; Algebra.Etale A S)
    (hKernelFinite : Module.Finite k (G ⧸ hopfKernelIdeal j))
    (hKernelAbelian :
      let K := G ⧸ hopfKernelIdeal j
      letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
      ∀ a b : K →ₐ[k] k, hopfPointMul a b = hopfPointMul b a)
    (δ : Derivation k A A) (D : Derivation k S S)
    (hT : ∀ a, tensorDerivation δ (T.coaction a) = T.coaction (δ a))
    (hU : ∀ a, tensorDerivation D (U.coaction a) = U.coaction (D a))
    (hD : ∀ a, D (i a) = i (δ a))
    (e : A →ₐ[k] W.candidate) (he : Injective e)
    (heD : ∀ a, widePVCandidateDerivation W (e a) = e (δ a))
    (heBase : ∀ a : R, e (algebraMap R A a) =
      algebraMap Q W.candidate (stage17_laurentBasePullback k W.degree a)) :
    letI : Algebra A S := i.toAlgebra
    letI : IsScalarTower k A S := IsScalarTower.of_algHom (i.restrictScalars k)
    ∃ (upper : ActualUpperTorsorData (A := A) D (U.coaction.restrictScalars k))
      (deck : FourierCoverDeckFrame k upper.rank),
      deck.connection = (((LaurentPolynomial.T (-1) : R) • upper.system)ᵀ) ∧
      ∀ u v, ∃ f g : C, wideLaurentTaylor f.val = deck.prefactor.val u v ∧
        wideLaurentTaylor g.val = (deck.prefactor⁻¹).val u v := by
  letI : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed
  letI : Algebra A S := i.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom (i.restrictScalars k)
  letI : IsScalarTower R A S := IsScalarTower.of_algHom i
  letI : Module.Finite A S := hFinite
  letI : Algebra.Etale A S := hEtale
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing k
  letI : Algebra.FiniteType R A := T.finiteType
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have hFlat : Module.FaithfullyFlat A S := by
    apply (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A S).mpr
    refine ⟨etale_flat_of_isNoetherianRing, fun I hI => ?_⟩
    by_contra hn
    obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hn
    letI : p.IsMaximal := hp
    have hker : RingHom.ker (algebraMap A S) ≤ p := by
      change RingHom.ker i.toRingHom ≤ p
      rw [(RingHom.injective_iff_ker_eq_bot i.toRingHom).mp hi]
      exact bot_le
    obtain ⟨q, hq, hOver⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain p hker
    have hle : I.map (algebraMap A S) ≤ q :=
      Ideal.map_le_iff_le_comap.mpr (hIp.trans hOver.ge)
    rw [Ideal.smul_top_eq_map] at hI
    have ht : I.map (algebraMap A S) = ⊤ := (Submodule.restrictScalars_eq_top_iff _ _ _).mp hI
    exact hq.ne_top (top_unique (ht ▸ hle))
  obtain ⟨upper⟩ := ActualUpperTorsorData.nonempty_of_equivariantCover T U i j hEquiv hFlat
    D hU hKernelFinite hKernelAbelian
  exact ⟨upper, upper.exists_arithmeticDeckFrame_over_valueStage W hClass hFC hInf T δ hT e he heD heBase hD⟩

end

end EValuesFactorization
