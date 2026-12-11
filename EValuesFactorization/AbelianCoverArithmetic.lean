import EValuesFactorization.AbelianCoverUpperFrame
import EValuesFactorization.ActualCoverDeckArithmetic
import EValuesFactorization.MarkedWidePVFormalCoverPoints
import EValuesFactorization.ProperLowerFourierDeck

/-! Arithmetic of an equivariant finite abelian cover of a value-stage quotient. -/

namespace EValuesFactorization

noncomputable section

open Function HahnSeries StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix TensorProduct BigOperators WideE

local notation "k" => WideE.AlgebraicComplex
local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R" => LaurentPolynomial k
local notation "Q" => LaurentLogBase k
local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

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
  (W.candidate.restrictScalars k).algebra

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
  have hm : 0 < m := Module.finrank_pos
  have hqm : 0 < q * m := Nat.mul_pos hq hm
  let z : A := algebraMap R A (LaurentPolynomial.T (-1))
  have hFormal :=
    exists_markedWidePVFormalCoverPoints W (H := upper.kernel) («R» := A) («S» := S)
      upper.torsor upper.abelian δ z j hj hjD (hjBase _) hjBase hInf hm dvd_rfl
  obtain ⟨qi, ν, hqi, wt, D', b, s, si, hwt, hb, hbD, hD', hsMatch, hsD, _,
    hsiD, hsBase, hsiBase⟩ := hFormal
  have hDD' : D' = D := ExistsUnique.unique
    (existsUnique_derivationOverConstants_of_formallyEtale («S» := S) δ) hD' hD
  rw [hDD'] at hsD hsiD
  obtain ⟨ζ, hζ⟩ := exists_coverArithmeticPrimitiveRoot hq
  obtain ⟨lower, V₀, hDegree, _, hNorm₀, hTaylor₀⟩ :=
    exists_properLowerFourierDeck W δ j hjD hjBase hInf ζ hζ b hbD hb Y₀ C₀ hY₀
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
  have hOrd (v : upper.index) : upper.orders v ∣ m :=
    upper.orders_product ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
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

end

end EValuesFactorization
