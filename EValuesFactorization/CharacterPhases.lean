import EValuesFactorization.CharacterHopfAlgebra
import EValuesFactorization.ExponentialIndependence

/-! Numerical exponential phases of normalized grouplike units. -/

noncomputable section

namespace EValuesFactorization

local notation "k₀" => WideE.AlgebraicComplex

/-- Both coordinates of a nonzero algebraic scalar exponential are unique. -/
theorem algebraicScalarExp_coordinates_unique {a b c d : k₀} (ha : a ≠ 0)
    (h : (a : ℂ) * Complex.exp (b : ℂ) = (c : ℂ) * Complex.exp (d : ℂ)) :
    b = d ∧ a = c := by
  have hs : AddMonoidAlgebra.single b a = AddMonoidAlgebra.single d c := by
    apply exponentialEval_injective exponentialIndependence
    simpa only [exponentialEval_single] using h
  exact ((Finsupp.single_eq_single_iff b d a c).mp hs).resolve_right fun hzero => ha hzero.1

section Units

variable {H : Type*} [CommRing H] [Algebra k₀ H] (j : H →ₐ[k₀] ℂ)
  (classify : ∀ u : Hˣ, WideE.IsAlgebraicScalarExp (j (u : H)))

include classify in
/-- The numerical classification determines a unique phase for every unit. -/
theorem existsUnique_exponentialPhaseOfUnit (u : Hˣ) :
    ∃! b : k₀, ∃ a : k₀, a ≠ 0 ∧ j (u : H) = (a : ℂ) * Complex.exp (b : ℂ) := by
  obtain ⟨a, b, ha, ha₀, hb, hu⟩ := classify u
  let α : k₀ := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let β : k₀ := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  have hα : α ≠ 0 := fun h => ha₀ (congrArg (fun x : k₀ => (x : ℂ)) h)
  refine ⟨β, ⟨α, hα, hu⟩, ?_⟩
  rintro d ⟨c, hc, hd⟩
  exact (algebraicScalarExp_coordinates_unique (c := α) (d := β) hc (hd.symm.trans hu)).1

/-- The exponent of a numerically classified unit. -/
def exponentialPhaseOfUnit (u : Hˣ) : k₀ :=
  Classical.choose (existsUnique_exponentialPhaseOfUnit j classify u)

theorem exponentialPhaseOfUnit_spec (u : Hˣ) :
    ∃ a : k₀, a ≠ 0 ∧
      j (u : H) = (a : ℂ) * Complex.exp (exponentialPhaseOfUnit j classify u : ℂ) :=
  (Classical.choose_spec (existsUnique_exponentialPhaseOfUnit j classify u)).1

theorem exponentialPhaseOfUnit_eq (u : Hˣ) {a b : k₀} (ha : a ≠ 0)
    (h : j (u : H) = (a : ℂ) * Complex.exp (b : ℂ)) :
    exponentialPhaseOfUnit j classify u = b :=
  ((Classical.choose_spec (existsUnique_exponentialPhaseOfUnit j classify u)).2 b ⟨a, ha, h⟩).symm

@[simp] theorem exponentialPhaseOfUnit_one : exponentialPhaseOfUnit j classify 1 = 0 := by
  apply exponentialPhaseOfUnit_eq (a := 1) j classify 1 one_ne_zero
  change j 1 = (1 : ℂ) * Complex.exp 0
  rw [map_one, Complex.exp_zero, mul_one]

@[simp] theorem exponentialPhaseOfUnit_mul (u v : Hˣ) :
    exponentialPhaseOfUnit j classify (u * v) =
      exponentialPhaseOfUnit j classify u + exponentialPhaseOfUnit j classify v := by
  obtain ⟨a, ha, hu⟩ := exponentialPhaseOfUnit_spec j classify u
  obtain ⟨b, hb, hv⟩ := exponentialPhaseOfUnit_spec j classify v
  apply exponentialPhaseOfUnit_eq j classify (u * v) (mul_ne_zero ha hb)
  change j ((u : H) * (v : H)) =
    ((a : ℂ) * (b : ℂ)) * Complex.exp
      ((exponentialPhaseOfUnit j classify u : ℂ) + (exponentialPhaseOfUnit j classify v : ℂ))
  rw [map_mul, hu, hv, Complex.exp_add]
  ac_rfl

end Units

section Grouplike

variable {H : Type*} [CommRing H] [Bialgebra k₀ H] (j : H →ₐ[k₀] ℂ)
  (classify : ∀ u : Hˣ, WideE.IsAlgebraicScalarExp (j (u : H)))

local notation "Γ" => normalizedGrouplikeUnits (k := k₀) (H := H)

/-- Numerical phases give an additive map from the normalized character group. -/
def normalizedGrouplikePhase : Additive Γ →+ k₀ where
  toFun g := exponentialPhaseOfUnit j classify (Additive.toMul g).val
  map_zero' := exponentialPhaseOfUnit_one j classify
  map_add' g h :=
    exponentialPhaseOfUnit_mul j classify (Additive.toMul g).val (Additive.toMul h).val

theorem normalizedGrouplikePhase_spec (g : Additive Γ) :
    ∃ a : k₀, a ≠ 0 ∧ j ((Additive.toMul g).val : H) =
      (a : ℂ) * Complex.exp (normalizedGrouplikePhase j classify g : ℂ) :=
  exponentialPhaseOfUnit_spec j classify (Additive.toMul g).val

/-- The counit determines the scalar once the phase of a normalized character is fixed. -/
theorem normalizedGrouplikePhase_injective (hj : Function.Injective j) :
    Function.Injective (normalizedGrouplikePhase j classify) := by
  intro g h hphase
  let u : Γ := Additive.toMul g
  let v : Γ := Additive.toMul h
  let ε : H →ₐ[k₀] k₀ := Bialgebra.counitAlgHom k₀ H
  have hεu : ε (u.val : H) = 1 :=
    ((mem_normalizedGrouplikeUnits u.val).mp u.property).2
  have hεv : ε (v.val : H) = 1 :=
    ((mem_normalizedGrouplikeUnits v.val).mp v.property).2
  obtain ⟨a, _, hu⟩ := normalizedGrouplikePhase_spec j classify g
  obtain ⟨b, _, hv⟩ := normalizedGrouplikePhase_spec j classify h
  change j (u.val : H) = (a : ℂ) * Complex.exp (normalizedGrouplikePhase j classify g : ℂ) at hu
  change j (v.val : H) = (b : ℂ) * Complex.exp (normalizedGrouplikePhase j classify h : ℂ) at hv
  have hjscalar (c : k₀) : j (algebraMap k₀ H c) = (c : ℂ) := j.commutes c
  have hεscalar (c : k₀) : ε (algebraMap k₀ H c) = c := ε.commutes c
  have heq : algebraMap k₀ H b * (u.val : H) = algebraMap k₀ H a * (v.val : H) := by
    apply hj
    simp only [map_mul, hjscalar, hu, hv, hphase]
    ac_rfl
  have hba : b = a := by
    have hc := congrArg ε heq
    simpa only [map_mul, hεscalar, hεu, hεv, mul_one] using hc
  change u = v
  apply Subtype.ext
  apply Units.ext
  apply hj
  rw [hu, hv, hphase, hba]

end Grouplike

end EValuesFactorization