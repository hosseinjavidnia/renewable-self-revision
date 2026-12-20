import RenewableSelfRevision.Formation.Resolver

open Finset Filter Real Topology Matrix RenewableSelfRevision.Predictor
open scoped Classical Matrix.Norms.Operator NNReal
noncomputable section
namespace RenewableSelfRevision.Formation

variable {S T : Type*} [Fintype S] [Fintype T]
  {U : Matrix S S ℝ} {V : Matrix T T ℝ} (W : Matrix S T ℝ)
  {ξ : ℝ} {ν : S → ℝ}

theorem scaled (h : Subkernel U) (hξ : ξ ∈ Set.Ico (0:ℝ) 1) : Subkernel (ξ • U) := by
  refine ⟨fun i j => mul_nonneg hξ.1 (h.nn i j),fun i => ?_⟩
  simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum]
  exact (mul_le_of_le_one_right hξ.1 (h.rows _)).trans hξ.2.le

theorem split_visits (hu : Subkernel U) (hv : Subkernel V) (hξ : ξ ∈ Set.Ico (0:ℝ) 1) :
    visits (ξ • fromBlocks U W 0 V) =
    fromBlocks (visits (ξ • U)) (visits (ξ • U) * (ξ • W) * visits (ξ • V))
      0 (visits (ξ • V)) := by
  have he : 1 - ξ • fromBlocks U W 0 V =
      fromBlocks (1-ξ • U) (-(ξ • W)) 0 (1-ξ • V) := by
    rw [sub_eq_add_neg, ← fromBlocks_one,fromBlocks_smul,fromBlocks_neg,fromBlocks_add,
      smul_zero,neg_zero,zero_add,zero_add,← sub_eq_add_neg,← sub_eq_add_neg]
  conv_lhs => unfold visits
  apply Matrix.inv_eq_left_inv
  rw [he,fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,neg_zero,zero_add,(solve (eroded hξ hu)).1,
    (solve (eroded hξ hv)).1,Matrix.mul_neg,Matrix.mul_assoc,Matrix.mul_one,neg_add_cancel,
    fromBlocks_one]

def visitsRow (ξ : ℝ) (ν : S → ℝ) (U : Matrix S S ℝ) := ν ᵥ* visits (ξ • U)
def active (ξ : ℝ) (ν : S → ℝ) (U : Matrix S S ℝ) := visitsRow ξ ν U ⬝ᵥ 1
def normalized (ξ : ℝ) (ν : S → ℝ) (U : Matrix S S ℝ) :=
  (active ξ ν U)⁻¹ • visitsRow ξ ν U
def activeRate (ξ : ℝ) (ν : S → ℝ) (U : Matrix S S ℝ) :=
  normalized ξ ν U ⬝ᵥ (U *ᵥ 1)
def disabled (ξ : ℝ) (ν : S → ℝ) (U : Matrix S S ℝ) (W : Matrix S T ℝ)
    (V : Matrix T T ℝ) :=
  normalized ξ ν U ⬝ᵥ (W *ᵥ (visits (ξ • V) *ᵥ 1))
def total (ξ : ℝ) (ν : S → ℝ) (U : Matrix S S ℝ) (W : Matrix S T ℝ)
    (V : Matrix T T ℝ) :=
  payoff (Sum.elim ν 0) (visits (ξ • fromBlocks U W 0 V)) 1

theorem row_balance (hu : Subkernel U) (hξ : ξ ∈ Set.Ico (0:ℝ) 1) (ν : S → ℝ) :
    visitsRow ξ ν U = ν + ξ • (visitsRow ξ ν U ᵥ* U) := by
  unfold visitsRow
  conv_lhs => rw [(renewal (eroded hξ hu)).1]
  rw [vecMul_add,vecMul_one,← vecMul_vecMul,vecMul_smul]

theorem active_balance (hu : Subkernel U) (hξ : ξ ∈ Set.Ico (0:ℝ) 1)
    (hν : ν ⬝ᵥ 1 = 1) :
    active ξ ν U = 1 + ξ * (visitsRow ξ ν U ⬝ᵥ (U *ᵥ 1)) := by
  rw [active]
  conv_lhs => rw [row_balance hu hξ ν]
  rw [add_dotProduct,hν,smul_dotProduct,smul_eq_mul,dotProduct_mulVec]

theorem total_balance (hu : Subkernel U) (hv : Subkernel V) (hξ : ξ ∈ Set.Ico (0:ℝ) 1)
    (ν : S → ℝ) :
    total ξ ν U W V =
      active ξ ν U + ξ * (visitsRow ξ ν U ⬝ᵥ (W *ᵥ (visits (ξ • V) *ᵥ 1))) := by
  rw [total,payoff,split_visits W hu hv hξ,fromBlocks_mulVec,sumElim_dotProduct_sumElim,
    zero_dotProduct,add_zero,dotProduct_add,← mulVec_mulVec,← mulVec_mulVec,smul_mulVec,
    mulVec_smul,dotProduct_smul,smul_eq_mul,dotProduct_mulVec,dotProduct_mulVec]
  rfl

end RenewableSelfRevision.Formation

namespace RenewableSelfRevision.Formation

structure Tenure (ξ A T a h : ℝ) : Prop where
  active_pos : 0 < A
  exit_nn : 0 ≤ h
  return_eq : A = 1 + ξ * A * a
  total_eq : T = A + ξ * A * h

namespace Tenure
variable {ξ A T a h : ℝ} (m : Tenure ξ A T a h)

include m in
theorem denom : 0 < 1-ξ*a :=
  pos_of_mul_pos_right (show 0 < A*(1-ξ*a) by linarith [m.return_eq]) m.active_pos.le

include m in
theorem formula : A = 1/(1-ξ*a) ∧ T = (1+ξ*h)/(1-ξ*a) := by
  have he : A*(1-ξ*a) = 1 := by linarith [m.return_eq]
  refine ⟨(eq_div_iff m.denom.ne').mpr he, (eq_div_iff m.denom.ne').mpr ?_⟩
  rw [m.total_eq]
  linarith [congrArg (fun x => ξ*x*h) he]

include m in
theorem compare {D S b l : ℝ} (m' : Tenure ξ D S b l) (hξ : 0 < ξ) :
    (S < A ↔ (b+l)/(1+ξ*l) < a) ∧
    ((b+l)/(1+ξ*l) < a ↔ l < (a-b)/(1-ξ*a)) ∧
    (S = A ↔ (b+l)/(1+ξ*l) = a) := by
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hξ.le m'.exit_nn)
  rw [m.formula.1,m'.formula.2,div_lt_div_iff₀ m'.denom m.denom,div_lt_iff₀ hp,
    lt_div_iff₀ m.denom,div_eq_div_iff m'.denom.ne' m.denom.ne',div_eq_iff hp.ne']
  refine ⟨?_,by constructor <;> intro he <;> linarith,?_⟩
  · rw [← show ξ*(b+l) < ξ*(a*(1+ξ*l)) ↔ b+l < a*(1+ξ*l) from mul_lt_mul_iff_right₀ hξ]
    constructor <;> intro he <;> linarith
  rw [← show ξ*(b+l) = ξ*(a*(1+ξ*l)) ↔ b+l = a*(1+ξ*l) from mul_right_inj' hξ.ne']
  constructor <;> intro he <;> linarith

end Tenure
variable {S T : Type*} [Fintype S] [Fintype T]
  {U : Matrix S S ℝ} {V : Matrix T T ℝ} (W : Matrix S T ℝ) {ξ : ℝ} {ν : S → ℝ}

theorem visit_law (hu : Subkernel U) (hv : Subkernel V) (hw : ∀ i j, 0 ≤ W i j)
    (hξ : ξ ∈ Set.Ico (0:ℝ) 1) (hν : ν ⬝ᵥ 1 = 1) (hp : ∀ i, 0 ≤ ν i) :
    Tenure ξ (active ξ ν U) (total ξ ν U W V) (activeRate ξ ν U) (disabled ξ ν U W V) := by
  have hr (i : S) : 0 ≤ visitsRow ξ ν U i :=
    sum_nonneg fun j _ => mul_nonneg (hp j)
      (visit_nn (eroded hξ hu) (scaled hu hξ) j i)
  have he := active_balance hu hξ hν
  have hg (i : S) : 0 ≤ (U *ᵥ 1) i :=
    sum_nonneg fun j _ => mul_nonneg (hu.nn i j) zero_le_one
  have ha : 0 < active ξ ν U := by
    rw [he]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hξ.1
      (sum_nonneg fun i _ => mul_nonneg (hr i) (hg i)))
  have hb (i : T) : 0 ≤ (visits (ξ • V) *ᵥ 1) i :=
    sum_nonneg fun j _ => mul_nonneg (visit_nn (eroded hξ hv) (scaled hv hξ) i j) zero_le_one
  refine ⟨ha,?_,?_,?_⟩
  · exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (hr i))
      (sum_nonneg fun j _ => mul_nonneg (hw i j) (hb j))
  · rw [activeRate,normalized,smul_dotProduct,smul_eq_mul,←mul_assoc,
      mul_inv_cancel_right₀ ha.ne']
    exact he
  rw [disabled,normalized,smul_dotProduct,smul_eq_mul,←mul_assoc,
      mul_inv_cancel_right₀ ha.ne']
  exact total_balance W hu hv hξ ν

end RenewableSelfRevision.Formation
