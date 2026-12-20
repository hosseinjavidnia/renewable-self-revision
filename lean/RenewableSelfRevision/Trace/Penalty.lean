import RenewableSelfRevision.Trace.Minimax

/-! Quadratic penalty with the inverse restricted to the range of the residual covariance. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Set Filter Topology
open scoped InnerProductSpace
variable {F ι V H : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (D : Data F ι) (L : (ι → ℝ) →ₗ[ℝ] V) (A : V →ₗ[ℝ] H)
open Multiplier

def solve (v : support A) : V := (nonsingular A).symm v

def penalty (v : support A) : ℝ := ⟪(v:V),solve A v⟫_ℝ/8

theorem solve_gram (v : support A) : gram A (solve A v) = v :=
  congrArg Subtype.val ((nonsingular A).apply_symm_apply v)

theorem penalty_eq (v : support A) : penalty A v = ‖A (solve A v)‖^2 / 8 := by
  rw [penalty,← real_inner_self_eq_norm_sq,← gram_eval,solve_gram]

theorem penalty_nonneg (v : support A) : 0 ≤ penalty A v :=
  (penalty_eq A v).symm ▸ (by positivity : 0 ≤ ‖A (solve A v)‖^2 / 8)

theorem penalty_zero (v : support A) : penalty A v = 0 ↔ (v:V) = 0 := by
  constructor
  · intro h
    rw [penalty_eq,div_eq_zero_iff,or_iff_left (by norm_num : (8:ℝ) ≠ 0),sq_eq_zero_iff,
      norm_eq_zero] at h
    rw [← solve_gram A v,gram,LinearMap.comp_apply,h,map_zero]
  · intro h
    simp [penalty,h]

theorem penalty_le (v : support A) (w : H) (hw : (v:V) = A.adjoint w) :
    penalty A v ≤ ‖w‖ ^2 / 8 := by
  have hh : gram A (solve A v) = covarianceVector A w := (solve_gram A v).trans hw
  have he := explained_eq A w hh
  rw [show covarianceVector A w = v from hw.symm] at he
  rw [penalty,← he]
  exact div_le_div_of_nonneg_right (explained_bound A w) (by norm_num)

omit [Fintype ι] in
theorem maximize (f : F) (h : L (D.trace f) ∈ support A) :
    IsGreatest (range fun z => dual D L A z f)
      (D.energy f + penalty A ⟨L (D.trace f),h⟩) := by
  let v : support A := ⟨L (D.trace f),h⟩
  let y := solve A v
  have he : L (D.trace f) = A.adjoint (A y) := (solve_gram A v).symm
  rw [penalty_eq]
  refine ⟨⟨(1/2:ℝ) • y,?_⟩,?_⟩
  · have hc := square_complete D L A ((1/2:ℝ) • y) f (A y)
    rw [he,sub_self,inner_zero_left,zero_div,add_zero,map_smul,smul_smul,
      show (2:ℝ)*(1/2)=1 by norm_num,one_smul,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,add_zero] at hc
    exact hc.symm
  · rintro _ ⟨z,rfl⟩
    exact weak_dual D L A z f (A y) he

omit [Fintype ι] in
theorem unsupported (f : F) (h : L (D.trace f) ∉ support A) (c : ℝ) :
    ∃ z, c < dual D L A z f := by
  rw [← (support A).orthogonal_orthogonal, Submodule.mem_orthogonal'] at h
  push_neg at h
  obtain ⟨y,hy,hv⟩ := h
  have he := (Submodule.mem_orthogonal _ _).mp hy (gram A y)
    (show gram A y ∈ support A from ⟨y,rfl⟩)
  rw [gram_eval,real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at he
  refine ⟨(2*(c-D.energy f+1)/⟪L (D.trace f),y⟫_ℝ) • y,?_⟩
  rw [dual,map_smul,he,smul_zero,norm_zero,real_inner_smul_right,div_mul_cancel₀ _ hv]
  linarith

def values := {q | ∃ f, ∃ h : L (D.trace f) ∈ support A,
  D.energy f + penalty A ⟨L (D.trace f),h⟩ = q}

theorem reduction {price : V → ℝ} (hprice : ∀ z, IsGLB (range (dual D L A z)) (price z)) :
    IsLeast (values D L A) (⨆ z, price z) := by
  obtain ⟨⟨f,w,hw,hq⟩,hu⟩ := minimax D L A hprice
  have hl : ⨆ z, price z ∈ lowerBounds (values D L A) := by
    rintro _ ⟨g,hg,rfl⟩
    rw [penalty_eq]
    exact hu ⟨g,A (solve A ⟨_,hg⟩),(solve_gram A ⟨_,hg⟩).symm,rfl⟩
  have hv : L (D.trace f) ∈ support A := hw.symm ▸ normal_solution A w
  refine ⟨⟨f,hv,le_antisymm ?_ (hl ⟨f,hv,rfl⟩)⟩,hl⟩
  exact (add_le_add_left (penalty_le A ⟨_,hv⟩ w hw) _).trans_eq hq





end RenewableSelfRevision.Trace
