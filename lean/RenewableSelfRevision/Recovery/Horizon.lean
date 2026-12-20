import RenewableSelfRevision.Recovery.Reached
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
namespace Horizon

def rate : Plant → ℝ
  | .catalyst => race 50 * race 5
  | .exchange => 0.95 * (1-exp (-10))

theorem target (i : Plant) : 0.81 < rate i ∧ rate i ≤ i.compulsory ∧ rate i < 1 := by
  cases i <;>norm_num [rate,Plant.compulsory,lottery.1]
  · constructor <;>linarith [paired.1,paired.2.1]
  constructor <;>first | linarith [Exchange.exp10,exp_pos (-10)] |
    constructor <;>linarith [Exchange.exp10,exp_pos (-10)]

def small (N : ℕ) (ε : ℝ) :=
  ∀ i j, j ≤ N → (rate i+ε)^j < 1.0001*(rate i-2*ε)^j

theorem choose (N : ℕ) : ∀ᶠ e : ℝ in 𝓝 0, small N e := by
  have he (i : Plant) (j : Fin (N+1)) :
      ∀ᶠ e : ℝ in 𝓝 0, (rate i+e)^j.val < 1.0001*(rate i-2*e)^j.val := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    have hi : 0 < rate i := by linarith [(target i).1]
    simp only [add_zero,mul_zero,sub_zero]
    linarith [pow_pos hi j.val]
  filter_upwards [eventually_all.mpr (he .catalyst),eventually_all.mpr (he .exchange)]
    with e h₁ h₂ i j hj
  cases i
  · exact h₁ ⟨j,by omega⟩
  exact h₂ ⟨j,by omega⟩

theorem exists_tol (N : ℕ) (he : 0 < ε) :
    ∃ e, e ∈ Ioo (0:ℝ) ε ∧ e ∈ Ioc (0:ℝ) 0.0000001 ∧ small N e := by
  obtain ⟨z,hz,hh⟩ := Metric.eventually_nhds_iff.mp (choose N)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min he (lt_min hz (by norm_num : (0:ℝ) < 0.0000001)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  exact ⟨a,⟨ha,h₁⟩,⟨ha,h₄.le⟩,hh (by simpa [Real.dist_eq,abs_of_pos ha])⟩

variable {n : ℕ} {α τ : ℝ}
theorem cap (h : Tape.Pace.Setup n ε α τ) (i : Plant) :
    rate i-ε ≤ i.compulsory*Tape.Pace.duty i h.m h.T h.k ∧
    i.compulsory*Tape.Pace.duty i h.m h.T h.k ≤ rate i := by
  have he := h.he.1
  have ht := h.dose.2
  have hw := mul_lt_mul_of_pos_left h.ht h.hm
  have hi := (target i).1
  have hu := (target i).2.2
  suffices hh : ∃ t, t ∈ Icc (1-ε) 1 ∧
      i.compulsory*Tape.Pace.duty i h.m h.T h.k = rate i*t by
    obtain ⟨t,⟨hl,hh⟩,hy⟩ := hh
    rw [hy]
    exact ⟨by nlinarith,mul_le_of_le_one_right (by linarith) hh⟩
  cases i with
  | catalyst =>
    refine ⟨exp (-(h.m*2))*race h.k,⟨?_,?_⟩,rfl⟩
    · have hp : 1-ε/8 ≤ exp (-(h.m*2)) := by linarith [add_one_le_exp (-(h.m*2))]
      exact le_trans (by nlinarith) (mul_le_mul hp h.fast.1.le
        (by linarith [h.he.2]) (exp_pos _).le)
    exact mul_le_one₀ (exp_le_one_iff.mpr (by linarith [h.hm]))
      (by linarith [h.fast_lower]) h.fast.2.le
  | exchange =>
    refine ⟨exp (-(h.m*(h.T+1))),⟨by nlinarith [add_one_le_exp (-(h.m*(h.T+1)))],
      exp_le_one_iff.mpr (by nlinarith [h.hm])⟩,?_⟩
    simp [rate,Tape.Pace.duty,Exchange.cover,Exchange.factor,Plant.compulsory,lottery.1]
    ring

end Horizon
end RenewableSelfRevision.Recovery
