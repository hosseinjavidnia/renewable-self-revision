import RenewableSelfRevision.Recovery.Interface
import RenewableSelfRevision.JointLearning.Episode
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

def diagnostic (τ α : ℝ) :=
  32/(3*(1/16)^2)*(log (2/α)+log (1/(half τ).real (band (1/16))))
def separation : ℝ := 0.080-1/24
def precise (τ α ε : ℝ) (n : ℕ) :=
  0 < n ∧ diagnostic τ α ≤ n ∧ 2/exp (n*separation^2/2) < ε/8

theorem finite (τ α : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, precise τ α ε n := by
  have hh := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const
      (show 0 < separation^2/2 by norm_num [separation]))
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (diagnostic τ α)),
    (tendsto_const_nhds (x:=(2:ℝ))).div_atTop hh |>.eventually
      (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity))] with n hn h₁ h₂
  exact ⟨hn,h₁,by simpa only [Function.comp_apply,mul_div_assoc] using h₂⟩

def fires (T : Trials μ F) (n : ℕ) (ω : Ω) :=
  (∀ j < n, T.keep j ω = 1) ∧ n/24 ≤ rawScore T n ω

theorem certified (T : Assay μ F) (ht : 0 < τ) (ha : 0 < α)
    (hn : diagnostic τ α ≤ n) (ω : Ω)
    (hb : ∀ j < n, T.beta j ω ≤ 1/256)
    (hh : fires T.toTrials n ω) :
    T.count n ω = n ∧ 1/α ≤ formula τ n (T.total n ω)/2 := by
  have hc : T.count n ω = n := by
    unfold Assay.count retained
    rw [Finset.sum_congr rfl fun i hi => hh.1 i (Finset.mem_range.mp hi)]
    simp
  refine ⟨hc,JointLearning.crossed T ht (δ:=1/16) (by norm_num) ha hn n ω hc ?_⟩
  have hs : rawScore T.toTrials n ω - T.total n ω ≤ ∑ _i ∈ Finset.range n, (1/256:ℝ) := by
    rw [rawScore,Assay.total,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [hh.1 i (Finset.mem_range.mp hi),one_mul,one_mul,sub_sub_cancel]
    exact hb i (Finset.mem_range.mp hi)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  linarith [hh.2]

variable [IsProbabilityMeasure μ]

theorem license (T : Assay μ F) (ht : 0 < τ) (ha : 0 < α)
    (hn : diagnostic τ α ≤ n) (hb : ∀ j < n, ∀ ω, T.beta j ω ≤ 1/256)
    (hnull : T.Null) (E : Set Ω)
    (h : ∀ ω ∈ E, fires T.toTrials n ω) : μ.real E ≤ α := by
  refine (JointLearning.fresh T ht hnull ha
    (fun k ω => formula τ (T.count k ω) (T.total k ω)) (fun _ _ => le_rfl) E ?_).2
  intro ω hω
  obtain ⟨hc,hh⟩ := certified T ht ha hn ω (fun j hj => hb j hj ω) (h ω hω)
  exact ⟨n,by dsimp only;rw [hc];linarith [one_div_pos.mpr ha]⟩

def fixed (T : Trials μ F) (n : ℕ) (b : Bool) (d : ℝ) :=
  ∀ j < n, ∀ ω, T.keep j ω = 1 ∧ T.mean j ω = sign b * d

theorem potential {b : Bool} {d : ℝ} (T : Trials μ F) (hn : precise τ α ε n)
    (hd : 0.080 ≤ d) (h : fixed T n b d) :
    μ.real {ω | ¬ (fires T n ω ↔ b = true)} < ε/8 := by
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_) (attained_bound T n separation
    (by norm_num [separation]))) hn.2.2
  intro ω hω
  have hc : retained T n ω = n := by
    unfold retained
    rw [Finset.sum_congr rfl fun i hi => (h i (Finset.mem_range.mp hi) ω).1]
    simp
  have hs : meanScore T n ω = n*(sign b*d) := by
    unfold meanScore
    have hh (i : ℕ) (hi : i ∈ Finset.range n) : T.keep i ω*T.mean i ω = sign b*d := by
      obtain ⟨ha,hb⟩ := h i (Finset.mem_range.mp hi) ω
      rw [ha,hb,one_mul]
    rw [Finset.sum_congr rfl hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine ⟨n,hc,?_⟩
  rw [score_eq,hs]
  have hw : ∀ j < n, T.keep j ω = 1 := fun i hi => (h i hi ω).1
  have hx := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)
  cases b <;>simp [fires,sign,separation] at hω ⊢
  · exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by linarith [hω hw]) (neg_le_abs _)

end RenewableSelfRevision.Recovery
