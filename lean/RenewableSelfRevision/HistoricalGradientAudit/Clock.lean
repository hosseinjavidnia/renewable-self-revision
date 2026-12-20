import RenewableSelfRevision.Remote.Entry
import RenewableSelfRevision.Predictor.Poisson

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Remote.Entry Predictor

/-- Zero rate means the corresponding clock never fires. The convention
    at (0,0) separately records no success, rather than a conditional race. -/
def winProb (ρ f : ℝ) :=
  if ρ=0 then (0:ℝ) else if f=0 then 1 else (contest ρ f).real contact

theorem weightedRace {ρ f : ℝ} (hρ : 0 ≤ ρ) (hf : 0 ≤ f) (ht : 0 < ρ+f) :
    winProb ρ f = ρ/(ρ+f) ∧ winProb ρ f + winProb f ρ = 1 := by
  have he {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
      winProb a b = a/(a+b) := by
    rcases ha.eq_or_lt with h0|ha
    · simp [← h0,winProb]
    rcases hb.eq_or_lt with h0|hb
    · simp [← h0,winProb,ha.ne']
    rw [winProb,if_neg ha.ne',if_neg hb.ne',win ha hb]
  rw [he hρ hf ht,he hf hρ (by linarith),add_comm f ρ,← add_div,div_self ht.ne']
  exact ⟨rfl,rfl⟩

theorem sameSupport :
    winProb 1 1 = 1/2 ∧ winProb 2 1 = 2/3 ∧ winProb 1 1 < winProb 2 1 := by
  rw [(weightedRace (ρ:=1) (f:=1) (by norm_num) (by norm_num) (by norm_num)).1,
      (weightedRace (ρ:=2) (f:=1) (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num

theorem meanNoCeiling {H : ℝ} (hH : 0 < H) :
    HasSum (poisson H) 1 ∧ HasSum (fun n => poisson H n * n) H ∧
    ∀ b : ℝ, ∃ n : ℕ, b < (n:ℝ) ∧ 0 < poisson H n := by
  refine ⟨poisson_sum H,poisson_mean H,fun b => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact ⟨n,hn,by unfold poisson; positivity⟩

end RenewableSelfRevision.HistoricalGradientAudit
