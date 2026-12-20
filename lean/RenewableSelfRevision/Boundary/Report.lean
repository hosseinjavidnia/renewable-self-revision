import RenewableSelfRevision.Boundary.Selector
import RenewableSelfRevision.Boundary.Slack

noncomputable section
namespace RenewableSelfRevision.Boundary
open Finset
open scoped Classical

variable {A Y Z : Type*} [Fintype Y]

/-- A fixed plan can include unreported successful branches in u. -/
def total (D : Y → Menu A) (s : Y → A → ℝ) (u : ℝ) :=
  u + ∑ y, (D y).best (s y)

def report [Fintype Z] (r : Z → ℝ) (m : Z → Y → ℝ) (W : Z → Y → A → ℝ)
    (y : Y) (a : A) := ∑ z, r z * m z y * W z y a

theorem select (D : Y → Menu A) (s : Y → A → ℝ) (u : ℝ) :
    ∃ f : Y → A, (∀ y, f y ∈ (D y).allowed) ∧ u + ∑ y, s y (f y) = total D s u := by
  choose f hf he using fun y => (D y).attained (s y)
  exact ⟨f,hf,by simp only [total,he]⟩

theorem finite_report [Fintype Z] (r : Z → ℝ) (m : Z → Y → ℝ) (W : Z → Y → A → ℝ)
    (D : Y → Menu A) (u : ℝ) :
    IsGreatest {v | ∃ f : Y → A, (∀ y, f y ∈ (D y).allowed) ∧
        u + (∑ z, ∑ y, r z * m z y * W z y (f y)) = v} (total D (report r m W) u) := by
  obtain ⟨f,hf,he⟩ := select D (report r m W) u
  constructor
  · exact ⟨f,hf,by rw [sum_comm]; exact he⟩
  rintro _ ⟨g,hg,rfl⟩
  rw [sum_comm]
  exact add_le_add_left (sum_le_sum fun y _ => (D y).available (report r m W y) (hg y)) u

theorem random_report (D : Y → Menu A) (s : Y → A → ℝ) (u : ℝ) (p : Y → A → ℝ)
    (hn : ∀ y, ∀ a ∈ (D y).allowed, 0 ≤ p y a)
    (ht : ∀ y, ∑ a ∈ (D y).allowed, p y a = 1) :
    u + (∑ y, ∑ a ∈ (D y).allowed, p y a * s y a) ≤ total D s u :=
  add_le_add_left (sum_le_sum fun y _ => (D y).lottery (s y) (hn y) (ht y)) u

theorem constant_forced (H L : ℝ) (f : Rule Bool) (hc : ∀ i j, f.positive i = f.positive j) :
    (Slack.point true).tv (Slack.point false) = 1 ∧
    (Slack.point true).reward (Slack.point false) H L f = (H+L)/2 := by
  constructor
  · norm_num [Mass.tv,Mass.residual,Mass.common,Slack.point]
  rw [Mass.formula,Mass.blind _ _ f hc,payoff]
  ring

/-! A hidden fair draw can change before deployment. Both initial
drives face these same late-sign conditional report laws. -/
namespace Redraw
def old := Slack.point true
def opposite : Mass Bool :=
  ⟨fun y => if y then 1/5 else 4/5,by intro i; cases i <;> norm_num,by norm_num⟩

def turn (f : Rule Bool) := opposite.avg (fun y => 1-f.positive y)/2
def follow := old.optimal opposite

theorem score (f : Rule Bool) :
    old.accuracy opposite f = 1/2 + 2/5*(f.positive true - f.positive false) := by
  norm_num [Mass.accuracy,old,opposite,Slack.point]
  ring

theorem posterior :
    old.p true / (old.p true + opposite.p true) = 5/6 ∧
    opposite.p false / (old.p false + opposite.p false) = 1 := by
  norm_num [old,opposite,Slack.point]

theorem example_values :
    old.accuracy opposite follow = 9/10 ∧ turn follow = 2/5 ∧
    turn follow < old.accuracy opposite follow / 2 := by
  norm_num [Mass.accuracy,follow,turn,Mass.optimal,old,opposite,Slack.point,Mass.avg]

theorem unique (f : Rule Bool) (h : 9/10 ≤ old.accuracy opposite f) :
    f.positive true = 1 ∧ f.positive false = 0 ∧ turn f = 2/5 := by
  rw [score] at h
  have ht : f.positive true = 1 := by linarith [(f.valid true).2,(f.valid false).1]
  have hf : f.positive false = 0 := by linarith [(f.valid false).1]
  exact ⟨ht,hf,by norm_num [turn,opposite,Mass.avg,ht,hf]⟩

end Redraw
end RenewableSelfRevision.Boundary
