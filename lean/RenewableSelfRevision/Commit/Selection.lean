import RenewableSelfRevision.Commit.Experiment
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

namespace Trial
open Act RenewableSelfRevision.Predictor
variable {X : Type*} {l : Filter X} {q : X → Trial} {p : Trial}

def flip (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : Device :=
  ⟨Bool,inferInstance,weight z,bitValue,
    ⟨fun i => by cases i; exact sub_nonneg.mpr hz.2; exact hz.1,
      by simp [weight]⟩,fun i => by cases i <;>norm_num [bitValue]⟩
theorem hit (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : (flip z hz).value = z := by
  simp [Device.value,flip,expectation,weight,bitValue]

def test (H : Admissible p) (a : Act) :=
  flip (p.afterReport a) (Ioo_subset_Icc_self (conditional H a))

def estimate (x : Act → ℚ) (r : ℚ) (a : Act) := max 0 (x a-r)
def guards (x : Act → ℚ) (r : ℚ) (a : Act) : Four := fun _ =>
  ((1:ℝ)+85/100)*estimate x r a-1

theorem computed {r : ℚ} (hp : p.passes) (hr : 4*(r:ℝ) ≤ p.slack)
    (x : Act → ℚ) (hx : ∀ a, |(x a:ℝ)-p.afterReport a| ≤ r)
    (H : Admissible p) :
    let s := fun i => (estimate x r i:ℝ)
    Reading p s (guards x r) (x hold+(r:ℝ)) ∧
    ((1-estimate x r hold:ℚ):ℝ) ∈ Icc (1-p.afterReport hold) 1 := by
  intro s
  have he (i : Act) : s i = max 0 ((x i:ℝ)-r) := by simp [s,estimate]
  have hl (i : Act) : s i ≤ p.afterReport i := by
    rw [he,max_le_iff]
    exact ⟨(conditional H _).1.le,by linarith [(abs_le.mp (hx i)).2]⟩
  have h := abs_le.mp (hx hold)
  have hc : p.afterReport combined-2*r ≤ s combined := by
    rw [he]
    exact le_max_of_le_right (by linarith [(abs_le.mp (hx combined)).1])
  have hs : 0 ≤ (r:ℝ) := (abs_nonneg _).trans (hx hold)
  have hw := slack_pos hp
  refine ⟨⟨hl,by linarith [h.1],by linarith [h.2],by linarith,?_⟩,?_⟩
  · intro i
    change _ ≤ (1+85/100)*s combined-1
    linarith
  rw [Rat.cast_sub,Rat.cast_one]
  have ht : 0 ≤ s hold := (le_max_left _ _).trans_eq (he hold).symm
  exact ⟨sub_le_sub_left (hl hold) _,sub_le_self _ ht⟩

theorem calibrate (H : Admissible p) (hp : p.passes)
    {δ : ℝ} (ha : δ ∈ Ioc (0:ℝ) 1) :
    ∃ r : ℚ, 0 < r ∧ 4*(r:ℝ) ≤ p.slack ∧ ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x : Data (test H) n, covered (test H) δ x →
      let y := Axis.record (test H) q x
      let s := fun i => (estimate y r i:ℝ)
      Reading p s (guards y r) (y hold+(r:ℝ)) ∧
      ((1-estimate y r hold:ℚ):ℝ) ∈ Icc (1-p.afterReport hold) 1 := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show 0 < p.slack/4 from
    div_pos (slack_pos hp) (by norm_num))
  obtain ⟨q,hq,hn⟩ := Axis.accuracy hr ha
  have hl : 4*(r:ℝ) ≤ p.slack := by linarith
  refine ⟨r,by exact_mod_cast hr,hl,q,hq,?_⟩
  filter_upwards [hn] with n hh
  intro x hx y
  refine computed hp hl y ?_ H
  intro a
  have hw := Axis.stored _ hq x hx a
  rw [test,hit] at hw
  exact hw.trans hh.le

end Trial
end RenewableSelfRevision.Commit
