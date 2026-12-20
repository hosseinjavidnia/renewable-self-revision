import RenewableSelfRevision.Inspection.Provision

noncomputable section
namespace RenewableSelfRevision.Inspection
open Filter Set Real Topology MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Learning RenewableSelfRevision.JointLearning

/-- A common interior threshold, independent of incumbent hazard once survival
is above the stated floor. The two powers can be set before pricing the clocks. -/
theorem risk_window {C : ℝ} (hc : 0.999 < C) (ht : C ≤ 1) :
    0.82 < C*Formation.race 5 ∧
    1-C*Formation.race 5 < 0.18 ∧ 0.20 < 1-C*Formation.race 3 ∧
    0.08 < C*(Formation.race 5-Formation.race 3) := by
  have hh := (Formation.race_bounds (j:=5) (by norm_num)).1
  have hl := (Formation.race_bounds (j:=3) (by norm_num)).2
  have hd := Formation.paired.2.2.2.1
  have h : 0.82 < C*Formation.race 5 := by nlinarith
  refine ⟨h,by linarith,?_,?_⟩ <;> nlinarith

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]

/-- Restrict to actual attainment on the matched branch. E scores the paired
difference, V scores the post-fitting loss in [0,1]. Both may be interrupted. -/
def veto (E V : Trials μ F) (a b : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ i j C, 0.999 < C ∧ C ≤ 1 ∧
    retained E i ω = n ∧ retained V j ω = n ∧
    meanScore E i ω = n*(C*Formation.race 5) ∧
    meanScore V j ω = n*(1-C*Formation.race 5) ∧
    (rawScore E i ω ≤ n*radius a n ∨ 0.2*n ≤ rawScore V j ω + n*rad b n)}

omit [IsProbabilityMeasure μ] in
private theorem upper_error (T : Trials μ F) {ω : Ω} {i n : ℕ}
    (hn : 0 < n) (hr : retained T i ω = n)
    (hu : ω ∉ ⋃ l, missed T 0.005 l) :
    |rawScore T i ω - meanScore T i ω| < n*radius 0.005 n := by
  obtain _|l := n
  · omega
  by_contra! h
  apply hu
  refine mem_iUnion.mpr ⟨l,i,?_,?_⟩
  · simpa only [Nat.cast_succ] using hr
  · rw [score_eq]
    simpa only [Nat.cast_succ] using h

/-- Fix the power budget separately from any positive confidence levels.
The count works simultaneously for every matched C in the window, every
admissible pair of trials, and all their attained-count inspection times. -/
theorem successor_power {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ E V : Trials μ F, μ.real (veto E V a b n) ≤ 0.01 := by
  have hp := radius_tends (show (0:ℝ) < 0.005 by norm_num) (by norm_num)
  have he := hp.add (radius_tends ha.1 ha.2)
  have hv := hp.add (rad_zero hb)
  filter_upwards [eventually_gt_atTop 0,
    he.eventually (gt_mem_nhds (show (0:ℝ)+0 < 0.82 by norm_num)),
    hv.eventually (gt_mem_nhds (show (0:ℝ)+0 < 0.02 by norm_num))] with n hn h₁ h₂
  intro E V
  have he' := coverage E (δ:=0.005) (by norm_num) (by norm_num)
  have hv' := coverage V (δ:=0.005) (by norm_num) (by norm_num)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add he' hv').trans (by norm_num)))
  rintro ω ⟨i,j,C,hc,ht,hr,hs,hm,hl,hrv⟩
  by_contra! h
  simp only [mem_union,not_or] at h
  change radius 0.005 n + radius a n < 0.82 at h₁
  change radius 0.005 n + rad b n < 0.02 at h₂
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨g,f,_⟩ := risk_window hc ht
  rcases hrv with t | t
  · have u := (abs_lt.mp (upper_error E hn hr h.1)).1
    linarith [mul_lt_mul_of_pos_left (h₁.trans g) hn']
  · have u := (abs_lt.mp (upper_error V hn hs h.2)).2
    have g' : (1-C*Formation.race 5)+(radius 0.005 n + rad b n) < 0.2 := by linarith
    linarith [mul_lt_mul_of_pos_left g' hn']

end RenewableSelfRevision.Inspection
