import RenewableSelfRevision.HistoricalInformation.Transport

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set Filter Topology Relation
variable {X : Type*} {w : X → X → Set ℝ} {v u : X → Bool} {ω : ℝ → ℝ} {r L : ℝ}

/-- Collect all chart bounds applying to this pair. A verified equivalence
contributes a zero bound. A pair with no comparisons gets the empty set. -/
def BridgeLaw (w : X → X → Set ℝ) (v : X → Bool) :=
  ∀ x y,∀ r ∈ w x y,2*|digit (v x)-digit (v y)| ≤ r

def Edge (w : X → X → Set ℝ) (x y : X) := ∃ r ∈ w x y,r < 2

theorem compatible (hw : ∀ x y, w x y ⊆ Icc (0:ℝ) 2) :
    BridgeLaw w v ↔ ∀ x y,v x ≠ v y → ∀ r ∈ w x y,r=2 := by
  constructor
  · intro h x y he r hr
    have hh := h x y r hr
    apply le_antisymm (hw x y hr).2
    revert he hh
    cases v x <;>cases v y <;>norm_num [digit]
  · intro h x y r hr
    by_cases he : v x = v y
    · simpa [he] using (hw x y hr).1
    rw [h x y he r hr]
    cases v x <;>cases v y <;>norm_num [digit]

theorem graph (hw : ∀ x y, w x y ⊆ Icc (0:ℝ) 2) :
    BridgeLaw w v ↔ respects (Edge w) v := by
  rw [compatible hw]
  constructor
  · rintro h x y ⟨r,hr,ht⟩
    exact by_contradiction fun he => ht.ne (h x y he _ hr)
  · intro h x y he r hr
    exact (hw x y hr).2.eq_or_lt.resolve_right (fun hr' => he (h x y ⟨r,hr,hr'⟩))

theorem classified (hw : ∀ x y, w x y ⊆ Icc (0:ℝ) 2)
    (hu : BridgeLaw w u) (A : Set X) :
    (∀ v,BridgeLaw w v → EqOn v u A → v=u) ↔
      ∀ x,∃ a ∈ A,EqvGen (Edge w) x a := by
  have hh := (graph hw).mp hu
  constructor
  · intro h x
    by_contra! h'
    obtain ⟨v,hv,ha,he,_⟩ := free_class hh h' (!u x)
    rw [h v ((graph hw).mpr hv) ha] at he
    cases hu : u x <;>simp [hu] at he
  · intro h v hv ha
    exact covered ((graph hw).mp hv) hh ha h

theorem gap (hω : ContinuousWithinAt ω (Icc 0 1) 0) (h0 : ω 0 = 0) :
    ∃ δ > 0,∀ r ∈ Icc (0:ℝ) 1,r < δ → ω r < 2 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp hω 2 (by norm_num)
  refine ⟨δ,hδ,fun r hr ht => ?_⟩
  have h := hh hr (by simpa [Real.dist_eq,abs_of_nonneg hr.1] using ht)
  rw [h0,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans_lt h

theorem linear_gap (hL : 0 < L) :
    min 2 (L*r)=2 ↔ 2/L ≤ r := by
  rw [min_eq_left_iff,div_le_iff₀' hL]

theorem mismatch {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (hr : ∀ n,d n ∈ Icc (0:ℝ) 1)
    (hω : ContinuousWithinAt ω (Icc 0 1) 0) (h0 : ω 0 = 0)
    (hu : ∀ n,2 ≤ ω (d n)) : False := by
  obtain ⟨δ,hδ,hh⟩ := gap hω h0
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hδ)).exists
  exact (hu n).not_gt (hh _ (hr _) hn)

theorem connected_chart [PseudoMetricSpace X] [PreconnectedSpace X]
    (hd : ∀ x y : X,dist x y ≤ 1) (hω : ContinuousWithinAt ω (Icc 0 1) 0)
    (h0 : ω 0 = 0)
    (hu : ∀ x y,v x ≠ v y → 2 ≤ ω (dist x y)) (x y : X) : v x=v y := by
  obtain ⟨δ,hδ,hh⟩ := gap hω h0
  have hv : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro a
    apply ContinuousAt.congr (f:=fun _ => v a) continuousAt_const
    filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
    exact (by_contradiction fun he => (hu b a he).not_gt
      (hh _ ⟨dist_nonneg,hd b a⟩ hb) : v b = v a).symm
  exact isPreconnected_univ.constant hv.continuousOn (mem_univ x) (mem_univ y)

/-- A graded observation with a continuous value does not force the entire
episode assignment to become continuous in its isolated-absence topology. -/
def grade : Option ℝ → ℝ
  | none => 0
  | some t => t

def episode (t : ℝ) := if 0 < t then some t else none

theorem separate_grade : Continuous (grade ∘ episode) ∧ episode 0 = none ∧
    ∀ x > 0,(episode x).isSome = true := by
  have hh : grade ∘ episode = fun x => max x 0 := by
    ext x;by_cases h : 0 < x
    · simp [episode,h,grade,max_eq_left h.le]
    · simp [episode,h,grade,max_eq_right (not_lt.mp h)]
  rw [hh]
  exact ⟨continuous_id.max continuous_const,by simp [episode],fun _ h => by simp [episode,h]⟩

end RenewableSelfRevision.HistoricalInformation
