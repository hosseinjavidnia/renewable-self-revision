import RenewableSelfRevision.Kinetic.Timer

noncomputable section
namespace RenewableSelfRevision.Kinetic.Precision
open Set Real Filter Topology MeasureTheory ProbabilityTheory First Boundary.Clock
open scoped Classical

variable {l H ε δ L η J r p x y a b : ℝ} {m n k : ℕ}

theorem tick_mass (hr : 0 < r) (hx : 0 ≤ x) (hy : x < y) :
    0 < (Boundary.Clock.timer r).real (Ioc x y) := by
  haveI := isProbabilityMeasure_expMeasure hr
  rw [←Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hy.le) measurableSet_Iic,Boundary.Clock.timer,
    if_pos hr,←cdf_eq_real,←cdf_eq_real,cdf_expMeasure_eq hr,cdf_expMeasure_eq hr,
    if_pos hx,if_pos (hx.trans hy.le)]
  exact sub_pos.mpr (sub_lt_sub_left (exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left hy hr))) _)

def target (a b : ℝ) (s : Set ℝ) (e : Bool) :=
  if e then First.take a b s else First.skip a b s

theorem mark_mass (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : x < y) (e : Bool) :
    0 < (First.law a b).real (target a b (Ioc x y) e) := by
  have hp := tick_mass (add_pos ha hb) hx hy
  cases e
  · rw [target,if_neg (by decide),losing ha.le hb.le measurableSet_Ioc]
    exact mul_pos (div_pos hb (by positivity)) hp
  rw [target,if_pos rfl,winning ha.le hb.le measurableSet_Ioc]
  exact mul_pos (div_pos ha (by positivity)) hp

def requested (k : ℕ) (i : Fin n) := decide (i.val < k)
def time (z : ℝ × ℝ) := min z.1 z.2
def report (z : ℝ × ℝ) := decide (z.1 < z.2)

theorem read (ha : 0 < a) (hb : 0 < b) {s : Set ℝ} {e : Bool} {z : ℝ × ℝ}
    (h : z ∈ target a b s e) : time z ∈ s ∧ report z = e := by
  cases e
  · change z ∈ First.skip a b s at h
    have hu : z.2 < z.1 := h.2.2 ha
    rw [time,min_eq_right hu.le,report,decide_eq_false hu.not_gt]
    exact ⟨h.2.1,rfl⟩
  change z ∈ First.take a b s at h
  have hu : z.1 < z.2 := h.2.2 hb
  rw [time,min_eq_left hu.le,report,decide_eq_true hu]
  exact ⟨h.2.1,rfl⟩

theorem tally (hk : k ≤ n) : (∑ i : Fin n, if requested k i then (1:ℕ) else 0) = k := by
  simp only [requested,decide_eq_true_eq,← Finset.card_filter]
  rcases hk.eq_or_lt with h|h
  · subst k
    simp
  have he : Finset.univ.filter (fun i : Fin n => i.val < k) = Finset.Iio ⟨k,h⟩ := by
    ext i
    exact (by simp [Fin.lt_def])
  rw [he,Fin.card_Iio]

abbrev Tapes (n : ℕ) := Fin n → ℝ × ℝ
def draws (n : ℕ) (a b : ℝ) := Measure.pi fun _ : Fin n => First.law a b

def wanted (n m k : ℕ) (a b : ℝ) : Set (Tapes n) :=
  Set.univ.pi (fun i => target a b (early m (a+b)) (requested k i))

theorem measurable_wanted (n m k : ℕ) (a b : ℝ) : MeasurableSet (wanted n m k a b) := by
  refine MeasurableSet.pi (to_countable _) ?_
  intro i _
  unfold target
  split
  · exact measurable_take _ _ measurableSet_Ioc
  exact measurable_swap (measurable_take _ _ measurableSet_Ioc)

theorem product_pos {X I : Type*} [Fintype I] [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {D : I → Set X} (hp : ∀ i, 0 < ν.real (D i)) :
    0 < (Measure.pi (fun _ : I => ν)).real (Set.univ.pi D) := by
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => hp i

namespace Timer
variable (T : Timer l H ε δ L η J)

theorem possible (ha : 0 < a) (hb : 0 < b) (hr : a+b ∈ Icc l H) (k : ℕ) :
    0 < (draws T.count a b).real (wanted T.count T.res k a b) := by
  obtain ⟨hx,hy,_⟩ := T.window hr
  exact product_pos (fun _ => mark_mass ha hb hx.le hy _)

theorem observe (ha : 0 < a) (hb : 0 < b) (hr : a+b ∈ Icc l H)
    (hk : k ≤ T.count) {w : Tapes T.count} (hw : w ∈ wanted T.count T.res k a b) :
    (∑ i, if Precision.report (w i) then (1:ℕ) else 0) = k ∧
    (∀ i, time (w i) ∈ Ioc 0 (stopTime l)) ∧
    let D := T.spreadSet l (T.same (fun i => time (w i)))
    a+b ∈ D ∧ sSup D - sInf D < ε := by
  have he (i) := read ha hb (hw i (Set.mem_univ _))
  have hi (i) : time (w i) ∈ early T.res (a+b) := (he i).1
  obtain ⟨hx,_,hy⟩ := T.window hr
  refine ⟨?_,fun i => ⟨hx.trans (hi i).1,(hi i).2.trans hy.le⟩,T.report hr hi⟩
  simp_rw [fun i => (he i).2]
  exact tally hk

end Timer
end RenewableSelfRevision.Kinetic.Precision
