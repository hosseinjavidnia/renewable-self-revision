import RenewableSelfRevision.Commissioning.Endpoint
noncomputable section
namespace RenewableSelfRevision.Commissioning.Catalyst
open Set Filter Topology RenewableSelfRevision.Learning RenewableSelfRevision.Commit RenewableSelfRevision.Latches
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.JointLearning
open scoped Classical

variable {B : Tank} {d p g t : ℝ} {s : Bool} {r : ℚ} {y : Readings} {F : Index → ℝ}
def q (n : ℕ) := (1:ℚ)/(n:ℚ)^2
def G (t : ℝ) := 0.0001*t*0.25
def a (j : Bool) : ℝ := if j then 0 else 1
def b (s j : Bool) : ℝ := if j then sgn s else 0
def J (B : Tank) (d p g t : ℝ) (s j : Bool) :=
  mixedColumn B 50 4 1 d g t 1 p (a j) (b s j)
def table (B : Tank) (d p g t : ℝ) (s : Bool) : Axis.Cell → ℝ
  | (none,i) => mixedBase B 50 4 1 d g t 1 p i
  | (some (j,w),i) => mixedSetting B 50 4 1 d g t 1 p (a j) (b s j) (if w then t else -t) i

def unbiased (t : ℝ) :=
  0 < t ∧ t < 1/2 ∧ ∀ B d p g s,
    Forecast.Allowed B d p → g ∈ Icc (0:ℝ) 1 →
    ∀ j i, |Axis.differ (table B d p g t s) t j i-J B d p g t s j i| ≤ G t/20

theorem limit : ∀ᶠ n : ℕ in atTop, unbiased (q n : ℝ) := by
  obtain ⟨C,hC,h⟩ := two_columns (M:=130) (by norm_num)
  have he : Tendsto (fun v => C*Scaling.forecast v) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp Tank.window).1.const_mul C
  have ht := (tendsto_nhdsWithin_iff.mp Tank.window).1
  simp only [q,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
  apply tendsto_natCast_atTop_atTop.eventually (p:=fun x : ℝ => unbiased (Scaling.forecast x))
  filter_upwards [h,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.000001)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_gt_atTop 0]
    with v hv h₁ h₂ h₃
  let t := Scaling.forecast v
  have ht' : 0 < t := by unfold t Scaling.forecast;positivity
  refine ⟨ht',h₂,?_⟩
  intro B d p g s ha hg j i
  have hα : |a j| ≤ 1 := by cases j <;>norm_num [a]
  have hβ : |b s j| ≤ 1 := by cases j <;>norm_num [b,unit]
  have hh (u z : ℝ) (hu : |u| ≤ 1) (hz : |z| ≤ 1) :
      Tank.majorant 50 (4+u) 1 d g (a j) z ≤ 130 := by
    have hw : |4+u| ≤ 5 := (abs_add_le ..).trans (by linarith [show |(4:ℝ)|=4 by norm_num])
    norm_num [Tank.majorant,Tank.ceiling,abs_of_nonneg ha.loss.1,abs_of_nonneg hg.1]
    constructor <;>linarith [ha.loss.2,hg.2]
  have hb := hv B 50 4 1 d g (a j) (b s j) 1 p ⟨by linarith [ha.high.1],ha.high.2⟩
    (hh 1 _ (by norm_num) hβ) (hh (-1) _ (by norm_num) (by simpa)) i
  refine hb.trans ?_
  change C*t^2/6 ≤ G t/20
  have hc : C*t < 0.000001 := h₁
  unfold G
  linarith [mul_lt_mul_of_pos_right hc ht']

variable {H M : ℕ} {η ε τ : ℝ}
abbrev Schedule (H M : ℕ) (η ε τ : ℝ) := Design.Calendar H M η ε τ 0.25

theorem choose (H M : ℕ) (hη : 0 < η) (he : 0 < ε) (τ : ℝ)
    (latency : ℕ → ℕ → ℕ → ℝ) :
    ∃ c : Schedule H M η ε τ, latency c.pilot c.v c.tests < c.study.T ∧ unbiased (q c.v : ℝ) := by
  obtain ⟨n,hf,hu⟩ := ((Forecast.one_time (by norm_num : (0:ℝ) < 0.25)).and limit).exists
  obtain ⟨c,hl,_⟩ := Design.plan H M hη he τ (by norm_num : (0:ℝ) < 0.25)
    (by norm_num : (0:ℝ) < 0.00001) (fun j _ k => latency j n k)
  exact ⟨{c with v:=n, window:=hf},hl,hu⟩

theorem calculated (c : Schedule H M η ε τ) (hb : unbiased (q c.v : ℝ))
    (ha : Forecast.Allowed B d p) (hg : g ∈ Icc (0:ℝ) 1)
    (hu : (risk s r y:ℝ) ∈ Icc (0.25:ℝ) 1)
    (hm : sampled F s r y) (hf : F ∘ board s = table B d p g (q c.v) s)
    (hr : 2*(r:ℝ) ≤ (q c.v:ℝ)^2) (he : (r:ℝ) ≤ (q c.v:ℝ)*(G (q c.v)/40)) :
    Fit s r (q c.v) y (Axis.initial B.W) (J B d p g (q c.v) s) (G (q c.v)) := by
  have hx : real (Axis.initial B.W) = start (Forecast.env B d p) := by
    ext i
    fin_cases i <;>simp [real,Axis.initial,start,Forecast.env,firstRates,switchRate]
  have hl (i) : mixedBase B 50 4 1 d g (q c.v) 1 p i-real (lower s r y) i ∈ Icc 0 ((q c.v:ℝ)^2) := by
    have hw := interval hm i
    rw [show F (board s (none,i)) = _ from congrFun hf (none,i),table] at hw
    exact ⟨hw.1,hw.2.trans hr⟩
  have hd := catalytic_direction (L:=real (lower s r y)) c (by norm_num) ha hg hu (unit s)
    (by simpa [q] using hl)
  apply paid_fit hb.1 ⟨by linarith [hu.1],hu.2⟩ hm _ _ he
  · rw [W,hx]
    simpa [Forecast.plane,Forecast.omega,J,a,b,q,G] using hd
  rw [hf]
  exact hb.2.2 _ _ _ _ _ ha hg

end RenewableSelfRevision.Commissioning.Catalyst
