import RenewableSelfRevision.Commissioning.Workbook
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Commit RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {H M : ℕ} {η ε τ : ℝ} (c : Catalyst.Schedule H M η ε τ)

structure Layout where
  x : ℚ
  r : ℚ
  count : Cost c.level r
  biasC : Catalyst.unbiased (Catalyst.q c.v)
  biasX : Routing.exactTo c.study.m c.study.T x (Routing.G c.e)
  dx : (x:ℝ) ∈ Ioo (0:ℝ) (1/2)
  tol : (r:ℝ) ∈ Ioo (0:ℝ) 0.00001
  lower : 2*(r:ℝ) ≤ (Catalyst.q c.v:ℝ)^2
  signalC : (r:ℝ) ≤ (Catalyst.q c.v:ℝ)*(Catalyst.G (Catalyst.q c.v)/40)
  signalX : (r:ℝ) ≤ (x:ℝ)*(Routing.G c.e/40)

theorem buy (hb : Catalyst.unbiased (Catalyst.q c.v)) : Nonempty (Layout c) := by
  have he := c.study.he
  have hx : 0 < Routing.G c.e := by have h := he.1;unfold Routing.G;positivity
  obtain ⟨x,hd,h₁⟩ := Routing.step c.study.m c.study.T hx
  let t := (Catalyst.q c.v:ℝ)
  have ht : 0 < t := hb.1
  have hc : 0 < Catalyst.G t := by unfold Catalyst.G;positivity
  have hh := hd.1
  obtain ⟨r,hp,hr⟩ := exists_rat_btwn (show (0:ℝ) <
    min 0.00001 (min (t^2/2) (min (t*(Catalyst.G t/40)) ((x:ℝ)*(Routing.G c.e/40))))
      by positivity)
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hr
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hu
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  have ha : c.level ∈ Ioc (0:ℝ) 1 := ⟨c.risk.level.1,by linarith [c.risk.level.2,he.2]⟩
  obtain ⟨b⟩ := purchase ha hp
  exact ⟨x,r,b,hb,h₁,hd,⟨hp,hl⟩,by change _ ≤ t^2;linarith,h₄.le,h₅.le⟩

namespace Layout
variable {c} (l : Layout c)

def step : Plant → ℚ
  | .catalyst => Catalyst.q c.v
  | .exchange => l.x

def signal (c : Catalyst.Schedule H M η ε τ) : Plant → ℝ
  | .catalyst => Catalyst.G (Catalyst.q c.v)
  | .exchange => Routing.G c.e

def initial (K : ℕ) : Plant → Commit.Axis.Vector
  | .catalyst => Commit.Axis.initial (Sizing.tank K).W
  | .exchange => Routing.I K

variable {K D : ℕ} {a g : ℝ}

def response (K D : ℕ) (a g : ℝ) (i : Plant) (p : Bool → ℝ) (s : Bool) :=
  match i with
  | .catalyst => Catalyst.table (Sizing.tank K) a (p s) g (Catalyst.q c.v) s
  | .exchange => Routing.table c.study.m c.study.T s (p s) l.x (Routing.endValue K D s)

def column (c : Catalyst.Schedule H M η ε τ) (K D : ℕ) (a g : ℝ)
    (i : Plant) (p : Bool → ℝ) (s : Bool) :=
  match i with
  | .catalyst => Catalyst.J (Sizing.tank K) a (p s) g (Catalyst.q c.v) s
  | .exchange => Routing.J c.study.m c.study.T s (p s) (Routing.endValue K D s)

variable {i : Plant} {d : Desk i c.tests c.e c.level τ}
def prior (Z : Shock d) (s : Bool) := posterior d s (Z s)

theorem funded (Z : Shock d)
    (ha : a ∈ Icc (0:ℝ) 0.001) (hg : g ∈ Icc (0:ℝ) 1) (hd : D ≤ K) :
    possible (d:=d) (Z:=Z) (l.response K D a g i (prior Z)) := by
  intro s j
  cases i
  · exact Catalyst.measure d s (Z s) ha.1 hg.1 ⟨l.biasC.1,l.biasC.2.1⟩ _ _
  exact Routing.measure d s (Z s) c.study.hm (by linarith [c.study.ht]) hd l.x j

theorem gradient (Z : Shock d)
    (ha : a ∈ Icc (0:ℝ) 0.001) (hg : g ∈ Icc (0:ℝ) 1) (hd : D ≤ K)
    (s : Bool) {F : Index → ℝ} (hf : F ∘ board s = l.response K D a g i (prior Z) s)
    {y : Readings} (hy : sampled F s l.r y) (hu : (risk s l.r y:ℝ) ∈ Icc (0.25:ℝ) 1) :
    Fit s l.r (l.step i) y (initial K i) (column c K D a g i (prior Z) s) (signal c i) := by
  have hp := (reached d s true (Z s)).2
  cases i
  · exact Catalyst.calculated c l.biasC (Sizing.spanning K ha hp).1 hg hu hy hf l.lower l.signalC
  obtain ⟨_,_,_,hr,hs,_⟩ := Stage.clocks c.study.he c.study.ht c.study.hm c.study.dose
  exact Routing.calculated hd hp hr c.study.he.1 hs l.dx.1 l.biasX hu hy hf l.signalX

end Layout
end RenewableSelfRevision.Commissioning
