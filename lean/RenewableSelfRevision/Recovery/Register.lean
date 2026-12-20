import RenewableSelfRevision.Recovery.Investment
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
open RenewableSelfRevision.Commit RenewableSelfRevision.JointLearning Outcome

/-- Only the oriented row of the changing route is replaced. The
first coefficient in its physical coordinates need not vanish. -/
structure Record where
  sign : Bool
  fixedSlope : ℝ
  turnSlope : ℝ
  fixed : 0 < fixedSlope
  ranked : 0 < turnSlope

namespace Record
variable (x : Record)
def second := Recovery.sign x.sign * x.turnSlope

theorem turnover {w v : ℝ} (b : ℝ) (hw : 0 < w) (hv : 0 < v)
    {M N : V →L[ℝ] V} (hm : Projector M) (hn : Projector N)
    (hM : ∀ t, (∃ y, M y = t) ↔ ∃ y, gram w v x.fixedSlope b x.second y = t)
    (hN : ∀ t, (∃ y, N y = t) ↔ ∃ y, covariance (w*x.fixedSlope^2) 0 y = t) :
    A - M = 0 ∧ A - N = P := by
  have hh : x.second ≠ 0 := by
    have hu := x.ranked.ne'
    unfold second
    exact mul_ne_zero (by cases x.sign <;>norm_num [Recovery.sign]) hu
  exact mixed_release x.fixed hh hw hv (gram_exact w v x.fixedSlope b x.second) hm hn hM hN

end Record

def beginAt {h : Pace.Setup n ε α τ} (g : Initial.Fixture h)
    {l : ℕ} (d : Desk i n ε α τ) (s : Bool)
    {p : Data (g.tests i) l} {w : d.Ω}
    (hp : p ∈ g.credit i l) (hw : w ∈ Initial.clearedRoute i d) : Record where
  sign := s
  fixedSlope := 2*g.slope (g.numbers i p)
  turnSlope := 2*Gauge.reading d.offset (d.slopes true w)
  fixed := by linarith [hp.1.2.2,g.hs]
  ranked := by linarith [show 0.02 < Gauge.reading d.offset (d.slopes true w) from hw.2.2.1]

namespace Desk
variable (d : Desk i n ε α τ) (x : Record) (R : Bool → d.Ω → Path n)

theorem fresh_rank {w : d.Ω} (h : w ∈ d.goal x.sign R true) :
    w ∈ Initial.clearedRoute i d := by
  have hc : completed i (outcome i (d.actual true x.sign (R true) w)) := h
  have he : d.ok true Guard.quiet w = true := by
    have hu := hc.1.1
    cases hh : d.ok true Guard.quiet w
    · simp [outcome,actual,hh] at hu
    rfl
  rw [actual,if_pos he] at hc
  obtain ⟨hp,hf,hv,_⟩ := changed hc rfl
  simp only [nominal,Bool.and_eq_true,decide_eq_true_eq] at hf hv
  exact ⟨hf.2,hv.2,hf.1.2,hp⟩

def next (b : Bool) {w : d.Ω} (h : w ∈ d.goal x.sign R b) : Record :=
  if hb : b = true then
    {x with sign := !x.sign
            turnSlope := 2*Gauge.reading d.offset (d.slopes true w)
            ranked := by
              have hv := (d.fresh_rank x R (w:=w) (hb ▸ h)).2.2.1
              unfold Gauge.positive at hv
              linarith}
  else x

theorem transferred (b : Bool) {w : d.Ω} (h : w ∈ d.goal x.sign R b) :
    let y := d.next x R b h
    let a := outcome i (d.run x.sign R b w)
    y.fixedSlope = x.fixedSlope ∧ y.sign = a.installed ∧
    a.service ∧ a.apparatus ∧ a.work ∧ a.clean ∧
    (b = true → y.sign ≠ x.sign ∧ a.released ∧ a.newRecord ∧ a.validated ∧
      (i = .catalyst → a.moved = 1 ∧ a.assessed = 1 ∧ a.pilot)) ∧
    (b = false → y = x ∧ a.moved = 0 ∧ a.released = false) := by
  intro y a
  have hh : completed i a := h
  have hx : a.sign = x.sign ∧ a.flip = b := by
    unfold a run actual;split <;>exact ⟨rfl,rfl⟩
  have hm := hh.2.2.2.1.2.2.2.2.1
  cases b
  · have hy : y = x := by simp [y,next]
    obtain ⟨hs,_,hg,hu,_,hr,ha,hw,hd⟩ := stay hh hx.2
    exact ⟨by rw [hy],by rw [hy,hg,hx.1],hs,ha,hw,hd,by simp,fun _ => ⟨hy,hu,hr⟩⟩
  obtain ⟨hs,_,hr,hi,hv,ht,ha,hw,hd,hf⟩ := flip hh hx.2
  have hz : y.sign = a.installed := by simp [y,next,hm,hx.1,hx.2]
  exact ⟨by simp [y,next],hz,hs,ha,hw,hd,fun _ =>
    ⟨by rwa [hz,←hx.1],hr,hv,ht,hf⟩,by simp⟩

end Desk
end Tape
end RenewableSelfRevision.Recovery
