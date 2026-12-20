import RenewableSelfRevision.Inspection.Canonical
import RenewableSelfRevision.Exchange.Ready

/-! Resolve the clean pulse and both hold branches with their material
commands. The bit picking a branch is an actual delivered report.
The command for the exchange pair sets a lottery, never the successful
outcome of that lottery. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


namespace Lane
open RenewableSelfRevision.Hardware.Lane Act

def code (u : Word) (release strain : Bool) :=
  if release then shift u
  else stage u ++ [fuel,if strain then convert else expire,shear] ++ (links ++ pay)

theorem hold (p : Site) (w u : Word) (h : p.constructor) (hh : u.marks.length = p.width)
    (hn : p.neighbour) (strain : Bool) :
    Hardware.Lane.run p (Hardware.Lane.ready w) (code u false strain) = some (Hardware.Lane.ready w) := by
  simp only [code,Bool.false_eq_true,if_false,List.append_assoc,Hardware.Lane.append,
    (exposed w u hh hn).1,Option.bind_some]
  have hh := (growth w h).2.2
  rw [Hardware.Lane.append] at hh
  cases strain <;>exact hh

theorem paid (c : Desk .catalyst n ε α τ) (p : Site) (w u : Word)
    (h : p.constructor) (hh : u.marks.length = p.width) (hn : p.neighbour)
    {s : Bool} (hw : w.tip = some s) (hu : u.tip = some (!s))
    (z : c.Ω) (hz : z ∈ c.strict b) :
    let a := outcome .catalyst (c.nominal b s z)
    let target := if a.released then u else w
    let cmd := code u (issued a.signal) (c.spare b z)
    Hardware.Lane.run p (Hardware.Lane.ready w) cmd = some (Hardware.Lane.ready target) ∧
    target.tip = some a.installed ∧ a.service ∧ a.work ∧ a.apparatus ∧
    (b → target ≠ w ∧ c.spare b z ∧ a.assessed = 1 ∧ a.newRecord) ∧
    (¬b → target = w ∧ a.assessed = 0 ∧ ¬a.newRecord) := by
  intro a target cmd
  obtain ⟨_,_,_,hc,_,_,_,_,ha⟩ := c.strict_witness b s z hz
  obtain ⟨_,_,hs,⟨hm,hk,_,hr,he,_⟩,hp,_,hg,hy,hv,_⟩ := ha
  have hf : (outcome .catalyst (c.nominal b s z)).flip = b := rfl
  rw [hf] at hs hm hr he hv
  have hj : a.signal = some b := hs
  have hl : a.installed = xor s b := he
  have hn' : target = if b then u else w := by unfold target;rw [show a.released = b from hr]
  have hi : u ≠ w := fun hu' => by
    rw [hu',hw] at hu
    cases s <;>contradiction
  refine ⟨?_,?_,hp,hy,hg,?_,?_⟩
  · rw [hn']
    unfold cmd
    rw [hj]
    cases b
    · exact hold p w u h hh hn _
    exact (turnover w u h hh hn).1
  · rw [hl,hn']
    cases b <;>cases s <;>simp [hw,hu]
  · intro hb
    rw [hn',if_pos hb]
    exact ⟨hi,hc rfl hb,by simpa [a,mandatory,hb] using hk.trans hm,hv.trans hb⟩
  · intro hb
    have hu' := Bool.eq_false_of_not_eq_true hb
    rw [hn',if_neg hb]
    exact ⟨rfl,by simpa [a,mandatory,hu'] using hk.trans hm,fun h' => hb (hv.symm.trans h')⟩
end Lane

open Exchange in
theorem exchange (x : Desk .exchange n ε α τ) (s : Bool) (z : x.Ω) (hz : z ∈ x.strict b)
    {K C : ℕ} (hc : C ≤ K) :
    let e := xor s b
    let r := due K
    let B := reserve K
    let a := outcome .exchange (x.nominal b s z)
    a.installed = e ∧ a.service ∧ a.work ∧ a.apparatus ∧
    (∀ move, atGuard r B C e move ↔ move = e) ∧
    afterH (Exchange.high r B e) C r e = residual r B C e ∧ afterL (Exchange.low r e) r e = 0 ∧
    3*r+B = C + (if e then r else 0) + r + r + residual r B C e ∧
    (∀ j, 0.1 < margins (capacity K) (residual r B C e) j) := by
  intro e r B a
  obtain ⟨_,_,_,hd,hs,_,ha,hw,_⟩ := (x.strict_witness b s z hz).2.2.2.2.2.2.2.2
  obtain ⟨_,hH,hL,hE⟩ := funded (Exchange.limits K).2.1 (hc.trans (Exchange.limits K).1.le) e
  refine ⟨hd.2.2.2.2.1,hs,hw,ha,fun v => (all_guards hc e v).1,hH,hL,hE,fun j => ?_⟩
  exact (all_margins hc e j).1.trans_le (all_margins hc e j).2.1

theorem emergency {K pref rest work : ℕ} (h : pref+rest ≤ K) (u : ℕ)
    (hu : work+pref = (Sizing.tank K).W) :
    let B := Sizing.tank K
    let read := min B.W (work+u)
    let endWork := read-rest-B.a-B.b
    rest+B.a+B.b ≤ read ∧ (read=B.W ↔ pref ≤ u) ∧
    0.85 ≤ ((endWork:ℝ)+1)/(B.W+2) ∧
    (endWork+(rest+B.a+B.b) = read) ∧
    (∀ v, min B.W (endWork+v) = B.W ↔ B.W-read+rest+B.a+B.b ≤ v) := by
  intro B read endWork
  obtain ⟨he,hc,hm,_⟩ := Account.through_timeout h u hu
  change rest+B.a+B.b ≤ read at he
  have hp : read ≤ B.W := min_le_left _ _
  refine ⟨he,hc,hm,?_,?_⟩ <;> unfold endWork <;>omega

end RenewableSelfRevision.Recovery.Tape.Desk

