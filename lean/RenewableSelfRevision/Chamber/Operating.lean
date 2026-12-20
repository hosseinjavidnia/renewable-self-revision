import RenewableSelfRevision.Chamber.Concrete

/-! Conditional on the specified one-tick-per-reaction branch of a
dominating clock, each physical choice costs its actual debit. The timer
instruction has a dedicated duration with no clock tick on this branch. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace TestRun
open Predictor Real

def factor (r : Rates Bool Unit) (a t : ℝ) (s : Entry) :=
  match s.e with
  | .reaction l => poisson (a*t) 1 *
      chances a (hazard bounds price mix r (action s.e) s.src) (some l)
  | .instruction .. => poisson (a*t) 0

def weight (r : Rates Bool Unit) (a t : ℝ) (w : List Entry) :=
  (w.map (factor r a t)).prod

variable {a t : ℝ} {x y : Z} {w : List Entry} {r : Rates Bool Unit}

theorem factor_pos (ha : 0 < a) (ht : 0 < t) (s : Entry)
    (h : Enabled bounds price s) (hr : rated r s) : 0 < factor r a t s := by
  obtain ⟨z,c,e⟩ := s
  cases e with
  | instruction =>
    change 0 < poisson (a*t) 0
    unfold poisson
    positivity
  | reaction l =>
    change 0 < rate mix r (action (.reaction l)) c l at hr
    simp only [factor,chances,enabled_rate _ _ _ _ h]
    apply mul_pos _ (div_pos hr ha)
    unfold poisson
    positivity

theorem weight_pos (ha : 0 < a) (ht : 0 < t) (h : runs r x w y) :
    0 < weight r a t w := by
  have hp (s) (hs : s ∈ w) := factor_pos ha ht _ (h.1.each _ hs) (h.2 _ hs)
  clear h
  induction w with
  | nil => exact one_pos
  | cons s l ih =>
    rw [List.forall_mem_cons] at hp
    exact mul_pos hp.1 (ih hp.2)

theorem weight_append (r : Rates Bool Unit) (a t : ℝ) (l k : List Entry) :
    weight r a t (l++k) = weight r a t l * weight r a t k := by
  simp [weight]

theorem rates_change (c e : Bool) {b g : ℝ} (hb : 0 < b) :
    runs (clocks e b g) (readySet c) (change c) (moved (!c) 2 0) := by
  refine ⟨(before_paid c).append (fixed_paid c),?_⟩
  cases c <;> cases e <;>
    norm_num [change,before,move,fixDuty,rated,rate,action,mix,clocks,catalytic,hb]

theorem rates_complete (c e : Bool) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) :
    runs (clocks e b g) (readySet c) (complete c) (target (!c)) := by
  have hh := rates_change c e (g:=g) hb
  refine ⟨hh.1.append (restored_paid _),?_⟩
  rw [complete,List.forall_mem_append]
  exact ⟨hh.2,by simpa [rebuild,rated,rate,action,clocks] using hg⟩

theorem rates_cycle (c e : Bool) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) :
    runs (clocks e b g) (readySet c) (cycle c) (readySet (!c)) := by
  refine ⟨all_paid c,?_⟩
  rw [cycle,List.forall_mem_append]
  exact ⟨(rates_complete c e hb hg).2,by simp [recover,rated,rate,action,clocks]⟩

theorem insufficient (c e : Bool) (b g : ℝ) :
    (target c).kit = true ∧ (target c).trial = 0 ∧ (target c).work = 0 ∧
    Live bounds (target c) ∧ ¬ canStage bounds price mix (clocks e b g) (target c) := by
  have hx : Bounded bounds (target c) := by simp [Bounded,target,cell,bounds]
  have hl : Live bounds (target c) := by simp [Live,target,cell,bounds]
  refine ⟨rfl,?_,rfl,hl,?_⟩
  · funext i v; simp [target,cell]
  rw [stage_iff (c:=c) hx hl rfl]
  simp [price,target,cell]

theorem enough (c e : Bool) {b g : ℝ} (hb : 0 < b) :
    canStage bounds price mix (clocks e b g) (readySet c) := by
  have hx : Bounded bounds (readySet c) := by simp [Bounded,readySet,cell,bounds]
  have hl : Live bounds (readySet c) := by simp [Live,readySet,cell,bounds]
  rw [stage_iff (c:=c) hx hl rfl]
  exact ⟨rfl,rfl,by exact Nat.le_of_sub_eq_zero rfl,!c,by simpa [clocks,mix] using hb⟩

end TestRun
end RenewableSelfRevision.Chamber
