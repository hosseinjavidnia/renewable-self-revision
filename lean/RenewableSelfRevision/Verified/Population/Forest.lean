import RenewableSelfRevision.Verified.Population.Paths
import RenewableSelfRevision.Verified.Population.Marks
import RenewableSelfRevision.Verified.Population.Survival

/-! The two-type process. False follows the same individual. True is an
actual new individual, which starts uncharged. All seven local channels
remain in the process even though the lower event ignores some paths. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical

abbrev Person := Bool × State
def next (g : Bool) (s : State) (i : Channel) : Bool → Option Person
  | false => (destination s i).map (fun v => (g,v))
  | true => match i with
    | faithful => some (g,intact)
    | changed => some (!g,intact)
    | _ => none

def localBound (a : Rates) := a.u + a.r + a.b + a.d + (a.δ+a.ρ)

theorem rates_le (a : Rates) (s : State) : rate a s ≤ localBound a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := totals a
  unfold rate localBound
  cases s <;> linarith [a.hu,a.hb,a.hr,a.hd]

variable (f : Bool → Rates)

def cap := max (localBound (f false)) (localBound (f true))
theorem cap_ge (g : Bool) (s : State) : rate (f g) s ≤ cap f := by
  refine (rates_le _ _).trans ?_
  cases g
  · exact le_max_left _ _
  · exact le_max_right _ _

def forest : Model Person where
  rate := fun p => rate (f p.1) p.2
  ceiling := cap f
  next := fun p x b => (pick (f p.1) p.2 x).bind (fun i => next p.1 p.2 i b)
  positive := lt_of_lt_of_le (rate_pos _ _) (cap_ge f false intact)
  bounded := fun _ => ⟨rate_pos _ _,cap_ge f _ _⟩

theorem linear (z : Finset Node) (p : Node → Person) :
    (∑ i ∈ z, (forest f).rate (p i)) ≤ (z.card:ℝ) * cap f := by
  calc
    _ ≤ ∑ _ ∈ z,cap f := Finset.sum_le_sum fun _ _ => cap_ge _ _ _
    _ = _ := by simp

theorem birth_linear (z : Finset Node) (p : Node → Person) :
    (∑ i ∈ z, if (p i).2 = charged then (f (p i).1).b else 0) ≤
      (z.card:ℝ) * max (f false).b (f true).b := by
  let c := max (f false).b (f true).b
  have hh (g : Bool) : (f g).b ≤ c := by
    cases g
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply le_trans (b:=∑ _ ∈ z,c)
  · apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact hh _
    · exact (f false).hb.le.trans (hh false)
  · simp [c]

theorem branch_rule (g : Bool) (s : State) (i : Channel) (w : Tree)
    (hi : i ∈ active s) (h : (root w).2 ∈ band (f g) s i) (b : Bool) :
    (forest f).update (some (g,s)) w b = next g s i b := by
  simp only [Model.update,forest,picked _ _ hi h,Option.bind_some]

def D (a : Rates) := a.d+(a.δ+a.ρ)
def first (a : Rates) := a.u/(a.u+D a)
def second (a : Rates) := a.b/(a.b+D a)
theorem safe (a : Rates) : 0 < D a := add_pos a.hd (add_pos a.hδ a.hρ)

theorem charge (a : Rates) : band a intact uptake = Ioc 0 (first a) := by
  have h : before intact uptake = ∅ := by decide
  rw [band,start,stop,start,h,rate,(totals a).1]
  simp [RenewableSelfRevision.Parent.total,Rates.rates,first,D,add_assoc]

theorem copy (a : Rates) : band a charged faithful = Ioc 0 (second a*a.q) := by
  have h : before charged faithful = ∅ := by decide
  rw [band,start,stop,start,h,rate,(totals a).2.1]
  simp [RenewableSelfRevision.Parent.total,Rates.rates,second,D,add_assoc,mul_div_right_comm]

theorem change (a : Rates) : band a charged changed = Ioc (second a*a.q) (second a) := by
  have h : before charged changed = {faithful} := by decide
  rw [band,start,stop,start,h,rate,(totals a).2.1]
  simp [RenewableSelfRevision.Parent.total,Rates.rates,second,D,add_assoc,mul_div_right_comm]
  all_goals ring_nf

def clean (w : Tree) := ∀ i, 0 < (w i).2
theorem clean_sub {w : Tree} (h : clean w) (b : Bool) : clean (sub b w) :=
  fun i => h (b::i)

theorem step1 (g : Bool) {w : Tree} (h : clean w)
    (hw : w ∈ pass (first (f g))) :
    (forest f).update (some (g,intact)) w false = some (g,charged) :=
  branch_rule f g intact uptake w (by decide) (by rw [charge]; exact ⟨h [],hw⟩) false

theorem step2 (g : Bool) {w : Tree} (h : clean w)
    (hw : w ∈ pass (second (f g))) :
    (forest f).update (some (g,charged)) w false = some (g,intact) := by
  by_cases hx : (root w).2 ≤ second (f g)*(f g).q
  · exact branch_rule f g charged faithful w (by decide) (by rw [copy]; exact ⟨h [],hx⟩) false
  · exact branch_rule f g charged changed w (by decide) (by rw [change]; exact ⟨lt_of_not_ge hx,hw⟩) false

theorem step3 (g : Bool) {w : Tree} (h : clean w)
    (hw : w ∈ pass (second (f g)*(f g).q)) :
    (forest f).update (some (g,charged)) w true = some (g,intact) :=
  branch_rule f g charged faithful w (by decide) (by rw [copy]; exact ⟨h [],hw⟩) true

def event (g : Bool) := persist (first (f g)) (second (f g)) (f g).q

theorem witness (g : Bool) {w : Tree} (hc : clean w) (n : ℕ)
    (hw : w ∈ survive (first (f g)) (second (f g)) (f g).q n) :
    ∃ i : Node, i.length = n*2 ∧ (forest f).state (some (g,intact)) w i = some (g,intact) := by
  induction n generalizing w with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := hw
    have hh := step1 f g hc h₁
    have hc' := clean_sub hc false
    rcases h₂ with ⟨hx,hy⟩ | ⟨hx,_,hy⟩
    · obtain ⟨i,hi,h'⟩ := ih (clean_sub hc' false) hy
      exact ⟨false::false::i,by simp [hi,Nat.add_mul],
        by rw [Model.state,hh,Model.state,step2 f g hc' hx,h']⟩
    · obtain ⟨i,hi,h'⟩ := ih (clean_sub hc' true) hy
      exact ⟨false::true::i,by simp [hi,Nat.add_mul],
        by rw [Model.state,hh,Model.state,step3 f g hc' hx,h']⟩

theorem continuation (g : Bool) {w : Tree} (hc : clean w) (hw : w ∈ event f g) :
    (forest f).deep (some (g,intact)) w := by
  intro n
  obtain ⟨i,hi,h'⟩ := witness f g hc n (mem_iInter.mp hw n)
  exact ⟨i,by omega,by rw [h']; simp⟩

theorem lower (g : Bool) (hm : D (f g)*((f g).b+(f g).u+D (f g)) < (f g).q*(f g).u*(f g).b) :
    let a := f g
    let m := RenewableSelfRevision.HistoricalBasal.Hereditary.mean a.q a.u a.b (D a)
    0 < 1-1/m ∧ 1-1/m ≤ law.real (event f g) := by
  intro a m
  rw [show 1/m = D a*(a.b+a.u+D a)/(a.q*a.u*a.b) by rw [one_div]; exact inv_div _ _]
  exact uncharged a.hu a.hb (safe a) ⟨a.hq,a.hq'.le⟩ hm

end Population
