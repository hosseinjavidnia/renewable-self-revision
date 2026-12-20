import RenewableSelfRevision.HistoricalFieldForward.Charge

/-! The rational witnesses count every jump of a directed cycle despite
phase-dependent switching of the Gaussian drifts. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Recorder
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
open HistoricalFieldPaths
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (HistoricalFieldPaths.Memory (State I X ι))
local notation "M" => C.marks G
local notation "S" => Construction.sys C G b m c
local notation "L" => Switch.run (HistoricalFieldPaths.System.recorded (Construction.sys C G b m c))

def view (x : Memory E) (u : ℝ) := (Tape.read x (max u 0)).1
def ok (z : H) := z.2.1.1 = z.1.1 ∧ 0 ≤ z.1.1 ∧
  ∃ n, Counter.exactAt (view z.2) z.1.1 n
def N (z : H) := Counter.count (view z.2)
def A (z : H) := Charge.cost S z.2

theorem unchanged (x : H) (hx : ok x) {t : ℝ} (ht : x.1.1 ≤ t) :
    view ((L).advance x t).2 = view x.2 := by
  funext u
  change (Tape.read ((S).write x.1.2 x.1.1 t x.2) (max u 0)).1 = _
  by_cases hu : max u 0 < t
  · rw [Charge.earlier S _ _ hx.1 ht hu]
    by_cases h : max u 0 < x.1.1
    · rw [if_pos h];rfl
    rw [if_neg h]
    unfold view Tape.read
    rw [hx.1,if_neg h]
    rfl
  change (Tape.read ((S).write x.1.2 x.1.1 t x.2) (max u 0)).1 = _
  have he : ((S).write x.1.2 x.1.1 t x.2).1.1 = t := by simp [System.write,hx.1]
  unfold view Tape.read
  rw [he,hx.1,if_neg hu,if_neg (not_lt.mpr (ht.trans (le_of_not_gt hu)))]
  rfl

theorem moving (x : H) (hx : ok x) {t : ℝ} (ht : x.1.1 ≤ t) :
    ok ((L).advance x t) := by
  obtain ⟨n,hn⟩ := hx.2.2
  refine ⟨?_,hx.2.1.trans ht,n,?_⟩
  · change ((S).write x.1.2 x.1.1 t x.2).1.1 = t
    simp [System.write,hx.1]
  rw [unchanged C G b m c x hx ht]
  refine ⟨fun q hq => ?_,hn.2.1,fun k hk q hq => hn.2.2 k hk q (ht.trans hq)⟩
  change t ≤ (q:ℝ) at hq
  change view x.2 q = view x.2 t
  simp only [view,Tape.read,hx.1,max_eq_left (hx.2.1.trans ht),
    max_eq_left (hx.2.1.trans (ht.trans hq)),if_neg (not_lt.mpr ht),
    if_neg (not_lt.mpr (ht.trans hq))]

def update (z : H) : H :=
  (z.1,(z.2.1.1,C.go z.2.1.2.1,z.2.1.2.2),z.2.2)

theorem jump (hne : ∀ i, C.go i ≠ i) (x : H) (hx : ok x)
    {t : ℝ} (ht : x.1.1 < t) :
    ok (update C ((L).advance x t)) ∧ N (update C ((L).advance x t)) = N x + 1 := by
  obtain ⟨n,hn⟩ := hx.2.2
  let z := (L).advance x t
  let y := update C z
  have he : z.2.1.1 = t := (moving C G b m c x hx ht.le).1
  have h₀ := hx.2.1.trans_lt ht
  have hv : Counter.exactAt (view y.2) t (n+1) := by
    refine Counter.append hn ht ?_ ?_ ?_
    · intro u hu
      have hh := max_lt hu h₀
      refine Eq.trans ?_ (congrFun (unchanged C G b m c x hx ht.le) u)
      change view (update C z).2 u = view z.2 u
      simp only [view,Tape.read,update,he,if_pos hh]
    · intro u hu
      simp only [view,Tape.read,y,update,he,max_eq_left h₀.le,max_eq_left (h₀.le.trans hu),
        if_neg (not_lt.mpr hu),lt_self_iff_false,if_false]
    · simp only [view,Tape.read,y,update,he,hx.1,max_eq_left h₀.le,max_eq_left hx.2.1,
        lt_self_iff_false,if_false]
      exact hne _
  refine ⟨⟨he,h₀.le,n+1,hv⟩,?_⟩
  change Counter.count (view y.2) = Counter.count (view x.2)+1
  rw [Counter.value hv,Counter.value hn,Nat.cast_succ]

end Recorder

end RenewableSelfRevision.HistoricalFieldForward
