import RenewableSelfRevision.Founding.Offer
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} {d : Desk i n ε α τ}
namespace Screen
variable (Y : d.Screen)
open RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity RenewableSelfRevision.Formation.Supply
variable {b u : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower)

open Finset
theorem exact_step (B reserve r : ℝ) (fresh : Bool) (V : Unit → ℝ → ℝ → ℝ)
    (x : d.Cache) (k z : ℝ) (act : Bool) :
    Y.assess b u hb hu hc B reserve r fresh (fun _ => V ()) x k z act =
    (Y.balancedLaw hb hu hc).continuation Y.signalBlock turn B reserve r fresh V () k z act := by
  simp only [assess,continuation,Fintype.sum_prod_type,Supply.pays]
  refine sum_congr rfl fun f _ => sum_congr rfl fun y _ => ?_
  by_cases hk : reserve ≤ k - flag (act && f)
  · simp only [if_pos hk]
    rw [Y.powered_sum hb hu hc x act f y (fun e => V () (min B (k - flag (act && f)+flag y))
       (z+(placed fresh y e-r)))]
    refine sum_congr rfl fun e _ => ?_
    have he : placed fresh y (act && f && e)-r = mark turn r fresh () act (f,y,e) := by
      cases act <;> cases f <;> cases y <;> cases fresh <;> cases e <;>
        simp [placed,Supply.mark,Supply.event,flag,turn]
    rw [he];rfl
  simp [hk]

def operate (b u : ℝ) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower)
    (B reserve r : ℝ) (fresh free : Bool) (test : ℝ → Prop) :
    ℕ → d.Cache → ℝ → ℝ → ℝ
  | 0, _, _, z => if test z then 1 else 0
  | m+1,x,k,z =>
    let f := Y.assess b u hb hu hc B reserve r fresh
      (operate b u hb hu hc B reserve r fresh free test m) x k z
    let greedy := f (decide (1 ≤ k))
    if free then max greedy (f false) else greedy

theorem finite_law (B reserve r : ℝ) (fresh free : Bool) (test : ℝ → Prop) (m : ℕ) :
    Y.operate b u hb hu hc B reserve r fresh free test m =
    fun _ => (Y.balancedLaw hb hu hc).play Y.signalBlock turn B reserve r fresh free test m () := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x k z
    rw [operate,play,ih]
    simp only [exact_step]

def measured (b u : ℝ) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower)
    (ν : d.Cache → ℝ) (reserve : ℝ) (fresh free two : Bool) : Entry.Experiment :=
  let a := Y.balancedLaw hb hu hc
  let r := (if fresh then a.d^2 else a.d)*Y.frequency
  fun B δ m => ∑ x, ν x * Y.operate b u hb hu hc B reserve r fresh free
    (fun z => width two z ≤ m*δ) m x 1 0

theorem meter (ν : d.Cache → ℝ) (reserve : ℝ) (fresh free two : Bool) :
    let a := Y.balancedLaw hb hu hc
    Y.measured b u hb hu hc ν reserve fresh free two =
      fun B δ m => (∑ x, ν x) * a.observed Y.signalBlock () turn () reserve fresh free
        (width two) B δ m := by
  intro a
  have he : a.rate Y.signalBlock.eigen.law () turn fresh =
      (if fresh then a.d^2 else a.d)*Y.frequency := by
    rw [Supply.rate,Y.numeric_moments.1]
    cases fresh <;>simp [sq]
  funext B δ m
  rw [measured,observed,he]
  simp only [finite_law,←sum_mul,a]

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk

