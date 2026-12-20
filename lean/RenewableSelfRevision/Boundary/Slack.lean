import RenewableSelfRevision.Boundary.Pair
import Mathlib.Tactic.NormNum

/-! A hidden fair bit must be matched. Each drive has a different
constant receipt, neither carrying that bit. The pointwise relaxation
can match both hidden bits at every pair. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Slack
open Finset
open scoped Classical

def uniform : Mass Bool := ⟨fun _ => 1/2,by intro; norm_num,by norm_num⟩
def point (x : Bool) : Mass Bool :=
  ⟨fun i => if i = x then 1 else 0,fun _ => by dsimp; split <;> simp,by simp⟩
def menu (_ : Bool) : Menu Bool := ⟨univ,univ_nonempty⟩
def world (drive : Bool) : Prefix Bool Bool Bool where
  read _ := drive
  segment x a := point (decide (x=a))
  terminal x := if x then 1 else 0

def payoff (x y : Bool) := ((world true).terminal x + (world false).terminal y)/2

theorem physical (π : ℕ → Bool → Bool) (drive : Bool) :
    uniform.avg ((world drive).play π 1) = 1/2 := by
  cases hd : π 0 drive <;> norm_num [uniform,Mass.avg,Prefix.play,world,point,hd]

theorem relaxed (x y : Bool) :
    1 ≤ (family (world true) (world false)).bound menu payoff 1 x y := by
  rw [Family.bound]
  refine le_trans ?_ ((actions menu ((world true).read x) ((world false).read y)).available
    ((family (world true) (world false)).rate payoff x y) (a:=(x,y))
    (by simp [actions,menu,world]))
  refine Mass.lower ((family (world true) (world false)).exists_plan _ _ _ _) ?_
  intro g hg
  have hh := (family (world true) (world false)).marginals x y x y hg
  unfold payoff
  rw [Mass.preserve hh]
  norm_num [world,point,Mass.avg]

theorem strict (π : ℕ → Bool → Bool) :
    (uniform.avg ((world true).play π 1) + uniform.avg ((world false).play π 1))/2 <
      Mass.minimum (uniform.plans uniform)
        ((family (world true) (world false)).bound menu payoff 1) := by
  rw [physical,physical]
  refine lt_of_lt_of_le (b:=1) (by norm_num) (Mass.lower ⟨_,Mass.product _ _⟩ ?_)
  intro γ hγ
  have he := Mass.monotone hγ (V:=fun _ _ => ((1:ℝ)+1)/2) (fun x y =>
    (by norm_num : ((1:ℝ)+1)/2 ≤ 1).trans (relaxed x y))
  rw [Mass.preserve hγ (fun _ => 1) (fun _ => 1)] at he
  simpa [Mass.avg,uniform] using he

end RenewableSelfRevision.Boundary.Slack
