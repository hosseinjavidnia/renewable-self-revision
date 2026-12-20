import RenewableSelfRevision.Stroke.Finite

/-! The two recorded signs are reserve debit and replacement.
A failed attempt at a forbidden debit loses the entire path mass. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
abbrev Coupling := Set.Icc (0:ℝ) 1
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)

def sign (x : Bool) : ℝ := if x then 1 else -1
def joint (a : Bool × Bool) : ℝ := (1 + ρ.val*sign a.1*sign a.2)/4

theorem joint_nn : 0 ≤ joint ρ a := by
  obtain ⟨i,j⟩ := a
  cases i <;> cases j <;> norm_num [joint,sign] <;> linarith [ρ.property.1,ρ.property.2]

theorem joint_pos (b : Bool) : 0 < joint ρ (b,b) := by
  cases b <;> norm_num [joint,sign] <;> linarith [ρ.property.1]

def draw (g : Bool × Bool → ℝ) : ℝ := ∑ x, joint ρ x * g x

theorem moments :
    draw ρ (fun _ => 1) = 1 ∧ draw ρ (fun x => sign x.1) = 0 ∧
    draw ρ (fun x => sign x.2) = 0 ∧ draw ρ (fun x => (sign x.1)^2) = 1 ∧
    draw ρ (fun x => (sign x.2)^2) = 1 ∧ draw ρ (fun x => sign x.1*sign x.2) = ρ.val := by
  simp [draw,Fintype.sum_prod_type,joint,sign]
  constructor <;> first | ring1 | (repeat' first | constructor | ring1)

def advance (b : Bool) : Fin (B+1) :=
  if b then ⟨min B (i.val+1),by omega⟩ else ⟨i.val-1,by omega⟩

def allowed (b : Bool) : Prop := b = true → i.val < B

def chance : ℝ := if allowed i a.1 then joint ρ a else 0

def step (i j : Fin (B+1)) : Prop := ∃ x : Bool × Bool,
  0 < chance ρ i x ∧ advance i x.1 = j

theorem reach (i j : Fin (B+1)) : Relation.ReflTransGen (step ρ) i j := by
  by_cases h : i = j
  · subst j; exact .refl
  rcases lt_or_gt_of_ne h with h|h
  · let k : Fin (B+1) := ⟨i.val+1,by omega⟩
    have hu : step ρ i k := by
      refine ⟨(true,true),?_,?_⟩
      · rw [chance,if_pos (show allowed i true from fun _ => by omega)]
        exact joint_pos ρ true
      · ext; simp [advance,k]; omega
    exact .head hu (reach k j)
  · let k : Fin (B+1) := ⟨i.val-1,by omega⟩
    have hu : step ρ i k := by
      refine ⟨(false,false),?_,rfl⟩
      rw [chance,if_pos (by simp [allowed])]
      exact joint_pos ρ false
    exact .head hu (reach k j)
termination_by (j.val-i.val)+(i.val-j.val)
decreasing_by all_goals omega

def device (B : ℕ) : Block (Fin (B+1)) (Bool × Bool) where
  dest i x := advance i x.1
  p := chance ρ
  nn i x := by unfold chance; split; exact joint_nn ρ x; exact le_rfl
  live i := by
    refine ⟨(false,false),?_⟩
    rw [chance,if_pos (by simp [allowed])]
    exact joint_pos ρ false
  reach := reach ρ

def mark (_ : Fin (B+1)) (x : Bool × Bool) := sign x.2

def right (s : ℝ) := (cosh s+ρ.val*sinh s)/2
def left (s : ℝ) := (cosh s-ρ.val*sinh s)/2

theorem op_device (x : Fin (B+1) → ℝ) :
    ((device ρ B).tilt mark s).op x i =
    (if i.val < B then right ρ s*x (advance i true) else 0) +
      left ρ s*x (advance i false) := by
  rw [op_apply]
  by_cases h : i.val < B <;>
    simp [tilt,device,Fintype.sum_prod_type,mark,sign,chance,joint,allowed,h,
      right,left,cosh_eq,sinh_eq] <;> ring

end RenewableSelfRevision.Stroke
