import RenewableSelfRevision.ReturnTime.Drift
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*}

abbrev Mass (S : Type*) := S → ℝ≥0∞
abbrev Rows (S : Type*) := S → S → ℝ≥0∞
def dot (u v : Mass S) := ∑' i, u i * v i
def act (K : Rows S) (v : Mass S) (i : S) := dot (K i) v
def send (p : Mass S) (K : Rows S) (j : S) := ∑' i, p i * K i j

structure Chain (S : Type*) where
  K : Rows S
  rows : ∀ i, ∑' j, K i j = 1
  links : ∀ i j, Relation.ReflTransGen (fun x y => 0 < K x y) i j

theorem flip (K : Rows S) (p v : Mass S) :
    dot (send p K) v = dot p (act K v) := by
  simp only [dot,send,act,←ENNReal.tsum_mul_right,←ENNReal.tsum_mul_left,mul_assoc]
  rw [ENNReal.tsum_comm]

theorem act_mono (K : Rows S) {p q : Mass S} (h : p ≤ q) :
    act K p ≤ act K q := fun _ =>
  ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (h j)

theorem dot_mono (p : Mass S) {f g : Mass S} (h : f ≤ g) : dot p f ≤ dot p g :=
  ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (h j)

theorem send_mono (K : Rows S) {p q : Mass S} (h : p ≤ q) :
    send p K ≤ send q K := fun _ =>
  ENNReal.tsum_le_tsum fun i => mul_le_mul' (h i) le_rfl

theorem act_add (K : Rows S) (p q : Mass S) :
    act K (p+q) = act K p + act K q := by
  ext i
  simp [act,dot,mul_add,ENNReal.tsum_add]

theorem act_mul (K : Rows S) (p : Mass S) (a : ℝ≥0∞) (i : S) :
    act K (fun j => a*p j) i = a * act K p i := by
  simp only [act,dot,←ENNReal.tsum_mul_left]
  exact tsum_congr fun j => mul_left_comm .. 

namespace Chain
variable (P : Chain S) (o : S)

theorem one (x : S) : act P.K 1 x = 1 := by simp [act,dot,P.rows]

theorem small (x y : S) : P.K x y ≤ 1 :=
  (ENNReal.le_tsum (f:=P.K x) y).trans_eq (P.rows x)

def avoid : ℕ → Mass S
  | 0 => 1
  | n+1 => fun x => if x=o then 0 else act P.K (avoid n) x

theorem monotone_avoid : Antitone (P.avoid o) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    intro i
    simp [avoid,P.one];split <;>simp
  | succ n ih =>
    intro i
    rw [avoid]
    conv_rhs => rw [avoid]
    dsimp only
    split_ifs
    · exact le_rfl
    exact act_mono _ ih i

theorem unit (n : ℕ) (i : S) : P.avoid o n i ≤ 1 :=
  P.monotone_avoid o (Nat.zero_le n) i

theorem chance (i : S) : ∃ n, P.avoid o n i < 1 := by
  induction P.links i o using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1,by simp [avoid]⟩
  | @head x y h _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    rw [avoid]
    dsimp only
    split_ifs
    · exact zero_lt_one
    have hu := act_mono P.K (show P.avoid o n ≤ 1 from P.unit o n) x
    rw [P.one] at hu
    refine lt_of_lt_of_eq ?_ (P.one x)
    exact ENNReal.tsum_lt_tsum (i:=y) (ne_of_lt (hu.trans_lt ENNReal.one_lt_top))
      (fun z => mul_le_mul' le_rfl (P.unit o n z))
      ((ENNReal.mul_lt_mul_left h.ne' ((P.small x y).trans_lt ENNReal.one_lt_top).ne).mpr hn)

end Chain
end RenewableSelfRevision.ReturnTime
