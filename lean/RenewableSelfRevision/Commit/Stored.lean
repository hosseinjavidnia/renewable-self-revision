import RenewableSelfRevision.Commit.Cells
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}

def measured (e : ℝ) (w j k : Four) :=
  e < gradient w j ∧ gradient w k < -e ∧ gradient w j < -gradient w k

theorem signs {h r e u : ℝ} {x : Cell → ℝ} (he : 0 < e) (hu : u ∈ Icc m 1)
    (ht : tested B d m t e) (hx : intervals B d t h r e x) :
    let w := wgt B d u (lower x r)
    let j := differ x h false
    let k := differ x h true
    weights_ok w u ∧ measured e w j k ∧
      |gradient w j - gradient w (one B d t)| ≤ e ∧
      |gradient w k - gradient w (two B d t)| ≤ e := by
  intro w j k
  obtain ⟨hw,h1,h2⟩ := ht u hu _ hx.1
  have hh (i : Bool) : |gradient w (differ x h i)-gradient w (actual B d t i)| ≤ e := by
    refine (weighted_error w _ _ (fun _ => e) hw.1 (hx.2 i)).trans ?_
    rw [←Finset.sum_mul,show ∑ i,w i = u from hw.2.1]
    exact mul_le_of_le_one_left he.le hu.2
  have ha : |gradient w j-gradient w (one B d t)| ≤ e := hh false
  have hb : |gradient w k-gradient w (two B d t)| ≤ e := hh true
  refine ⟨hw,?_,ha,hb⟩
  rw [abs_le] at ha hb
  exact ⟨by linarith [ha.1],by linarith [hb.2],by linarith [ha.2,hb.2]⟩

def step (z : ℝ) (w k : Four) := z / (-gradient w k)

theorem write {e z : ℝ} {w j k : Four} (he : 0 < e) (hz : z ∈ Ioc (0:ℝ) 1)
    (hm : measured e w j k) :
    let x := pair 50 5
    let α := step z w k
    let y := (-α) • rateRow w j k
    0 < α ∧ (x+y) false ∈ Ioo (49:ℝ) 50 ∧
    x+P y = pair 50 (5+z) ∧ fraction A P (rateRow w j k) ∈ Ioo (1/2:ℝ) 1 ∧
    ∀ C h t, behaviour C h t (x+P y) = behaviour C h t x := by
  intro x α y
  obtain ⟨ha,hb,hc⟩ := hm
  have hj : 0 < gradient w j := he.trans ha
  have hk : 0 < -gradient w k := by linarith
  have hz' := hz.1
  have hα : 0 < α := div_pos hz' hk
  have hα' : α*(-gradient w k) = z := div_mul_cancel₀ _ hk.ne'
  have hy : y true = z := by
    change -α*gradient w k = z
    linarith
  have h1 := mul_pos hα hj
  have h2 := mul_lt_mul_of_pos_left hc hα
  have hl := comparator w 0 j k x x x α hα hj (by linarith)
  refine ⟨hα,?_,?_,?_,?_⟩
  · change 49 < 50 + -α*gradient w j ∧ 50 + -α*gradient w j < 50
    constructor <;>linarith [hz.2]
  · ext i;cases i <;>simp [x,hy]
  · refine ⟨?_,hl.2.2.2.2.2.2.2.2⟩
    rw [hl.2.2.2.2.2.2.1,lt_div_iff₀ (by positivity)]
    nlinarith [sq_lt_sq' (show -(-gradient w k) < gradient w j by linarith) hc]
  · intro C h t; simp [behaviour]

end Axis
end RenewableSelfRevision.Commit
