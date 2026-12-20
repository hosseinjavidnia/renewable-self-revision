import RenewableSelfRevision.Commit.Together
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

def weightsOf (R : Design) (y : Board) : Four := fun i =>
  Axis.multiplier R.active y.j R.r (1-Trial.estimate y.u R.risk hold) i
def columns (R : Design) (y : Board) (j : Bool) : Four :=
  fun i => Axis.slope R.h y.j j i
def gains (R : Design) (y : Board) : Bool → ℚ :=
  Axis.digital R.active y.j R.h R.r (1-Trial.estimate y.u R.risk hold)
def proposal (R : Design) (y : Board) :=
  let α := R.z / (-gains R y true)
  (-α * gains R y false,-α * gains R y true)
def lift (q : ℚ × ℚ) := pair q.1 q.2
def stored (R : Design) (y : Board) :=
  loss (weightsOf R y) (fun i => (y.j (none,i):ℝ))
    (columns R y false) (columns R y true) (pair 50 5) 0

theorem decoded (R : Design) (y : Board) (b : Bool) :
    (gains R y b:ℝ) = gradient (weightsOf R y) (columns R y b) := by
  simp [weightsOf,columns,gains,Axis.digital,gradient]

theorem strict_gain (h : ready R y) (he : 0 < R.e) (hz : R.z ∈ Ioc (0:ℚ) 1) :
    let x := pair 50 5
    let a := lift (proposal R y)
    let d := lift (control R y)
    let F := stored R y
    a false < 0 ∧ ‖a‖ < 2 ∧ P a = d ∧ d = pair 0 R.z ∧
    0 < F x-F (x+a) ∧ 0 < F x-F (x+d) ∧
    (F x-F (x+d))/(F x-F (x+a)) ∈ Ioo (1/2:ℝ) 1 ∧
    ∀ C H t, behaviour C H t (x+d) = behaviour C H t x := by
  intro x a d F
  let w := weightsOf R y
  let j := columns R y false
  let k := columns R y true
  let α := Axis.step R.z w k
  let g := rateRow w j k
  have hh : R.e < gains R y false ∧ gains R y true < -R.e ∧
      gains R y false < -gains R y true := h.2
  have he' : (0:ℝ) < R.e := by exact_mod_cast he
  have hz' : (R.z:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩
  have hm : Axis.measured R.e w j k := by
    change (R.e:ℝ) < gradient (weightsOf R y) (columns R y false) ∧
      gradient (weightsOf R y) (columns R y true) < -R.e ∧
      gradient (weightsOf R y) (columns R y false) < -gradient (weightsOf R y) (columns R y true)
    simp only [←decoded]
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2.1,by exact_mod_cast hh.2.2⟩
  have ha : a = (-α) • g := by
    ext i
    cases i <;>simp [a,lift,proposal,α,Axis.step,g,rateRow,decoded,w,j,k]
  have hd : P a = d := by
    ext i
    cases i <;>simp [a,d,proposal,control,lift,Axis.output,gains]
  obtain ⟨hα,hx,hx',hf,hb⟩ := Axis.write he' hz' hm
  have hj := he'.trans hm.1
  have hk : gradient w k < 0 := hm.2.1.trans (neg_neg_of_pos he')
  obtain ⟨_,hc,_,h₁,h₂,h₃,_⟩ := comparator w (fun i => (y.j (none,i):ℝ)) j k x 0 x α
    hα hj hk.ne
  have hd' : d = pair 0 R.z := by
    rw [←hd,ha]
    apply add_left_cancel (a:=x)
    rw [show x+P ((-α) • g) = pair 50 (5+R.z) from hx']
    ext i;cases i <;>simp [x]
  have hl : -1 < a false := by
    have hh' : 49 < 50 + a false := by rw [ha];exact hx.1
    linarith
  have ht : a true = R.z := by
    have : d true = R.z := by rw [hd'];rfl
    rw [←hd] at this
    exact this
  have h₀ : a false < 0 := ha.symm ▸ hc
  refine ⟨h₀,?_,hd,hd',?_,?_,?_,?_⟩
  · have hb' : (a false)^2 < 1^2 := sq_lt_sq' hl (by linarith)
    nlinarith [energy a,show a true ≤ 1 by rw [ht];exact hz'.2,
      show 0 < a true by rw [ht];exact hz'.1]
  · rw [ha]
    exact lt_of_lt_of_eq (mul_pos hα (add_pos (sq_pos_of_pos hj) (sq_pos_of_ne_zero hk.ne))) h₁.symm
  · rw [←hd,ha]
    exact lt_of_lt_of_eq (mul_pos hα (sq_pos_of_ne_zero hk.ne)) h₂.symm
  · rw [←hd,ha];exact h₃.symm ▸ hf
  rw [←hd,ha]
  exact hb

end Integrated
end RenewableSelfRevision.Commit
