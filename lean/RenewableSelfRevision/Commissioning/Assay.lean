import RenewableSelfRevision.Commissioning.Physical
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset MeasureTheory RenewableSelfRevision.Predictor RenewableSelfRevision.Commit RenewableSelfRevision.Learning
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation RenewableSelfRevision.Latches
open RenewableSelfRevision.JointLearning
open scoped Classical

variable {ε α τ : ℝ} {n : ℕ}

namespace Catalyst
variable {B : Tank} {d g t : ℝ}

theorem experiment (B : Tank) {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (ht : 0 ≤ t) (u v : ℝ) (i : Fin 4) :
    ∃ X : Device, X.value = baseline (B.model r k 1 d g u v) i t := by
  obtain ⟨hl,hs,hv⟩ := Commit.observation B hr hk zero_le_one hd hg ht u v i
  exact ⟨⟨B.State,inferInstance,_,B.values i,hl,hs⟩,hv⟩

theorem measure (D : Desk .catalyst n ε α τ) (s : Bool)
    (R : Bool → D.Ω → Outcome.Path n)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (ht : t ∈ Ioo (0:ℝ) (1/2)) (B : Tank)
    (z : Axis.Cell) :
    ∃ A : Arm, targets A (table B d (posterior D s R) g t s z) ∧
        A.pulse.value = D.denominator s R true/2 := by
  rcases z with ⟨_|⟨j,w⟩,i⟩
  · obtain ⟨X,hx⟩ := experiment B (by norm_num : (0:ℝ) ≤ 50) (by norm_num : (0:ℝ) ≤ 4+1)
      hd hg ht.1.le 0 0 i
    obtain ⟨Y,hy⟩ := experiment B (by norm_num : (0:ℝ) ≤ 50) (by norm_num : (0:ℝ) ≤ 4+ -1)
      hd hg ht.1.le 0 0 i
    simp only [table,mixedBase,←hx,←hy]
    exact post D s R X Y
  let x := if w then t else -t
  have hh : |x| < 1/2 := by unfold x;split <;>simp only [abs_neg,abs_of_pos ht.1] <;>exact ht.2
  have ha : |a j| ≤ 1 := by cases j <;>norm_num [a]
  have hb : |b s j| ≤ 1 := by cases j <;>norm_num [b,unit]
  have hu : |x*a j| < 1/2 := by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans_lt hh
  have hv : |x*b s j| < 1/2 := by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans_lt hh
  have hr : 0 ≤ 50+x*a j := by linarith [(abs_lt.mp hu).1]
  obtain ⟨X,hx⟩ := experiment B hr (by linarith [(abs_lt.mp hv).1] : 0 ≤ 4+1+x*b s j)
    hd hg ht.1.le (a j) (b s j) i
  obtain ⟨Y,hy⟩ := experiment B hr (by linarith [(abs_lt.mp hv).2] : 0 ≤ 4+ -1+x* -b s j)
    hd hg ht.1.le (a j) (-b s j) i
  have he := post D s R X Y
  rw [hx,hy] at he
  exact he
end Catalyst

def liveMark {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : Device where
  S := Bool
  outcomes := inferInstance
  p := weight p
  v z := if z then v else -1
  ok := (Trial.flip p hp).ok
  signed z := by cases z <;>simp [abs_of_nonneg hv.1,hv.2]

theorem live_value {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (liveMark hp hv).value = -1+p*(1+v) := by
  simp [liveMark,Device.value,expectation,weight]
  ring

namespace Routing
variable {m T : ℝ}

theorem axis_mem (hm : 0 < m) (ht : 0 ≤ T) (s b j : Bool) (x : ℝ) :
    axis m T s b j x ∈ Icc (0:ℝ) 1 := by
  have hr (z : ℝ) : R m T z ∈ Ioo (0:ℝ) 1 :=
    Exchange.factor_mem (by positivity) ht (by norm_num) (by norm_num)
  have hp (z : ℝ) : routing z ∈ Icc (0:ℝ) 1 := by
    unfold routing
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-z * Real.log 19)])⟩
  have hq : Q b ∈ Icc (0:ℝ) 1 := by cases b <;>norm_num [Q]
  have hu {z v : ℝ} (h : v ∈ Icc (0:ℝ) 1) : R m T z*v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hr z).1.le h.1,mul_le_one₀ (hr z).2.le h.1 h.2⟩
  unfold axis
  split
  · exact hu (hp _)
  exact hu hq

theorem measure (D : Desk .exchange n ε α τ) (s : Bool)
    (Z : Bool → D.Ω → Outcome.Path n) {K C : ℕ}
    (hm : 0 < m) (ht : 0 ≤ T) (hc : C ≤ K) (h : ℝ) (z : Axis.Cell) :
    ∃ A : Arm, targets A (table m T s (posterior D s Z) h (endValue K C s) z) ∧
        A.pulse.value = D.denominator s Z true/2 := by
  have hp (j i x) : ∃ A : Arm, targets A (settings m T s (posterior D s Z)
      (endValue K C s) j i x) ∧ A.pulse.value = D.denominator s Z true/2 := by
    let H (b) := liveMark (axis_mem hm ht s b j x) (Ioc_subset_Icc_self (alive hc s b i))
    have hh := post D s Z (H false) (H true)
    unfold H at hh
    rw [live_value,live_value] at hh
    exact hh
  rcases z with ⟨_|⟨j,w⟩,i⟩
  · exact hp false i 0
  exact hp j i (if w then h else -h)
end Routing
end RenewableSelfRevision.Commissioning
