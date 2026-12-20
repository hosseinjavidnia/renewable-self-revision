import RenewableSelfRevision.Hardware.Pocket
import RenewableSelfRevision.Hardware.Traversal

open Set Real Filter Topology RenewableSelfRevision.Supply
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

/-- Wet initialization followed by n opportunities on the unchanged locks.
m is the fixed but hidden mounting. The powered flag is public and fixed
before even the first sign. -/
def experiment (m poweredFlag : Bool) (H γ g s h l p₀ p u q : ℝ) (n : ℕ) :=
  H * ∑ r : Bool, ∑ e : Bool, ∑ z : Bool,
    1/4*bern p₀ z*stroke h l r e *
    startup γ (runs (direct g h l) u
      (if poweredFlag then g*s*powered h l p m r (torque m e z)
       else direct g h l) q n)

theorem mixture_eq (m mode : Bool) (H γ g s h l p₀ p u q : ℝ) (n : ℕ) :
    let b := direct g h l
    experiment m mode H γ g s h l p₀ p u q n =
      mixture H (aligned h l p₀) (inverted h l p₀) γ b u
        (if mode then test g s h l p else b)
        (if mode then test g s h l (1-p) else b) q n := by
  intro b
  unfold experiment mixture
  simp_rw [powered_eq]
  cases m <;> simp [b,bern,stroke,torque,imprint,times,aligned,inverted] <;> exact Or.inl (by ring)

def benefit (g s h l p₀ p : ℝ) :=
  aligned h l p₀*(test g s h l p-direct g h l) +
    inverted h l p₀*(test g s h l (1-p)-direct g h l)

theorem startup_gain (m : Bool) (H γ g s h l p₀ p u q : ℝ) :
    experiment m true H γ g s h l p₀ p u q 1 -
    experiment m false H γ g s h l p₀ p u q 1 = H*u*γ*benefit g s h l p₀ p := by
  simp only [mixture_eq,if_true,Bool.false_eq_true,if_false]
  exact (wet_average _ _ _ _ _ _ _ _ _ 1).2.2

theorem numbers :
    bias (log 19 / 2) = 0.95 ∧ 1-exp (-(log 2)) = 0.5 ∧
    1-exp (-(-log 0.4)) = 0.6 ∧
    direct 0.96 0.96 0.04 = 0.48 ∧ test 0.96 0.95 0.96 0.04 0.95 = 0.833568 ∧
    test 0.96 0.95 0.96 0.04 (1-0.95) = 0.078432 ∧
    aligned 0.96 0.04 0.95 = 0.457 ∧ inverted 0.96 0.04 0.95 = 0.043 ∧
    0.14 < benefit 0.96 0.95 0.96 0.04 0.95 0.95 := by
  rw [bias,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  norm_num [exp_neg,exp_log,direct,test,aligned,inverted,benefit]

theorem unconditional {H γ offOn offBlind : ℝ} (m : Bool)
    (hH : 0.97 < H) (hγ : 0.95 < γ) (ho : 0 ≤ offOn) (hf : offBlind ≤ 1-H) :
    0 < (0.97:ℝ)*0.5*0.95*0.14-0.03 ∧
    0.97*0.5*0.95*0.14-0.03 <
      (experiment m true H γ 0.96 0.95 0.96 0.04 0.95 0.95 0.5 0.6 1 + offOn) -
      (experiment m false H γ 0.96 0.95 0.96 0.04 0.95 0.95 0.5 0.6 1 + offBlind) := by
  have hh : 0 < H := by linarith
  have hg : 0 < γ := by linarith
  have he : (0.97:ℝ)*0.5*0.95*0.14 <
      H*0.5*γ*benefit 0.96 0.95 0.96 0.04 0.95 0.95 := by
    gcongr
    exact numbers.2.2.2.2.2.2.2.2
  rw [←startup_gain m _ _ _ _ _ _ _ _ _ 0.6] at he
  constructor <;> linarith

theorem steady : 0.48 < one_factor 0.48 0.5 0.833568 0.6 ∧
    one_factor 0.48 0.5 0.833568 0.6 < 0.656784 := by
  rw [show (0.656784:ℝ) = unrestricted 0.48 0.5 0.833568 by norm_num [unrestricted]]
  exact one_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end RenewableSelfRevision.Hardware.Bearing
