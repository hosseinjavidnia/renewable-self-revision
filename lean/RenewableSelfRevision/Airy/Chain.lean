import RenewableSelfRevision.Airy.Boundary
import RenewableSelfRevision.Leak.Optimum
import RenewableSelfRevision.Nonlinear.Aligned

/-! A fair Euler chain for the translated drift. Only this auxiliary
chain has the extra price drift. The test-function estimates are uniform
over the number of steps. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Markov Markov.Law RobinPass Filter Set Topology Real
open scoped Classical

def next (d : ℝ → ℝ) (h x : ℝ) (j : Bool) := max 0 (raw d h x (Y () j))

def stay (d : ℝ → ℝ) (a h : ℝ) : ℝ → List Bool → Prop
  | x, [] => x ≤ a
  | x, j::w => x ≤ a ∧ stay d a h (next d h x j) w

def chance (d : ℝ → ℝ) (a h : ℝ) (n : ℕ) (x : ℝ) :=
  Q.expect n () fun w => if stay d a h x w then (1:ℝ) else 0

def kernel (d : ℝ → ℝ) (a h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  mean d (reward a f) h x

variable {F : Test} {a r h x : ℝ} {d : ℝ → ℝ} {f g : ℝ → ℝ}

theorem chance_zero (hx : x ≤ a) : chance d a h 0 x = 1 := by
  simp [chance,expect_zero,stay,hx]

theorem chance_fail (hx : a < x) (n : ℕ) : chance d a h n x = 0 := by
  have he (w : List Bool) : ¬ stay d a h x w := by cases w <;> simp [stay,hx.not_ge]
  simp [chance,expect,he]

theorem chance_succ (hx : x ≤ a) (n : ℕ) :
    chance d a h (n+1) x = kernel d a h (chance d a h n) x := by
  have he (j : Bool) : Q.expect n (Q.dest () j)
      (fun w => if stay d a h x (j::w) then (1:ℝ) else 0) =
      reward a (chance d a h n) (raw d h x (Y () j)) := by
    have hh : Q.dest () j = () := rfl
    simp only [stay,hx,true_and,hh]
    by_cases hn : max 0 (raw d h x (Y () j)) ≤ a
    · rw [reward,if_pos hn]; rfl
    rw [reward,if_neg hn]
    exact chance_fail (lt_of_not_ge hn) _
  conv_lhs => unfold chance
  rw [expect_succ]
  simp only [Fintype.sum_bool,he,smul_eq_mul,show ∀ j, Q.p () j = 1/2 from fun _ => rfl]
  simp [kernel,mean,Y]
  ring

theorem kernel_mono (he : ∀ x ∈ Icc 0 a, f x ≤ g x) :
    kernel d a h f x ≤ kernel d a h g x := by
  have hm (t : ℝ) : reward a f t ≤ reward a g t := by
    unfold reward
    split
    · exact he _ ⟨le_max_left ..,by assumption⟩
    · exact le_rfl
  exact div_le_div_of_nonneg_right (add_le_add (hm _) (hm _)) zero_le_two

theorem kernel_mul (c : ℝ) :
    kernel d a h (fun u => c*f u) x = c*kernel d a h f x := by
  have he (t : ℝ) : reward a (fun u => c*f u) t = c*reward a f t := by
    simp [reward,mul_ite]
  simp only [kernel,mean,he]
  ring

theorem Super.uniform (hf : Super F d a r) (hd : Continuous d) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in 𝓝 0, ∀ n : ℕ,
      chance d a h n 0 ≤ C*exp (n*(r*h^2)) := by
  have h0 := left_mem_Icc.mpr ha.le
  obtain ⟨y,hy,hu⟩ := isCompact_Icc.exists_isMinOn ⟨_,h0⟩ F.continuous.continuousOn
  have hp := hf.pos y hy
  refine ⟨(F.f y)⁻¹*F.f 0,mul_pos (inv_pos.mpr hp) (hf.pos 0 h0),?_⟩
  filter_upwards [hf.step hd] with h hh n
  have he (m : ℕ) (x : ℝ) (hx : x ∈ Icc 0 a) :
      chance d a h m x ≤ ((F.f y)⁻¹*exp (m*(r*h^2)))*F.f x := by
    induction m generalizing x with
    | zero =>
      rw [chance_zero hx.2,Nat.cast_zero,zero_mul,exp_zero,mul_one,inv_mul_eq_div,one_le_div hp]
      exact isMinOn_iff.mp hu x hx
    | succ m ih =>
      rw [chance_succ hx.2]
      refine le_trans (kernel_mono (g:=fun t => _ * F.f t) ih) ?_
      rw [kernel_mul,Nat.cast_succ,add_mul,one_mul,exp_add,←mul_assoc _ (exp _) (exp _),mul_assoc _ (exp (r*h^2))]
      exact mul_le_mul_of_nonneg_left (hh x hx) (by positivity)
  exact (he n 0 h0).trans_eq (by ring)

theorem Sub.uniform (hf : Sub F d a r) (hd : Continuous d) :
    ∃ x ∈ Icc 0 a, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in 𝓝 0, ∀ n : ℕ,
      C*exp (n*(r*h^2)) ≤ chance d a h n x := by
  obtain ⟨x,hx,hp⟩ := hf.some
  have hc : Continuous (positive F.f) := continuous_const.max F.continuous
  obtain ⟨y,hy,hu⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hx⟩ hc.continuousOn
  have hv : 0 < positive F.f x := hp.trans_le (le_max_right ..)
  have hy' := hv.trans_le (isMaxOn_iff.mp hu x hx)
  refine ⟨x,hx,(positive F.f y)⁻¹ * positive F.f x,by positivity,?_⟩
  filter_upwards [hf.step hd] with h hh n
  have he (m : ℕ) (u : ℝ) (hw : u ∈ Icc 0 a) :
      ((positive F.f y)⁻¹*exp (m*(r*h^2)))*positive F.f u ≤ chance d a h m u := by
    induction m generalizing u with
    | zero =>
      rw [chance_zero hw.2,Nat.cast_zero,zero_mul,exp_zero,mul_one,inv_mul_eq_div,div_le_one hy']
      exact isMaxOn_iff.mp hu _ hw
    | succ m ih =>
      rw [chance_succ hw.2]
      refine le_trans ?_ (kernel_mono (f:=fun t => _ * positive F.f t) ih)
      rw [kernel_mul,Nat.cast_succ,add_mul,one_mul,exp_add,←mul_assoc _ (exp _) (exp _),mul_assoc _ (exp (r*h^2))]
      exact mul_le_mul_of_nonneg_left (hh u hw) (by positivity)
  exact le_trans (by apply le_of_eq; ring) (he n x hx)

end RenewableSelfRevision.Airy
