import RenewableSelfRevision.Recovery.Region
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Axis
open RenewableSelfRevision.Commit
variable {u h m p : ℝ}

def work (m : ℝ) := Exchange.cover m 1 1 10
def rate (z : ℝ × ℝ) := z.1 * exp (-z.2) * (1+1) * work z.1 z.2
theorem slope (m x : ℝ) : HasDerivAt (work m) (rate (m,x)) x :=
  Exchange.cover_derivative .. 

/-- One step works before fixing the duration and hence the clock rate. -/
theorem step (hu : 0 < u) :
    ∃ h : ℚ, (h:ℝ) ∈ Ioo (0:ℝ) (1/2) ∧ ∀ m ∈ Icc (0:ℝ) 1,
      |Gauge.central (work m) h - deriv (work m) 0| < u := by
  let A := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hc : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hg : Continuous rate := by unfold rate work Exchange.cover Exchange.factor;fun_prop
  obtain ⟨δ,hδ,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hg.continuousOn) u hu
  obtain ⟨h,h₀,h₁⟩ := exists_rat_btwn (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨hh,h'⟩ := lt_min_iff.mp h₁
  refine ⟨h,⟨h₀,h'⟩,fun v hv => ?_⟩
  have hd : Differentiable ℝ (work v) := fun x => (slope v x).differentiableAt
  obtain ⟨x,⟨hl,hr⟩,he⟩ := exists_deriv_eq_slope (work v)
    (show -(h:ℝ) < h by linarith) hd.continuous.continuousOn hd.differentiableOn
  rw [show (h:ℝ) - -h = 2*h by ring] at he
  rw [Gauge.central,←he,(slope v x).deriv,(slope v 0).deriv,←Real.dist_eq]
  exact hw (v,x) ⟨hv,by change (-1:ℝ) ≤ x ∧ x ≤ 1;constructor <;>linarith⟩
    (v,0) ⟨hv,by constructor <;>norm_num⟩
    (by rw [Prod.dist_eq];simp only [dist_self,Real.dist_eq,sub_zero,max_lt_iff,abs_lt]
        exact ⟨hδ,by constructor <;>linarith⟩)

def legal (hm : 0 < m) (hp : p ∈ Icc (0:ℝ) 1) (x : ℝ) :
    p*work m x ∈ Icc (0:ℝ) 1 := by
  have hx : work m x ∈ Ioo (0:ℝ) 1 :=
    Exchange.factor_mem (by positivity) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨mul_nonneg hp.1 hx.1.le,mul_le_one₀ hp.2 hx.1.le hx.2.le⟩

def trials (hm : 0 < m) (hp : p ∈ Icc (0:ℝ) 1) (h : ℝ) (b : Bool) :=
  Trial.flip _ (legal hm hp (if b then h else -h))

def observed (hm : 0 < m) (hp : p ∈ Icc (0:ℝ) 1) (h : ℝ)
    (x : Data (trials hm hp h) n) :=
  ((trials hm hp h true).average (x true) - (trials hm hp h false).average (x false))/h

theorem component (hm : 0 < m) (hp : p ∈ Icc (0:ℝ) 1)
    (hh : 0 < h) (he : |Gauge.central (work m) h - deriv (work m) 0| < u)
    (hn : 0 < n) (ha : α ∈ Ioc (0:ℝ) 1) (ht : radius α n < u*h) :
    let T := trials hm hp h
    let B := Initial.Fixture.bankOf T n
    1-2*α ≤ B.prob.real {x | |observed hm hp h x - deriv (fun z => 2*(p*work m z)-1) 0| < 4*u} := by
  intro T B
  rw [Slot.freq]
  have hw := Commit.joint T hn ha
  letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  rw [Fintype.card_bool,Nat.cast_ofNat] at hw
  refine hw.trans (Finset.sum_le_sum ?_)
  intro x _
  have hx := (Commit.normalized T n).nn x
  split
  · rename_i h₀
    have hr : (T true).value = p*work m h := Trial.hit _ _
    have hl : (T false).value = p*work m (-h) := Trial.hit _ _
    have h₁ := (h₀ true).trans_lt ht
    have h₂ := (h₀ false).trans_lt ht
    rw [hr,abs_lt] at h₁
    rw [hl,abs_lt] at h₂
    have he' : |observed hm hp h x-2*p*Gauge.central (work m) h| < 2*u := by
      rw [observed,Gauge.central,show 2*p*((work m h-work m (-h))/(2*h)) =
        (p*work m h-p*work m (-h))/h by ring,←sub_div,abs_div,abs_of_pos hh,div_lt_iff₀ hh,abs_lt]
      change -(2*u*h) < (T true).average (x true) - (T false).average (x false) - _ ∧ _
      constructor <;>linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    have h₃ : |2*p*Gauge.central (work m) h - 2*p*deriv (work m) 0| < 2*u := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (by linarith [hp.1] : 0 ≤ 2*p)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [hp.2] : 2*p ≤ 2)
        (abs_nonneg _)) (by linarith)
    have hd := ((((slope m 0).const_mul p).const_mul 2).sub_const 1).deriv
    rw [←(slope m 0).deriv,←mul_assoc] at hd
    have hf : |observed hm hp h x - deriv (fun z => 2*(p*work m z)-1) 0| < 4*u := by
      rw [hd]
      exact lt_of_le_of_lt (abs_sub_le _ (2*p*Gauge.central (work m) h) _)
        (by linarith)
    exact le_of_eq (if_pos (show x ∈ {x | |observed hm hp h x -
      deriv (fun z => 2*(p*work m z)-1) 0| < 4*u} from hf)).symm
  split <;>first | exact le_rfl | exact hx

end Axis
end Tape
end RenewableSelfRevision.Recovery
