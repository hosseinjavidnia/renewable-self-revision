import RenewableSelfRevision.Exchange.Clock
import RenewableSelfRevision.Exchange.Guards

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Renewal

def chance (e : Bool) (p : ℝ) : ℝ := if e then p else 1-p
def sign (e : Bool) : ℝ := if e then 1 else -1

/-- Race density times the independent probability of constructor survival. -/
def branch (u l h K p : ℝ) (a : Bool) :=
  exp (-(u * (l+h))) * ∫ s in (0:ℝ)..h, K * chance a p * exp (-(K * chance a p * s)) *
    exp (-(K * chance (!a) p * s))

def alive (H L r C : ℕ) (u l h K p : ℝ) : ℝ :=
  ∑ a : Bool, if bothPaid H L C r a then branch u l h K p a else 0

def forced (a : Bool) : ℝ := if a then 1 else 0

variable {B r C : ℕ} {u l h K p : ℝ}

theorem branch_eq (hK : 0 < K) (u l h p : ℝ) (a : Bool) :
    branch u l h K p a = factor u l h K * chance a p := by
  let k := K * chance a p
  let j := K * chance (!a) p
  have he : k+j = K := by unfold k j; cases a <;> simp [chance] <;> ring
  have hh : branch u l h K p a = exp (-(u * (l+h))) * repair k j h := by
    unfold branch repair
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    change k * exp (-(k*x)) * exp (-(j*x)) = k * exp (-((k+j)*x))
    rw [mul_assoc, ← exp_add]
    ring_nf
  rw [hh,repair_eq _ _ _ (by rwa [he]),he,show k/K = chance a p from
    mul_div_cancel_left₀ (chance a p) hK.ne']
  unfold factor
  ring

theorem chance_mem (hp : p ∈ Ioo (0:ℝ) 1) (e : Bool) :
    chance e p ∈ Ioo (0:ℝ) 1 := by
  cases e <;> simp [chance,hp.1,hp.2]

theorem exact_survival (hr : B < r) (hc : C ≤ B) (hK : 0 < K) (u l h p : ℝ)
    (e : Bool) :
    alive (high r B e) (low r e) r C u l h K p = factor u l h K * chance e p := by
  unfold alive
  have hd (a : Bool) : bothPaid (high r B e) (low r e) C r a ↔ a = e := routing hr hc e a
  simp [hd,branch_eq hK]

theorem protected_survival (hc : C ≤ B) (hK : 0 < K) (u l h p : ℝ) (r : ℕ) :
    alive (3*r+B) r r C u l h K p = factor u l h K := by
  simp [alive,affordable hc,branch_eq hK,chance]
  ring

theorem race_partition (hK : 0 < K) (u l h p : ℝ) :
    branch u l h K p true + branch u l h K p false +
      exp (-(u * (l+h))) * exp (-(K*h)) + (1-exp (-(u*(l+h)))) = 1 := by
  simp [branch_eq hK,chance,factor]
  ring

theorem ordinary_mem (hr : B < r) (hc : C ≤ B) (hu : 0 < u) (hl : 0 ≤ l)
    (hh : 0 < h) (hK : 0 < K) (hp : p ∈ Ioo (0:ℝ) 1) (e : Bool) :
    alive (high r B e) (low r e) r C u l h K p ∈ Ioo (0:ℝ) 1 := by
  rw [exact_survival hr hc hK]
  obtain ⟨hl,hu⟩ := factor_mem hu hl hh hK
  exact ⟨mul_pos hl (chance_mem hp e).1,(mul_lt_of_lt_one_right hl (chance_mem hp e).2).trans hu⟩

theorem forced_route (hr : B < r) (hc : C ≤ B) (hK : 0 < K) (u l h : ℝ)
    (e a : Bool) : alive (high r B e) (low r e) r C u l h K (forced a) =
      if a = e then factor u l h K else 0 := by
  rw [exact_survival hr hc hK]
  cases e <;> cases a <;> simp [chance,forced]

theorem factor_derivative {μ : ℝ → ℝ} {μ' x : ℝ}
    (hμ : HasDerivAt μ μ' x) (l h K : ℝ) :
    HasDerivAt (fun z => factor (μ z) l h K)
      (-μ'*(l+h)*factor (μ x) l h K) x := by
  convert (hμ.mul_const (l+h)).neg.exp.mul_const (1-exp (-(K*h))) using 1
  simp only [factor,Pi.neg_apply]
  ring

theorem positive_derivative {μ : ℝ → ℝ} {μ' x : ℝ}
    (hμ : HasDerivAt μ μ' x) (hu : 0 < μ x) (hd : μ' < 0)
    (hl : 0 ≤ l) (hh : 0 < h) (hK : 0 < K) :
    0 < deriv (fun z => factor (μ z) l h K) x := by
  rw [(factor_derivative hμ l h K).deriv]
  exact mul_pos (mul_pos (by linarith) (by positivity)) (factor_mem hu hl hh hK).1

end RenewableSelfRevision.Exchange

