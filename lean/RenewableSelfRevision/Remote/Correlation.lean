import RenewableSelfRevision.Remote.Swap

noncomputable section
namespace RenewableSelfRevision.Remote
open Finset Filter Real
open scoped Classical Topology

def sign (s : Bool) : ℝ := use s
def corr (p : ℝ) := 1-2*p
def variance (p : ℝ) := (1-p)/p
def sumUse (s : Bool) (w : Word) : ℝ := ((path s w).map sign).sum
def M (p : ℝ) (n : ℕ) := (1 - corr p ^ n) / (2*p)

theorem flip (s : Bool) : sign (!s) = -sign s := by simp [sign,use_neg]

theorem square (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign,use]

theorem future (p : ℝ) (n : ℕ) (s : Bool) :
    avg p n (fun w => sign (orientation s w)) = corr p ^ n * sign s := by
  induction n generalizing s with
  | zero => simp [avg,orientation]
  | succ n ih =>
    simp only [avg,orientation,ih,lead,Bool.false_eq_true,if_false,if_true,flip,pow_succ,corr]
    ring

theorem autocorrelation (p : ℝ) (n : ℕ) (s : Bool) :
    avg p n (fun w => sign s * sign (orientation s w)) = corr p ^ n := by
  rw [avg_mul,future,mul_left_comm,←sq,square,mul_one]

theorem balance (p : ℝ) (n : ℕ) :
    (avg p n (fun w => sign (orientation false w)) +
      avg p n (fun w => sign (orientation true w)))/2 = 0 := by
  rw [future,future]
  simp [sign,use]

theorem use_next (s a : Bool) (w : Word) :
    sumUse s (a::w) = sign s + sumUse (lead s a) w := by simp [sumUse,path]

variable {p : ℝ}

theorem mean (hp : 0 < p) (n : ℕ) (s : Bool) :
    avg p n (sumUse s) = sign s * M p n := by
  induction n generalizing s with
  | zero => simp [avg,sumUse,path,M]
  | succ n ih =>
    rw [avg]
    simp only [use_next,avg_add,avg_const,lead,Bool.false_eq_true,if_false,if_true,ih,flip,M,
      pow_succ,corr]
    field_simp
    ring

theorem second (hp : 0 < p) (n : ℕ) (s : Bool) :
    avg p n (fun w => sumUse s w ^ 2) = n*variance p - corr p * M p n / p := by
  induction n generalizing s with
  | zero => simp [avg,sumUse,path,M]
  | succ n ih =>
    have hh (s a : Bool) : avg p n (fun w => sumUse s (a::w)^2) =
        1+2*sign s*(sign (lead s a)*M p n)+(n*variance p-corr p*M p n/p) := by
      simp only [use_next,add_sq,square,avg_add,avg_const,avg_mul,mean hp,ih]
    rw [avg,hh,hh]
    simp only [lead,Bool.false_eq_true,if_false,if_true,flip,Nat.cast_succ,variance,M,corr,pow_succ]
    cases s <;> norm_num [sign,use] <;> field_simp <;> ring

theorem M_limit (hp : 0 < p) (hp' : p < 1) :
    Tendsto (M p) atTop (𝓝 (1/(2*p))) := by
  have hc : ‖corr p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_lt,corr]
    constructor <;> linarith
  simpa [M] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc)).div_const (2*p)

theorem mean_rate (hp : 0 < p) (hp' : p < 1) (s : Bool) :
    Tendsto (fun n : ℕ => avg p n (sumUse s) / n) atTop (𝓝 0) := by
  simp only [mean hp]
  exact ((M_limit hp hp').const_mul _).div_atTop tendsto_natCast_atTop_atTop

theorem variance_rate (hp : 0 < p) (hp' : p < 1) (s : Bool) :
    Tendsto (fun n : ℕ => (avg p n (fun w => sumUse s w ^ 2) -
      avg p n (sumUse s) ^ 2) / n) atTop (𝓝 (variance p)) := by
  have h := M_limit hp hp'
  have ht := (tendsto_const_nhds (x:=variance p)).sub
    ((((h.const_mul (corr p)).div_const p).add ((h.const_mul (sign s)).pow 2)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mean hp,second hp]
  have h' : (0:ℝ) < n := by positivity
  field_simp
  ring

end RenewableSelfRevision.Remote
