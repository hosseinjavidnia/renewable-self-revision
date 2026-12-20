import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

def mass (n : ℕ) (p : ℝ) (k : ℕ) :=
  (n.choose k : ℝ) * p^k * (1-p)^(n-k)
def variance (n : ℕ) (p : ℝ) := n*p*(1-p)

variable {n m k : ℕ} {p : ℝ}

theorem mass_pos (hp : 0 < p) (hq : p < 1) (hk : k ≤ n) : 0 < mass n p k := by
  have hc : 0 < n.choose k := Nat.choose_pos hk
  unfold mass
  have : 0 < 1-p := by linarith
  positivity

theorem turn (hk : k ≤ n) : mass n (1-p) (n-k) = mass n p k := by
  unfold mass
  rw [Nat.choose_symm hk,Nat.sub_sub_self hk,sub_sub_cancel]
  ring

theorem adjacent (hp : 0 < p) (hq : p < 1) (hk : k+1 ≤ n) :
    mass n p (k+1) / mass n p k =
      1-((k+1:ℝ)-(n+1)*p)/((k+1:ℝ)*(1-p)) := by
  have h : 0 < 1-p := by linarith
  have hi : (0:ℝ) < k+1 := by positivity
  have ha := mass_pos hp hq (show k ≤ n by omega)
  rw [div_eq_iff ha.ne']
  have hc : (n.choose (k+1):ℝ)*(k+1:ℝ) = n.choose k * ((n:ℝ)-k) := by
    rw [← Nat.cast_sub (show k ≤ n by omega)]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold mass
  rw [pow_succ,show n-k = n-(k+1)+1 by omega,pow_succ]
  field_simp
  linear_combination p * hc

private theorem linear_log {u w : ℝ} (hu : 0 ≤ u) (hw : u < w) :
    u/w ≤ -log (1-u/w) ∧ -log (1-u/w) ≤ u/(w-u) := by
  have hp : 0<w := by linarith
  have h : 0 < 1-u/w := by rwa [sub_pos,div_lt_one hp]
  constructor
  · linarith [Real.log_le_sub_one_of_pos h]
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h)).trans_eq ?_
  have : 0<w-u := by linarith
  rw [show 1-u/w=(w-u)/w by field_simp]
  field_simp
  ring

def nearMode (n : ℕ) (p : ℝ) (m : ℕ) :=
  0 ≤ (n+1)*p-m ∧ (n+1)*p-m ≤ 1

theorem nearMode.reflect (hm : nearMode n p m) (hmn : m ≤ n) :
    nearMode n (1-p) (n-m) := by
  unfold nearMode at *
  rw [Nat.cast_sub hmn]
  constructor <;> linarith [hm.1, hm.2]

private theorem next (hp : 0 < p) (hq : p < 1) (hm : nearMode n p m)
    (i : ℕ) (hi : m+i+1 ≤ n) :
    let a := mass n p (m+i) 
    let b := mass n p (m+i+1)
    let v := variance n p
    (i:ℝ)/(v+(i+1)+1) ≤ log a-log b ∧
    (0 < v-(i+1)-1 → log a-log b ≤ (i+1)/(v-(i+1)-1)) := by
  dsimp only
  have ha := mass_pos hp hq (show m+i ≤ n by omega)
  have hb := mass_pos hp hq hi
  rw [← neg_sub, ← Real.log_div hb.ne' ha.ne', adjacent hp hq hi, Nat.cast_add]
  set u := ((m:ℝ)+i+1)-((n:ℝ)+1)*p
  set w := ((m:ℝ)+i+1)*(1-p)
  have hu : (i:ℝ) ≤ u := by unfold u; linarith [hm.2]
  have hv : u ≤ i+1 := by unfold u; linarith [hm.1]
  have hw : u < w := by
    have hh : (m:ℝ)+i+1 ≤ n := by exact_mod_cast hi
    unfold u w
    nlinarith
  obtain ⟨hl,hr⟩ := linear_log (Nat.cast_nonneg i |>.trans hu) hw
  have hu0 := (Nat.cast_nonneg i).trans hu
  have hlow : variance n p-(i+1)-1 ≤ w-u := by
    unfold variance
    have : 0 ≤ p*(1-p) := by exact mul_nonneg hp.le (by linarith)
    have e : w-u = n*p*(1-p)+p*(1-p)-u*p := by unfold w u; ring
    rw [e]
    nlinarith
  have hhigh : w ≤ variance n p+(i+1)+1 := by
    unfold variance
    have e : w = n*p*(1-p)+(p+u)*(1-p) := by unfold w u; ring
    rw [e]
    nlinarith
  refine ⟨le_trans ?_ hl,fun h => hr.trans ?_⟩
  · exact div_le_div₀ hu0 hu (lt_of_le_of_lt hu0 hw) hhigh
  · exact div_le_div₀ (by positivity) hv h hlow


def bracket (v t loss : ℝ) :=
  t*(t-1)/(2*(v+t+1)) ≤ loss ∧ (0<v-t-1 → loss ≤ t*(t+1)/(2*(v-t-1)))

private theorem forward (hp : 0 < p) (hq : p < 1) (hm : nearMode n p m)
    (t : ℕ) (ht : m+t ≤ n) :
    bracket (variance n p) t (log (mass n p m)-log (mass n p (m+t))) := by
  let v := variance n p
  have hv : 0 ≤ v := by
    unfold v variance
    have : 0<1-p := by linarith
    positivity
  suffices hh : ∀ i : ℕ, i ≤ t →
      (i:ℝ)*(i-1)/(2*(v+t+1)) ≤ log (mass n p m)-log (mass n p (m+i)) ∧
      (0 < v-t-1 → log (mass n p m)-log (mass n p (m+i)) ≤ (i:ℝ)*(i+1)/(2*(v-t-1)))
      from hh t le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    obtain ⟨hl,hr⟩ := ih (by omega)
    have ht' : (i:ℝ)+1 ≤ t := by exact_mod_cast h
    obtain ⟨ha,hb⟩ := next hp hq hm i (by omega)
    change (i:ℝ)/(v+(i+1)+1) ≤ _ at ha
    rw [← Nat.add_assoc, Nat.cast_succ]
    constructor
    · have h₁ : (i:ℝ)/(v+t+1) ≤ (i:ℝ)/(v+(i+1)+1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      calc
        _ = (i:ℝ)*(i-1)/(2*(v+t+1)) + i/(v+t+1) := by field_simp; ring
        _ ≤ _ := by linarith only [h₁,ha,hl]
    · intro he
      change 0<v-(i+1)-1 → _ ≤ ((i:ℝ)+1)/(v-(i+1)-1) at hb
      have h₂ : ((i:ℝ)+1)/(v-(i+1)-1) ≤ (i+1)/(v-t-1) :=
        div_le_div_of_nonneg_left (by positivity) he (by linarith)
      calc
        _ ≤ (i:ℝ)*(i+1)/(2*(v-t-1)) + (i+1)/(v-t-1) := by
          linarith only [h₂,hb (by linarith only [he,ht']),hr he]
        _ = _ := by field_simp; ring

theorem log_ratio (hp : 0 < p) (hq : p < 1) (hm : nearMode n p m)
    (hmn : m ≤ n) (hkn : k ≤ n) :
    bracket (variance n p) |(k:ℝ)-m| (-log (mass n p k/mass n p m)) := by
  rw [Real.log_div (mass_pos hp hq hkn).ne' (mass_pos hp hq hmn).ne', neg_sub]
  rcases le_total m k with h|h
  · have hh := forward hp hq hm (k-m) (by omega)
    rw [Nat.add_sub_of_le h,Nat.cast_sub h] at hh
    rwa [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hh := forward (show 0<1-p by linarith) (show 1-p<1 by linarith)
      (hm.reflect hmn) (m-k) (by omega)
    rw [show (n-m)+(m-k)=n-k by omega, turn hmn, turn hkn,
      show variance n (1-p) = variance n p by unfold variance; ring,
      Nat.cast_sub h] at hh
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

end RenewableSelfRevision.Report

