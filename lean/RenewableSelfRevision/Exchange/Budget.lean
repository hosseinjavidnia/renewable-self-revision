import RenewableSelfRevision.Exchange.Margins
import RenewableSelfRevision.JointLearning.Schedule

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical

def reserve (K : ℕ) := 2*K+2
def due (K : ℕ) := reserve K + 1
def capacity (K : ℕ) := 4 * due K + reserve K
def digits (K : ℕ) := ⌈log ((capacity K:ℝ)+1)/log 2⌉₊

theorem limits (K : ℕ) :
    K < reserve K ∧ reserve K < due K ∧ capacity K = 10*K+14 ∧
    capacity K + 1 ≤ 2^digits K := by
  refine ⟨by unfold reserve; omega, by unfold due; omega, by unfold capacity due reserve; omega, ?_⟩
  have he : log ((capacity K:ℝ)+1) ≤ (digits K:ℝ)*log 2 :=
    (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  rw [← log_pow,log_le_log_iff (by positivity) (by positivity)] at he
  exact_mod_cast he

theorem logarithmic (base price : ℕ) : ∀ᶠ K : ℕ in atTop,
    base + price * digits K ≤ K := by
  have hz : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (2*((base:ℝ)+price*(log 25/log 2 + 1)))),
    JointLearning.fit 1 (2*price/log 2)] with K hk hb hp
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hL : 0 ≤ log ((capacity K:ℝ)+1) / log 2 :=
    div_nonneg (log_nonneg (by simp)) hz.le
  have hd : (digits K:ℝ) < log ((capacity K:ℝ)+1) / log 2 + 1 :=
    Nat.ceil_lt_add_one hL
  have hk' : (capacity K:ℝ)+1 ≤ 25*K := by
    rw [(limits K).2.2.1]
    push_cast
    linarith
  have ht := log_le_log (by positivity) hk'
  rw [log_mul (by norm_num) (by linarith)] at ht
  have he : (digits K:ℝ) < log 25/log 2 + log K/log 2 + 1 := by
    rw [← add_div]
    linarith [div_le_div_of_nonneg_right ht hz.le]
  rw [pow_one,div_mul_eq_mul_div, mul_assoc,mul_div_assoc] at hp
  have hh : (base:ℝ) + price*(digits K:ℝ) ≤ K := by
    have hu := mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α:=ℝ) price)
    rw [mul_add,mul_add,← mul_div_assoc _ (log (K:ℝ))] at hu
    linarith
  exact_mod_cast hh

theorem all_guards {K C : ℕ} (hc : C ≤ K) (e a : Bool) :
    (atGuard (due K) (reserve K) C e a ↔ a = e) ∧
    Renewal.bothPaid (3*due K+reserve K) (due K) C (due K) a ∧
    high (due K) (reserve K) e + low (due K) e + 1 ≤ capacity K ∧
    afterH (high (due K) (reserve K) e) C (due K) e = residual (due K) (reserve K) C e := by
  have hr := (limits K).2.1
  have hh := hc.trans (limits K).1.le
  exact ⟨routing hr hh e a, affordable hh a,
    (storage hr hh (le_refl (capacity K)) e).2.2.2.1, (funded hr hh e).2.1⟩

theorem all_margins {K C : ℕ} (hc : C ≤ K) (e : Bool) (i : Fin 4) :
    let v := margins (capacity K) (residual (due K) (reserve K) C e) i
    0.1 < ((K:ℝ)+3)/(10*K+16) ∧ ((K:ℝ)+3)/(10*K+16) ≤ v ∧ (1+v)⁻¹ < 10/11 := by
  intro v
  have h₀ : (0.1:ℝ) < ((K:ℝ)+3)/(10*K+16) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h₁ : ((K:ℝ)+3)/(10*K+16) ≤ v := by
    unfold v margins
    split
    · have hq : K+2 ≤ residual (due K) (reserve K) C e := by
        unfold residual due reserve
        split <;> omega
      rw [(limits K).2.2.1]
      push_cast
      rw [show 10*(K:ℝ)+14+2 = 10*(K:ℝ)+16 by ring]
      exact div_le_div_of_nonneg_right
        (by linarith [show (K:ℝ)+2 ≤ residual (due K) (reserve K) C e by exact_mod_cast hq])
        (by positivity)
    · exact (div_le_one (by positivity)).mpr (by linarith)
  have hv := h₀.trans_le h₁
  refine ⟨h₀,h₁,?_⟩
  rw [inv_eq_one_div,div_lt_iff₀ (by linarith : 0 < 1+v)]
  linarith

end RenewableSelfRevision.Exchange

