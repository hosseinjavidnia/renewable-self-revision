import RenewableSelfRevision.Supply.Tour
import RenewableSelfRevision.Entry.Entropy

noncomputable section
namespace RenewableSelfRevision.Supply.Euler
open Finset Real Entry Entry.Graph Filter Topology
open scoped Classical Nat

def err (N : ℕ) := log (N+1:ℝ) + 1
def term (n : ℕ) := (n:ℝ) * (log n - 1)

theorem log_cost (n : ℕ) :
    term n ≤ log (n !:ℝ) ∧ log (n !:ℝ) ≤ term n + log n + 1 := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    by_cases hz : n = 0
    · simp [hz,term]
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hu := log_le_sub_one_of_pos (by positivity : 0 < (n+1:ℝ)/n)
    have hl := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
    rw [log_div (by positivity) hn.ne'] at hu
    rw [log_div hn.ne' (by positivity)] at hl
    field_simp at hu hl
    unfold term at ih ⊢
    push_cast
    constructor <;> linarith

theorem upper_cost {m n : ℕ} (h : m ≤ n) : log (m !:ℝ) ≤ term m + err n := by
  by_cases hm : m = 0
  · simp [hm,term,err]
    exact add_nonneg (log_nonneg (by simp)) one_pos.le
  unfold err
  rw [←add_assoc]
  exact (log_cost _).2.trans (by gcongr; exact_mod_cast Nat.le_succ_of_le h)

theorem lower_cost {m n : ℕ} (h : m ≤ n) {d : ℕ} (hd : d ≤ 1) :
    term m - err n ≤ log ((m-d)!:ℝ) := by
  have he : 0 ≤ err n := add_nonneg (log_nonneg (by simp)) one_pos.le
  by_cases hz : d=0 ∨ m=0
  · rw [show m-d=m by omega]
    exact (sub_le_self _ he).trans (log_cost _).1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [show d=1 by omega,Nat.succ_sub_one]
  have hh := (log_cost (k+1)).1
  rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hh
  have hu : log (↑(k+1):ℝ) ≤ log (n+1:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.le_succ_of_le h)
  unfold err
  linarith

theorem loss : Tendsto (fun n : ℕ => err n / n) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hu := (poly_log 1).add ht
  simpa [err,add_div,add_comm] using hu

variable {S E : Type*} [Fintype E] {G : Graph S E} {c : E → ℕ} {r : S}
  {N : ℕ} {x p : E → ℝ}

theorem counts_total (hx : Simplex x) (hc : integralCounts x N c) : (∑ e, c e) = N := by
  have hh : (∑ e, (c e:ℝ)) = N := by simp_rw [hc.2,←mul_sum,hx.2,mul_one]
  exact_mod_cast hh

theorem amounts (s : E → S) (hc : integralCounts x N c) (i : S) :
    (amount s c i:ℝ) = N*(∑ e, if s e = i then x e else 0) := by
  simp [amount,hc.2,mul_sum,mul_ite]

theorem counts_balance (hx : G.Flow x) (hc : integralCounts x N c) : balance G r r c := by
  intro i
  have hh : (amount G.src c i:ℝ) = amount G.dst c i := by
    rw [amounts _ hc,amounts _ hc,←out,←incoming,hx.balanced]
  rw [show amount G.src c i = amount G.dst c i by exact_mod_cast hh]

omit [Fintype E] in
theorem counts_pos (hc : integralCounts x N c) (e : E) : 0 < c e ↔ 0 < x e := by
  have hN := hc.1
  rw [←Nat.cast_pos (α:=ℝ),hc.2,mul_pos_iff_of_pos_left (by positivity)]

theorem entropy_step (a b : ℕ) {u v w : ℝ} (ha : (a:ℝ) = N*u)
    (hb : (b:ℝ) = N*v) (hN : 0 < N) (hu : 0 ≤ u) (hv : u ≤ v) (hw : 0 < u → 0 < w) :
    (a:ℝ) * (log b - 1) + a * log w - term a =
      N * (u * log (w*v/u)) := by
  unfold term
  rcases hu.eq_or_lt with h|h
  · simp [←h] at ha
    simp [ha,←h]
  have hv' := h.trans_le hv
  rw [ha,hb,log_mul (by positivity) h.ne',log_mul (by positivity) hv'.ne',
    log_div (mul_pos (hw h) hv').ne' h.ne',log_mul (hw h).ne' hv'.ne']
  ring

variable [Fintype S]
theorem lower_estimate (hx : Simplex x) (hc : integralCounts x N c)
    (hp : ∀ e, 0 < x e → 0 < p e) :
    ↑N * (∑ e, x e * log (p e*G.out x (G.src e)/x e)) -
      (Fintype.card S + (Fintype.card E:ℝ)) * err N ≤ log (estimate G r p c) := by
  have hi (i) : amount G.src c i ≤ N :=
    (sum_le_sum (s:=univ) (fun e _ => show (if G.src e = i then c e else 0) ≤ c e by
      split <;> omega)).trans_eq (counts_total hx hc)
  have he (e) : c e ≤ N := (member_le G.src c e).trans (hi _)
  have ha (e) : 0 < p e ^ c e := by
    by_cases hz : 0 < c e
    · exact pow_pos (hp e ((counts_pos hc e).mp hz)) _
    simp [Nat.eq_zero_of_not_pos hz]
  have hh := sum_le_sum (s:=univ) fun i _ =>
    lower_cost (hi i) (d:=if i=r then 0 else 1) (by split <;> omega)
  have hk := sum_le_sum (s:=univ) fun e _ => upper_cost (he e)
  have hd : (∑ i, term (amount G.src c i)) =
      ∑ e, (c e:ℝ) * (log (amount G.src c (G.src e)) - 1) := by
    simpa [term,amount] using collect (fun e => (c e:ℝ)) G.src
      (fun i => log (amount G.src c i) - 1)
  have hu := sum_congr (s₁:=univ) rfl fun e _ =>
    entropy_step (c e) (amount G.src c (G.src e)) (hc.2 e) (amounts G.src hc _) hc.1
      (hx.1 e) (G.le_out _ hx.1 e) (hp e)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh hk hu
  rw [←hd,←mul_sum] at hu
  rw [estimate,log_div (mul_pos (prod_pos (fun _ _ => by positivity))
    (prod_pos (fun e _ => ha e))).ne' (prod_pos (fun _ _ => by positivity)).ne',
    log_mul (prod_pos (fun _ _ => by positivity)).ne' (prod_pos (fun e _ => ha e)).ne',
    log_prod _ _ (fun _ _ => by positivity),log_prod _ _ (fun e _ => (ha e).ne'),
    log_prod _ _ (fun _ _ => by positivity)]
  simp only [log_pow,places]
  unfold out at *
  linarith only [hh,hk,hu]

end RenewableSelfRevision.Supply.Euler
