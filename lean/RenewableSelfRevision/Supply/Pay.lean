import RenewableSelfRevision.Supply.BinLaw

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {σ : ℕ → X → A} {f : ℕ → ℝ} {K B : ℝ} {n : ℕ}

def total (q : E → ℕ) (c : E → ℕ) := ∑ e, c e * q e
def left (M : Menu S E A J) (c : E → ℕ) (t : J) := ∑ e, c e * M.material e t

theorem cut_total_q {e : E} (hc : 0 < c e) :
    q e + total q (consume c e) = total q c := by
  have he (a) : (if a=e then q a else 0) + consume c e a * q a = c a * q a := by
    conv => rhs; rw [←cut hc a,add_mul,add_comm]
    split <;> simp
  simpa [sum_add_distrib,total] using sum_congr (s₁:=univ) rfl (fun a _ => he a)

theorem cut_left {e : E} (hc : 0 < c e) (t : J) :
    M.material e t + left M (consume c e) t = left M c t := by
  have he (a) : (if a=e then M.material a t else 0) + consume c e a * M.material a t =
      c a * M.material a t := by
    conv => rhs; rw [←cut hc a,Nat.cast_add,add_mul,add_comm]
    split <;> simp
  simpa [sum_add_distrib,left] using sum_congr (s₁:=univ) rfl (fun a _ => he a)

def reserve (L : M.UnitLaw X) (K : ℝ) (N : ℕ) (i : X) (c : E → ℕ) :=
  L.enough i (K*↑(∑ e, c e)) ∧ ∀ t, K*N ≤ L.stock i t + left M c t

theorem ample_left (h : L.Replay K B) (hr : L.reserve K N i c) {e : E} (hc : 0 < c e) :
    L.enough i K := by
  have hh : 1 ≤ ∑ e, c e := hc.trans_le (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ e))
  exact fun t => le_trans (le_mul_of_one_le_right h.nn (by exact_mod_cast hh)) (hr.1 t)

theorem reserve_next (h : L.Replay K B) (hB : 2*K*N ≤ B) {e : E} (hc : 0 < c e)
    (hn : ∑ e, c e ≤ N) (hr : L.reserve K N i c) (he : 0 < L.weight i e j) :
    L.reserve K N j (consume c e) := by
  have hi := ample_left h hr hc
  have ht : K*↑(∑ a, consume c e a) + K = K*↑(∑ a, c a) := by
    rw [←cut_total hc,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn) h.nn
  refine ⟨fun t => L.covered h hi he (by linarith [mul_nonneg h.nn (Nat.cast_nonneg (α:=ℝ) N)]) (ht.le.trans (hr.1 t)),fun t => ?_⟩
  have hl : -K*↑(∑ a, consume c e a) ≤ left M (consume c e) t := by
    rw [Nat.cast_sum,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.bounded a t) (Nat.cast_nonneg _)
  have hk := hr.2 t
  rw [←cut_left hc] at hk
  have ha := h.clip i hi e j he t
  rcases min_choice (L.stock i t + M.material e t) (B-K) with hh|hh <;> rw [hh] at ha <;>
    linarith

theorem funded_mass (h : L.Replay K B) (hB : 2*K*N ≤ B) (hf : 0 ≤ f)
    (τ : ℕ → S → A) {m : ℕ} (ht : ∀ k < n, ∀ i, σ (m+k) i = τ k (L.mode i))
    (hn : ∑ e, c e = n) (hu : n ≤ N) (hr : L.reserve K N i c)
    {C : ℝ} (hh : ∀ j, L.mode j = r → L.enough j (K*N) →
      C ≤ L.run q σ m j (fun k => f (total q c + k))) :
    mass M.toGraph r (fun k => M.select (τ k)) n (L.mode i) c * C ≤ L.run q σ (m+n) i f := by
  induction n generalizing f c i with
  | zero =>
    have hz (a) : c a = 0 := Nat.eq_zero_of_le_zero ((single_le_sum (f:=c)
      (fun j _ => Nat.zero_le _) (mem_univ a)).trans_eq hn)
    rw [mass,Nat.add_zero]
    split
    next he =>
      rw [one_mul]
      simpa [total,hz] using hh i he (fun t => by simpa [left,hz] using hr.2 t)
    rw [zero_mul]
    exact L.run_nn hf
  | succ n ih =>
    rw [mass,sum_mul,Nat.add_succ,run,ht n (by omega)]
    refine sum_le_sum fun e _ => ?_
    by_cases hs : permitted M.toGraph (L.mode i) c e
    · have hp := ample_left h hr hs.2
      rw [if_pos hs,select,hs.1]
      split
      · rw [mul_assoc]
        apply L.single_word h hp hs.1
        intro j hj
        have hmode := (L.faithful i e j hj).2
        rw [hmode]
        apply ih (fun k => hf (q e + k)) (fun k hk => ht k (by omega))
          (Nat.succ.inj ((cut_total hs.2).trans hn)) (by omega)
          (reserve_next h hB hs.2 (hn.le.trans hu) hr hj)
        intro x hx hx'
        simpa [←Nat.add_assoc,cut_total_q (q:=q) hs.2] using hh x hx hx'
      simp
    rw [if_neg hs,zero_mul]
    split
    · exact sum_nonneg fun j _ => mul_nonneg (L.nn i e j)
        (L.run_nn (fun k => hf (q e + k)))
    exact le_rfl

end RenewableSelfRevision.Supply.Menu.UnitLaw
