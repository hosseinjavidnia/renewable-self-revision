import RenewableSelfRevision.HistoricalSignalAudit.Invariant
import RenewableSelfRevision.HistoricalCore.S012_009

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Bursts
open Set MeasureTheory Real HistoricalCore Slots
open scoped ENNReal Classical

def next (u d : ℝ) (i : ℕ) := if Even i then u else d
def rival (v : ℝ) (i : ℕ) := if Even i then 0 else v

theorem burst {u d v T c B : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hv : 0 ≤ v) (ht : 0 < T) (hc : 0 < c) :
    ∃ n : ℕ, B < n*c ∧
      0 < (races (fun i : Fin n => next u d i) (fun i => rival v i)).real
        (wins (fun i : Fin n => rival v i) T) ∧
      ∀ w ∈ wins (fun i : Fin n => rival v i) T,
        (∀ i,0 < (w i).1 ∧ (0 < rival v i → (w i).1 < (w i).2)) ∧ ∑ i,(w i).1 < T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/c)
  refine ⟨n,(div_lt_iff₀ hc).mp hn,?_,fun _ hw => enough _ _ ht hw⟩
  apply Slots.positive _ _ _ _ _ ht
  · intro i
    unfold next
    split <;> assumption
  intro i
  unfold rival
  split <;> simp [hv]

theorem finite {n : ℕ} {W F : ℕ → ℝ} {c : ℝ}
    (h : ∀ i < n,W (i+1) ≤ W i + F i - c)
    (hn : 0 ≤ W n) : n*c ≤ W 0 + ∑ i ∈ Finset.range n,F i := by
  suffices hh : W n + n*c ≤ W 0 + ∑ i ∈ Finset.range n,F i by linarith
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem conflict {u d v T c B : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hv : 0 ≤ v) (ht : 0 < T) (hc : 0 < c) :
    ¬∀ n : ℕ,∀ᵐ w ∂(races (fun i : Fin n => next u d i) (fun i => rival v i)),
      ((∀ i : Fin n,0 < (w i).1 ∧ (0 < rival v i → (w i).1 < (w i).2)) ∧ ∑ i,(w i).1 < T) →
      ∃ W F : ℕ → ℝ, W 0 + ∑ i ∈ Finset.range n,F i ≤ B ∧
        (∀ i < n,W (i+1) ≤ W i + F i - c) ∧ 0 ≤ W n := by
  intro h
  obtain ⟨n,hn,hp,hw⟩ := burst (B:=B) hu hd hv ht hc
  suffices hz : races (fun i : Fin n => next u d i) (fun i => rival v i)
      (wins (fun i : Fin n => rival v i) T)=0 by
    simp [measureReal_def,hz] at hp
  apply measure_mono_null _ (ae_iff.mp (h n))
  intro w hwin hk
  obtain ⟨W,F,hb,hs,hw'⟩ := hk (hw w hwin)
  exact hn.not_ge ((finite hs hw').trans hb)

theorem packet {c : ℝ} (W F : ℕ → ℝ)
    (hw : 0 ≤ W 0) (h : ∀ i,W i + F i - c ≤ W (i+1)) (hf : ∀ i,c ≤ F i) :
    ∀ n, W 0 ≤ W n ∧ 0 ≤ W n := by
  intro n
  induction n with
  | zero => exact ⟨le_rfl,hw⟩
  | succ n ih => constructor <;> linarith [ih.1,h n,hf n]

end RenewableSelfRevision.HistoricalSignalAudit.Bursts
