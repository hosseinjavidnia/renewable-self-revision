import RenewableSelfRevision.HistoricalTransitionAudit.Prefixes

namespace RenewableSelfRevision.HistoricalTransitionAudit.Counts
open HistoricalDynamics.Token

def events (p μ n : ℕ) : ∀ {k : ℕ},(Fin k → Fin 3) → Fin 3 → List Event
  | 0,_,_ => []
  | _+1,w,c => epoch p μ n c (w 0) ++ events p μ n (Fin.tail w) (w 0)

theorem agree (p μ n : ℕ) (hm : μ≤2) (hn : 3≤n) {k : ℕ} (w : Fin k → Fin 3)
    (e q : ℕ) (c : Fin 3) (he : 0<e) (hE : e≤12) (hq : 0<q) (hQ : q≤6) :
    accepts p μ (n+1) w e c = 1 ↔ ∃ y, Executes ⟨e,q,c⟩ (events p μ n w c) y := by
  induction k generalizing e q c with
  | zero => simp [events,accepts,Executes,Live,he,hq]
  | succ k ih =>
    rw [accepts,step,events]
    simp only [join,debit p μ n e q c _ hm hn hE hq hQ]
    split
    next ht =>
      rw [ih _ (next p μ (n+1) e c (w 0)) (min 6 (q+(n+1))-4) _
        (by unfold next; omega) (by unfold next; omega) (by omega) (by omega)]
      simp [ht]
    next ht => simp [ht]

theorem universal (p μ n : ℕ) (hp : 2≤p) (hp' : p≤7) (hm : μ≤2) (hn : 3≤n) :
    (∀ k (w : Fin k → Fin 3), ∃ y, Executes ⟨12,1,0⟩ (events p μ n w 0) y) ↔
    p≤(n+1)*(2-μ) := by
  change (∀ k (w : Fin k → Fin 3), ∃ y, Executes ⟨12,1,((0:Fin 3):ℕ)⟩ (events p μ n w 0) y) ↔ _
  simp_rw [←agree p μ n hm hn _ 12 1 0 (by decide) (by decide) (by decide) (by decide)]
  constructor
  · intro hu
    by_contra! h
    have hu' (k : ℕ) (e : ℕ) (c : Fin 3) (hc : c=0 ∨ c=2)
        (he : ∀ w : Fin k → Fin 3, accepts p μ (n+1) w e c = 1) : k ≤ e := by
      induction k generalizing e c with
      | zero => omega
      | succ k ih =>
        let z : Fin 3 := if c=0 then 2 else 0
        have hz : z=0 ∨ z=2 := by unfold z; split <;> simp
        have hr : price p c z=p := by
          unfold z
          rcases hc with rfl|rfl <;> exact rfl
        have hb (w : Fin k → Fin 3) := he (Fin.cons z w)
        simp only [accepts,Fin.cons_zero,Fin.tail_cons,step,hr] at hb
        by_cases hg : μ+p<e
        · simp only [hg,if_true] at hb
          have hs := ih _ z hz hb
          unfold next at hs
          rw [hr] at hs
          omega
        · have hs := hb (fun _ => 0)
          simp [hg] at hs
    have hh := hu' 13 12 0 (Or.inl rfl) (hu 13)
    omega
  · intro h k w
    generalize (0 : Fin 3) = c
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      have hr : price p c (w 0) ≤ p := by unfold price; split_ifs <;> omega
      have hh : next p μ (n+1) 12 c (w 0)=12 := by unfold next; omega
      rw [accepts,step,if_pos (by omega),hh]
      apply ih

def admitted : ℕ :=
  ∑ e : Fin 12, ∑ _q : Fin 6, ∑ c : Fin 3, ∑ _z : Fin 3, ∑ m : Fin 4, ∑ d : Fin 3,
    if (m:ℕ)+price 6 c d < e.val+1 then (1:ℕ) else 0

theorem admissible (e : Fin 12) (q : Fin 6) (c z : Fin 3) (m : Fin 4) (d : Fin 3) :
    Allowed ⟨e.val+1,q.val+1,c⟩ (.step (m+price 6 c d) d z) ↔ (m:ℕ)+price 6 c d < e.val+1 :=
  ⟨fun h => h.2.2,fun h => ⟨Nat.succ_pos _,Nat.succ_pos _,h⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem tally : 12*6*3*3*4*3=7776 ∧ admitted=5364 := by decide +kernel

end RenewableSelfRevision.HistoricalTransitionAudit.Counts
