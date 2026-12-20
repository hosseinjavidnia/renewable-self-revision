import RenewableSelfRevision.GraphAudit.Bottom
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

def spread (d L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + L * spread d L n) / d

theorem descend (hg : reachable R s k) (r : S) (E : ℕ)
    {d L : ℝ} (hd : d ≤ 1) (hm : ∀ x, Good E x → d ≤ mass R s r k E x)
    (hu : cap k (Fintype.card S) ≤ L)
    (n : ℕ) {a : State S} (ha : Good E a)
    (hx : mass R s r k E a - d ≤ k.exit * spread (floor k) L n)
    (hy : left E a ≤ Fintype.card S + 1 + E - n) :
    ∃ b : State S, Good E b ∧ mass R s r k E b - d ≤ k.exit * spread (floor k) L (n+1) ∧
      left E b ≤ Fintype.card S + 1 + E - (n+1) := by
  let f := mass R s r k E
  have ht := floor_positive hg.1
  have hL : 0 < L := (rate_pos k s).trans_le hu
  by_cases hn : ready E a
  · have hl : left E a = 0 := by simp [left,hn.1,hn.2.1,hn.2.2]
    -- Early termination is handled by padding at the target.
    have hi : floor k ≤ L := by
      refine le_trans ?_ hu
      have hw : floor k ≤ k.start := min_le_left _ _
      have := k.hg
      have := k.hl
      have := k.hi
      have := k.hc
      have := k.he
      unfold cap
      exact hw.trans (by
        repeat' first | exact le_rfl | refine le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    refine ⟨a,ha,?_,by rw [hl]; omega⟩
    rw [spread,← mul_div_assoc,le_div_iff₀ ht]
    have hpos := sub_nonneg.mpr (hm a ha)
    have h1 := mul_le_mul_of_nonneg_left hx hL.le
    have h2 := mul_le_mul_of_nonneg_left hi hpos
    nlinarith [k.he]
  obtain ⟨j,hj,hf,hb⟩ := toward k hg.2 r ha hn
  refine ⟨move s a j,safe ha hj,?_,by omega⟩
  rw [spread,← mul_div_assoc,le_div_iff₀ ht,mul_comm _ (floor k)]
  have he := charge ha hn hj hf hd hm
  have ht' := mul_le_mul hu hx (sub_nonneg.mpr (hm a ha)) hL.le
  exact he.trans ((add_le_add le_rfl ht').trans (le_of_eq (by ring)))

theorem linear (hg : reachable R s k) (r : S) (E : ℕ) {L : ℝ}
    (hu : cap k (Fintype.card S) ≤ L) (x : State S) (hc : Good E x) :
    1 - mass R s r k E x ≤ k.exit * spread (floor k) L (Fintype.card S + 1 + E) := by
  let f := mass R s r k E
  obtain ⟨i,hi,hm⟩ := bottom f E
  have hd := (interval_mass R s r k E i).2
  let N := Fintype.card S + 1 + E
  have steps (n : ℕ) : ∃ a : State S, Good E a ∧
      f a - f i ≤ k.exit * spread (floor k) L n ∧ left E a ≤ N-n := by
    induction n with
    | zero =>
      refine ⟨i,hi,by simp [spread],?_⟩
      unfold left N
      omega
    | succ n ih =>
      obtain ⟨a,ha,hx,hy⟩ := ih
      exact descend hg r E hd hm hu n ha hx hy
  obtain ⟨a,ha,hx,hy⟩ := steps N
  rw [Nat.sub_self] at hy
  have ht : ready E a := by
    unfold left at hy
    refine ⟨eq_univ_of_card _ ?_,?_,?_⟩
    · have h := card_le_univ a.active
      omega
    · cases h : a.installed <;> simp [h] at hy ⊢
    · unfold Good at ha
      omega
  have ht' : 1 ≤ f a := by
    have h := le_mass R s r k E 0 a
    rwa [curve,if_pos ht] at h
  exact le_trans (sub_le_sub ht' (hm x hc)) hx

end RenewableSelfRevision.GraphAudit
