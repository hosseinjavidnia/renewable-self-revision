import RenewableSelfRevision.HistoricalFamilyAudit.Delay

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Balance
open HistoricalDynamics
open scoped Classical
variable {Z I J : Type*} {z : ℕ → Z} {H : ℕ}

/-- Mode 0 is installed. Mode (k+1) operates at step k. Only one match
per demand is required, at any time within that epoch. -/
structure Attendance (z : ℕ → Z) (H : ℕ) where
  m : ℕ → Z
  installed : m 0 = z 0
  changes : ∀ i,z (i+1) ≠ z i
  visit : ∀ n,∃ k, n*H ≤ k ∧ k < (n+1)*H ∧ m (k+1) = z (n+1)

namespace Attendance
variable (a : Attendance z H)

def first := Nat.find (a.visit 0)

theorem when : a.first < H ∧ a.m (a.first+1) = z 1 ∧
    ∀ k < a.first, a.m (k+1) ≠ z 1 := by
  obtain ⟨_,hk,hm⟩ := Nat.find_spec (a.visit 0)
  have hk' : a.first < H := by change a.first < 1 * H at hk; simpa only [one_mul] using hk
  refine ⟨hk',hm,fun k h he => Nat.find_min (a.visit 0) h ?_⟩
  exact ⟨by simp,lt_trans h hk,he⟩

theorem interval {D : ℕ → ℝ} {fee : ℝ} (hd : Monotone D)
    (pay : ∀ k,a.m (k+1) ≠ a.m k → D k + fee ≤ D (k+1))
    (i j : ℕ) (h : i ≤ j) (hne : a.m j ≠ a.m i) :
    D i + fee ≤ D j := by
  induction j,h using Nat.le_induction with
  | base => exact (hne rfl).elim
  | succ j h ih =>
    by_cases he : a.m (j+1) = a.m j
    · exact (ih (he ▸ hne)).trans (hd (Nat.le_succ j))
    exact (add_le_add_right (hd h) _).trans (pay j he)

/-- Adjacent matches determine disjoint intervals. This allows switches
ahead of a demand and more than one switch within any single epoch. -/
theorem mandatory {D : ℕ → ℝ} {fee : ℝ} (hd : Monotone D) (hzero : D 0=0)
    (pay : ∀ k,a.m (k+1) ≠ a.m k → D k + fee ≤ D (k+1))
    (n : ℕ) : n*fee ≤ D (n*H) := by
  have he (k : ℕ) : ∃ t ≤ k*H, a.m t=z k ∧ k*fee ≤ D t := by
    induction k with
    | zero => exact ⟨0,by simp,a.installed,by simp [hzero]⟩
    | succ k ih =>
      obtain ⟨t,ht,hm,hf⟩ := ih
      obtain ⟨u,hu,hu',hv⟩ := a.visit k
      have hp := a.interval hd pay t (u+1) (by omega) (by rw [hm,hv]; exact a.changes k)
      exact ⟨u+1,hu',hv,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨t,ht,_,hf⟩ := he n
  exact hf.trans (hd ht)

end Attendance

/-- D is the cumulative debit. Post 0 is stock before the first charge.
Pre k is stock after paying the charge but before operating at k. -/
structure Journal (a : Attendance z H) (cap net : ℝ) where
  D : ℕ → ℝ
  mono : Monotone D
  zero : D 0=0
  pre : ℕ → ℝ
  post : ℕ → ℝ
  start : post 0 ≤ cap
  legal : ∀ k,0 ≤ post k
  paid : ∀ k,pre k + D (k+1) ≤ post k + D k
  gain : ∀ k,post (k+1) ≤ pre k + max net 0
  dry : ∀ k < H,a.m (k+1) ≠ z 1 → post (k+1) ≤ pre k

namespace Journal
variable {a : Attendance z H} {cap net fee : ℝ} (t : Journal a cap net)

theorem before : t.pre a.first + t.D (a.first+1) ≤ cap := by
  have he (k : ℕ) (hk : k ≤ a.first) : t.post k + t.D k ≤ cap := by
    induction k with
    | zero => simpa [t.zero] using t.start
    | succ k ih =>
      have hh := t.dry k (lt_trans (Nat.lt_of_succ_le hk) a.when.1) (a.when.2.2 k hk)
      linarith [ih (by omega),t.paid k]
  exact (t.paid _).trans (he _ le_rfl)

theorem average (pay : ∀ n : ℕ,n*fee ≤ t.D (n*H)) : fee ≤ H * max net 0 := by
  have h (k : ℕ) : t.post (k+1)+t.D (k+1) ≤ t.post k+t.D k + max net 0 := by
    linarith [t.gain k,t.paid k]
  by_contra! hneg
  obtain ⟨n,hn⟩ := exists_nat_gt (cap/(fee-H*max net 0))
  rw [div_lt_iff₀ (sub_pos.mpr hneg)] at hn
  have hh := driftBound (x:=fun k => t.post k+t.D k) h (n*H)
  rw [t.zero,Nat.cast_mul] at hh
  linarith [t.start,t.legal (n*H),pay n]

def Switch (t : Journal a cap net) (fee : ℝ) :=
  ∀ k,a.m (k+1) ≠ a.m k → t.D k+fee ≤ t.D (k+1)

theorem switch (h : t.Switch fee) :
    t.pre a.first+fee ≤ cap ∧ fee ≤ H*max net 0 := by
  have hh := a.interval t.mono h 0 (a.first+1) (Nat.zero_le _)
    (by rw [a.installed,a.when.2.1]; exact a.changes 0)
  exact ⟨by linarith [t.zero,t.before],t.average (a.mandatory t.mono t.zero h)⟩

theorem insult (ht : 0 < H) (h : ∀ n,t.D (n*H)+fee ≤ t.D (n*H+1)) :
    t.pre a.first+fee ≤ cap ∧ fee ≤ H*max net 0 := by
  constructor
  · have hh := h 0
    rw [zero_mul,t.zero] at hh
    linarith [t.before,t.mono (Nat.succ_le_succ (Nat.zero_le a.first))]
  apply t.average
  intro n
  induction n with
  | zero => simp [t.zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    have hm := t.mono (show n*H+1 ≤ (n+1)*H by rw [Nat.succ_mul];omega)
    linarith [h n]
end Journal

/-- No switch-timing convention is required beyond local charging and
one compatible visit per epoch. -/
theorem mandatory_visit (p : Balance I J) (s : Supply I J) (a : Attendance z p.H)
    (w : Journal a p.E (s.g-p.μ)) (q : ∀ i,Journal a (p.Q i) (s.a i))
    (u : ∀ j,Journal a (p.U j) (s.b j))
    (hw : w.Switch p.ρ)
    (hq : ∀ i n,(q i).D (n*p.H)+p.d i ≤ (q i).D (n*p.H+1))
    (hu : ∀ j,(u j).Switch (p.r j))
    (ready : p.μ < w.pre a.first ∧ (∀ i,0 < (q i).pre a.first) ∧
      ∀ j,0 ≤ (u j).pre a.first)
    (ha : ∀ i,0 ≤ s.a i) (hb : ∀ j,0 ≤ s.b j) :
    p.startup ∧ p.renewable s := by
  obtain ⟨he,hg⟩ := w.switch hw
  have hq' i := (q i).insult p.time (hq i)
  have hu' j := (u j).switch (hu j)
  refine ⟨⟨by linarith [ready.1],fun i => ?_,fun j => ?_⟩,?_,fun i => ?_,fun j => ?_⟩
  · linarith [ready.2.1 i,(hq' i).1]
  · linarith [ready.2.2 j,(hu' j).1]
  · rcases le_total (s.g-p.μ) 0 with h|h
    · rw [max_eq_right h,mul_zero] at hg
      exact (not_lt.mpr hg p.toll).elim
    simpa [max_eq_left h] using hg
  · simpa [max_eq_left (ha i)] using (hq' i).2
  · simpa [max_eq_left (hb j)] using (hu' j).2

/-- If all mismatching epochs may be skipped, nonpositive yield alone
does not force a fee. Hold a constant mode; a unit reserve earns no
net increment and no debit. -/
theorem skip :
    ∃ (z m : ℕ → Bool) (x D : ℕ → ℝ),
      (∀ j,z (j+1) ≠ z j) ∧ m 0=z 0 ∧
      (∀ k, m (k+1) ≠ m k → D k+1 ≤ D (k+1)) ∧
      (∀ k, 0 < x k ∧ x (k+1)+D (k+1) ≤ x k+D k) ∧
      (∀ n, D n = 0) ∧ ¬(∃ k < 1,m (k+1)=z 1) := by
  obtain ⟨z,hz,ha⟩ := alternate (show false ≠ true by decide)
  refine ⟨z,fun _ => false,fun _ => 1,fun _ => 0,ha,hz.symm,by simp,by simp,by simp,?_⟩
  have h := ha 0
  rw [hz] at h
  simp [Ne.symm h]

end RenewableSelfRevision.HistoricalFamilyAudit.Balance
