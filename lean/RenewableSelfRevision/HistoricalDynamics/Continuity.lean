import RenewableSelfRevision.HistoricalDynamics.Policy

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Network
open Filter Topology Finset
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (N : Network S A)

inductive Corridor : S → Prop where
  | safe (x : S) (hx : x ∈ N.K (Fintype.card S)) : Corridor x
  | extend (x : S) (a : A) (y : S) (hy : 0 < N.P x a y) (t : Corridor y) : Corridor x

theorem hitReachable (π : Policy S A) (n : ℕ) (h : List S) (x : S)
    (hp : 0 < N.hit π n h x) : N.Corridor x := by
  induction n generalizing h x with
  | zero =>
    rw [hit] at hp
    split at hp
    · exact .safe x ((N.stabilized x).mp (by assumption))
    · exact (lt_irrefl _ hp).elim
  | succ n ih =>
    rw [hit] at hp
    split at hp
    · exact .safe x ((N.stabilized x).mp (by assumption))
    by_contra ht
    apply hp.not_ge
    apply Finset.sum_nonpos
    intro y _
    rcases (N.pos x (π h x) y).eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_nonpos_of_nonneg_of_nonpos hz.le (le_of_not_gt (fun hy =>
      ht (.extend x _ y hz (ih _ _ hy))))

theorem positive_iff (x : S) : 0 < N.v x ↔ N.Corridor x := by
  constructor
  · intro hp
    obtain ⟨r,hr,h1,hg⟩ := N.uniformGap le_rfl
    obtain ⟨j,hj⟩ := ((N.reachLimit hr.le h1 hg [] x).eventually (lt_mem_nhds hp)).exists
    exact N.hitReachable _ _ _ _ hj
  · intro h
    induction h with
    | safe x hx => rw [(N.stabilized _).mpr hx]; exact zero_lt_one
    | extend x a y hy _ ih =>
      have hh := single_le_sum (f := fun z => N.P x a z * N.v z)
        (fun z _ => mul_nonneg (N.pos _ _ z) (N.bounded z).1) (mem_univ y)
      exact (mul_pos hy ih).trans_le (hh.trans ((N.rowBest _ _ _).trans (N.fixed x).ge))

theorem emptyTail (he : ∀ x, N.v x ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ π k h x, N.life π (k * Fintype.card S) h x ≤ r^k := by
  obtain ⟨r,hr,h1,hg⟩ := N.uniformGap le_rfl
  refine ⟨r,hr,h1,?_⟩
  intro π k h x
  have hn : N.hit π (k * Fintype.card S) h x ≤ 0 := by
    by_contra! h'
    have hc := N.hitReachable _ _ _ _ h'
    have no (s : S) (hs : N.Corridor s) : False := by
      induction hs with
      | safe s hs => exact he _ ((N.stabilized _).mpr hs)
      | extend _ _ _ _ _ ih => exact ih
    exact no _ hc
  linarith [N.blocks π hr.le hg k h x]

omit [Fintype A] [Nonempty A] in
theorem stationaryFlow (F : S → S → ℝ)
    (h : ∀ x, (∑ y, F x y) = ∑ y, F y x) (q : S → ℝ) (s d : S → S → ℝ)
    (inc : ∀ x y, q y - q x = s x y - d x y) :
    (∑ x, ∑ y, F x y * s x y) = ∑ x, ∑ y, F x y * d x y := by
  have hh : (∑ x, ∑ y, F x y * q y) = ∑ x, ∑ y, F x y * q x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul, ← Finset.sum_mul,h x]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← inc, mul_sub, Finset.sum_sub_distrib, hh, sub_self]

end RenewableSelfRevision.HistoricalDynamics.Network
