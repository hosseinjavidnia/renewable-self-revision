import RenewableSelfRevision.SupplyAudit.EnvelopeService

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

theorem sandwich (hL : ∀ i, D.b ≤ (D.K *ᵥ 1) i)
    (hd : ∀ n, 0 ≤ D.d n) (he : ∀ n, D.d n ≤ 1) (n h : ℕ) (hm : h ≤ D.M) :
    D.live.greedy n h ≤ D.greedy n h ∧ D.greedy n h ≤ D.optimal n h ∧
    D.optimal n h ≤ D.cap n h := by
  induction n generalizing h with
  | zero => simp [greedy,optimal,cap]
  | succ n ih =>
    have hp := sub_nonneg.mpr D.hu.2
    have hu := D.hu.1
    have hb := D.hb.le
    have bn := pow_nonneg hb n
    have hg : h-1 ≤ D.M := by omega
    have ha {a : ℕ} (ha : a ≤ D.M) := D.fill_le (fun j hj => (ih j hj).1) ha
    have ht {a : ℕ} (ha : a ≤ D.M) := D.fill_le (fun j hj => (ih j hj).2.1) ha
    have hc {a : ℕ} (ha : a ≤ D.M) := D.fill_le (fun j hj => (ih j hj).2.2) ha
    have l (i : S) : D.live.offerValue n (D.live.greedy n) h i ≤
        D.offerValue n (D.greedy n) h i := by
      simp only [offerValue,draw,bypass,live_fill]
      split
      · exact mul_le_mul_of_nonneg_left (ha hm i) hb
      exact add_le_add (monotone_vec D.nn (ha hg) i) (mul_le_mul_of_nonneg_left (hd n i) bn)
    have g (i : S) : D.offerValue n (D.greedy n) h i ≤
        D.offerValue n (D.optimal n) h i := by
      simp only [offerValue,draw,bypass]
      split
      · exact mul_le_mul_of_nonneg_left (ht hm i) hb
      exact add_le_add (monotone_vec D.nn (ht hg) i) le_rfl
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
    · simp only [greedy]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ha hm i) hb) hp) (mul_le_mul_of_nonneg_left (l i) hu)
    · simp only [greedy,optimal]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ht hm i) hb) hp)
        (mul_le_mul_of_nonneg_left ((g i).trans (le_max_right ..)) hu)
    have hh : D.bypass (D.optimal n) h i ≤ D.passive (D.cap n) h i :=
      mul_le_mul_of_nonneg_left (hc hm i) hb
    have hh' := hh.trans (D.prefer hL n h hm i)
    have hk : D.offerValue n (D.optimal n) h i ≤ D.call (D.cap n) h i + D.b^n := by
      rw [←call_eq D n]
      simp only [offerValue]
      split
      · exact le_add_of_le_of_nonneg hh bn
      have hv : D.b^n * D.d n i ≤ D.b^n := mul_le_of_le_one_right bn (he n i)
      have hd' : D.live.draw n (D.cap n) h i = (D.K *ᵥ D.fill (D.cap n) (h-1)) i := by
        rw [draw,live_fill]
        simp [live]
      rw [hd',draw]
      exact add_le_add (monotone_vec D.nn (hc hg) i) hv
    have hc' := add_le_add (mul_le_mul_of_nonneg_left hh hp)
      (mul_le_mul_of_nonneg_left (max_le (le_add_of_le_of_nonneg hh' bn) hk) hu)
    rw [propagate]
    refine hc'.trans ?_
    change _ ≤ (1-D.u)*D.passive (D.cap n) h i + D.u * D.call (D.cap n) h i + D.b^n * 1
    linarith only [mul_le_of_le_one_left bn D.hu.2]

theorem bounds {ν : S → ℝ} (hν : 0 ≤ ν) (hL : ∀ i, D.b ≤ (D.K *ᵥ 1) i)
    (hd : ∀ n, 0 ≤ D.d n) (he : ∀ n, D.d n ≤ 1) (n h : ℕ) (hm : h ≤ D.M) :
    ν ⬝ᵥ D.live.greedy n h ≤ ν ⬝ᵥ D.greedy n h ∧
    ν ⬝ᵥ D.greedy n h ≤ ν ⬝ᵥ D.optimal n h ∧
    ν ⬝ᵥ D.optimal n h ≤ ν ⬝ᵥ D.live.greedy n h +
      exits D.b (fun m => ν ⬝ᵥ D.live.greedy m h) n := by
  obtain ⟨h1,h2,h3⟩ := D.sandwich hL hd he n h hm
  have p {a b : S → ℝ} (hab : a ≤ b) : ν ⬝ᵥ a ≤ ν ⬝ᵥ b :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hν i)
  refine ⟨p h1,p h2,(p h3).trans_eq ?_⟩
  rw [cap,Pi.add_apply,Finset.sum_apply,dotProduct_add,dotProduct_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by
    rw [Pi.smul_apply,dotProduct_smul,smul_eq_mul,mul_comm])

end RenewableSelfRevision.Supply.Lane
