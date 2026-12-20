import RenewableSelfRevision.HistoricalFormation.Random

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open Finset Filter Topology
open scoped Classical

variable {S : Type} [Fintype S] (P : S → S → ℝ) (u : S → ℝ)

def mean (x : S) := ∑ y, P x y * u y
def weight (x : S) (B : Finset S) := ∑ y ∈ B, P x y

theorem floor {x : S} {c : ℝ} (hP : ∀ i j, 0 ≤ P i j) (hu : ∀ j, 0 ≤ u j)
    (B : Finset S) (h : ∀ j ∈ B, c ≤ u j) :
    c * weight P x B ≤ mean P u x := by
  rw [weight,mul_sum,mean]
  apply le_trans (b := ∑ y ∈ B, P x y * u y)
  · exact sum_le_sum (fun y hy => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h y hy) (hP x y))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun y _ _ => mul_nonneg (hP x y) (hu y))

theorem ranks {A : Finset S} {k : S → ℕ} {t e : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hu : ∀ j, 0 ≤ u j)
    (h0 : ∀ x ∈ A, k x = 0 → t ≤ u x) (ht : t ≤ 1) (he : 0 ≤ e)
    (h : ∀ x ∈ A, 0 < k x → mean P u x = u x ∧
      1-e ≤ weight P x (A.filter (fun y => k y < k x))) :
    ∀ x ∈ A, t - k x * e ≤ u x := by
  intro x hx
  by_cases hk : k x = 0
  · simpa only [hk,Nat.cast_zero,zero_mul,sub_zero] using h0 x hx hk
  let c := t - (k x - 1:ℕ) * e
  have hc : c ≤ 1 := by unfold c; nlinarith [Nat.cast_nonneg (α:=ℝ) (k x-1)]
  have heq : t - k x * e = c-e := by
    unfold c
    rw [Nat.cast_sub (by omega : 1 ≤ k x),Nat.cast_one]
    ring
  rw [heq]
  by_cases hneg : c < 0
  · linarith [hu x]
  obtain ⟨hm,hk'⟩ := h x hx (Nat.pos_of_ne_zero hk)
  rw [← hm]
  apply le_trans _ (floor P u hP hu (A.filter (fun y => k y < k x)) (c:=c) ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hk' (le_of_not_gt hneg)]
  intro y hy
  obtain ⟨hy,hl⟩ := mem_filter.mp hy
  apply le_trans _ (ranks hP hu h0 ht he h y hy)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : k y ≤ k x-1)) he) _
termination_by x => k x

theorem retries {m v p c w : ℝ} (hm : m ≤ 1) (hc : 0 < c) (hp : c ≤ p)
    (h : p*(1-w)+(1-p)*(m-w) ≤ m) (hv : m-w ≤ v) :
    1-w/c-w ≤ v := by
  have hi : c*(1-m) ≤ w := by nlinarith
  have hh := (le_div_iff₀ hc).mpr (show (1-m)*c ≤ w by linarith)
  linarith

theorem reliable {v w : ℕ → ℝ} {c : ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hl : ∀ᶠ i in atTop, 1-w i/c-w i ≤ v i) (hu : ∀ i, v i ≤ 1) :
    Tendsto v atTop (𝓝 1) := by
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hw.div_const c)).sub hw
  simp only [zero_div,sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds hl (Eventually.of_forall hu)

end RenewableSelfRevision.HistoricalFormation
