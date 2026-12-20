import RenewableSelfRevision.Size.Physical

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
open Markov Markov.Law Reserve Transport Perron
variable {S A V : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V]
    (M : Block S A) (R : Routes M.eigen.law V) (o : S)
open Finset

omit [Fintype S] [Nonempty S] in
theorem book_bound (Q : Law S A) {L : S → A → List ℝ} {K : ℝ} (h : boundedLists L K)
    (i : S) (w : List A) (m : ℕ) :
    |((Q.book L i w).take m).sum| ≤ w.length*K := by
  induction w generalizing i m with
  | nil => simp [book]
  | cons a w ih =>
    rw [book,List.take_append,List.sum_append,List.length_cons,Nat.cast_succ]
    exact (abs_add_le ..).trans ((add_le_add (h _ _ _) (ih _ _)).trans_eq (by ring))

theorem linearly_paid (hc : R.Cut) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ w : List A, w.length = n →
      M.eigen.law.admissible o w →
      R.paid (pick Nat.cast r n) o (fun _ => pick Nat.cast r n) w := by
  obtain ⟨K,hK,hl⟩ := finite_lists (R.lists o)
  let r := 2*K
  have hr : 0 < r := by unfold r; positivity
  have ht := pick_grows tendsto_natCast_atTop_atTop hr
  refine ⟨r,hr,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp ht).eventually R.sufficient_eventually]
    with n hn w hw ha
  have hp := Nat.le_ceil (r*n)
  change r*n ≤ (pick Nat.cast r n:ℝ) at hp
  have hB : n*K+n*K ≤ (pick Nat.cast r n:ℝ) := by unfold r at hp;linarith
  apply (R.full_equivalence o hc hn (Nat.cast_nonneg _) w ha).mpr
  intro l
  rw [Pi.zero_apply,sub_zero]
  have hb (m : ℕ) := book_bound (R.lifted o) (hl l) (R.start o) w m
  rw [hw] at hb
  exact funded_of_guard le_rfl ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) hK.le)).trans hB) hB _ hb
    (fun m => (abs_le.mp (hb m)).2)

theorem large_service (hc : R.Cut) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ normalized M R o (pick Nat.cast r n) n := by
  obtain ⟨r,hr,hu⟩ := linearly_paid M R o hc
  refine ⟨r,_,hr,inv_pos.mpr (zero_lt_one.trans_le M.distortion_ge),?_⟩
  filter_upwards [hu] with n hn
  rw [normalized,le_div_iff₀ (pow_pos M.eigen.pos n)]
  have hh := M.shadow_lower o n (histories A n) (fun w => (mem_histories n w).mp)
  rw [M.eigen.law.totalPath,mul_one] at hh
  refine hh.trans_eq ?_
  rw [survival,Block.mass,sum_filter]
  refine sum_congr rfl fun w hw => ?_
  by_cases ha : M.eigen.law.admissible o w
  · rw [if_pos (hn w ((mem_histories ..).mp hw) ha)]
  · have hh' := le_antisymm (le_of_not_gt fun h' => ha ((M.eigen.law.weightPath_pos ..).mp h'))
      (M.eigen.law.weightPath_nn o w)
    simp [M.eigen.telescoping,hh']

theorem Formation.linear (h : Formation p κ γ) (hg : γ < 1) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => -log (p (pick Nat.cast r n)) / n) atTop (𝓝 0) := by
  have hl := h.selected_price tendsto_natCast_atTop_atTop hr
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hg)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := hl.mul ht
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [Function.comp_apply,neg_sub,rpow_sub hp,rpow_one]
  have hu := rpow_pos_of_pos hp γ
  field_simp

theorem mask (h : Formation p κ γ) (hg : γ < 1) (hc : R.Cut) :
    (∀ᶠ n in atTop, 0 < Z M R o p n) ∧
    Tendsto (fun n => -log (Z M R o p n / M.eigen.root^n) / n) atTop (𝓝 0) := by
  obtain ⟨r,c,hr,hc',hl⟩ := large_service M R o hc
  obtain ⟨D,hD,hu⟩ := h.ceiling (service M R o)
  have he : ∀ d, d < 0 → Upper (mix p (normalized M R o)) Nat.cast d := by
    intro d hd
    refine ⟨D,hD,Eventually.of_forall fun n => (hu n).trans ?_⟩
    exact le_mul_of_one_le_right hD.le (Real.one_le_exp_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hd.le (Nat.cast_nonneg _))))
  have hh : ∀ q, 0 < q → Lower (mix p (normalized M R o)) Nat.cast q := by
    intro q hq
    have ht := (h.linear hg hr).sub ((tendsto_natCast_atTop_atTop
      (R := ℝ)).const_div_atTop (log c))
    rw [sub_zero] at ht
    filter_upwards [ht.eventually_lt_const hq,hl,eventually_gt_atTop (0:ℕ),
      (pick_grows tendsto_natCast_atTop_atTop hr).eventually h.pos] with n hn hL hp hP
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hL hP.le).trans (h.one_size
      (service M R o) n _))
    rw [← exp_log hP,← exp_log hc',← exp_add,exp_le_exp]
    rw [← sub_div] at hn
    linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hn]
  obtain ⟨hp,ht⟩ := log_cost tendsto_natCast_atTop_atTop he hh
  refine ⟨?_,by simpa only [normalized_mix] using ht⟩
  filter_upwards [hp] with n hn
  rw [normalized_mix,lt_div_iff₀ (pow_pos M.eigen.pos n),zero_mul] at hn
  exact hn

end RenewableSelfRevision.Size

