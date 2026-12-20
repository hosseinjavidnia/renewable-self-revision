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

def Gap (p : ℕ → ℝ) :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ,
    Z M R o p n / M.eigen.root^n ≤ c * exp (-d*n)

omit [Fintype V] in
theorem gap_of_affine (h : Formation p κ γ) {s c d : ℝ}
    (_hc : 0 < c) (hd : 0 < d) (hs : Summable (fun B : ℕ => p B * exp (s*B)))
    (hu : ∀ B n : ℕ, normalized M R o B n ≤ c * exp (s*B + -d*n)) :
    Gap M R o p := by
  let a := (∑' B : ℕ, p B * exp (s*B))*c
  refine ⟨max 1 a,d,lt_max_of_lt_left zero_lt_one,hd,fun n => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  unfold a
  rw [←normalized_mix,mul_assoc,←hs.tsum_mul_right]
  refine (h.finite (service M R o) n).tsum_le_tsum (fun B => ?_) (hs.mul_right _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hu B n).trans_eq ?_) (h.nn _)
  rw [exp_add]
  ring

omit [Fintype V] in
theorem cut_gap (h : Formation p κ γ) (hf : ¬R.Cut) : Gap M R o p := by
  obtain ⟨C,d,hC,hd,hu⟩ := R.failure_exponential hf
  have hp := zero_lt_one.trans_le M.distortion_ge
  refine gap_of_affine M R o h (s:=0) (mul_pos hp (zero_lt_one.trans_le hC)) hd
    (by simpa using h.summable) ?_
  intro B n
  rw [zero_mul,zero_add,mul_assoc]
  exact (M.mass_shadow M.eigen.law (i:=o) (z:=o) (fun _ => rfl) _ n).2.trans
    (mul_le_mul_of_nonneg_left (hu B o _ n) hp.le)

theorem Formation.exp_moment (h : Formation p κ γ) (hg : 1 ≤ γ) {s : ℝ}
    (hs : 0 < s) (hk : s < κ) : Summable (fun B : ℕ => p B * exp (s*B)) := by
  apply Summable.of_norm_bounded_eventually (h.price hk)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1:ℕ)] with B hB
  have hh : (B:ℝ) ≤ (B:ℝ)^γ := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le
      (show 1 ≤ (B:ℝ) by exact_mod_cast hB) hg
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.nn B) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hs.le)) (h.nn B)

theorem mean_gap (h : Formation p κ γ) (hg : 1 ≤ γ) (l : R.Label o)
    (hl : 0 < drift M R o l) : Gap M R o p := by
  let Q := R.lifted o
  let Y := net (R.lists o l)
  obtain ⟨s,⟨hs,C,hC,hh⟩,hp,hk⟩ := ((Perron.Block.normalized_loss Y (R.start o) Q hl).and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds h.scale)))).exists
  let d := -(Perron.Block.ofLaw Q).pressure Y (-s)
  have hd : 0 < d := neg_pos.mpr (exp_lt_one_iff.mp hs)
  have hD := zero_lt_one.trans_le M.distortion_ge
  refine gap_of_affine M R o h (mul_pos hD (zero_lt_one.trans_le hC)) hd
    (h.exp_moment hg hp hk) ?_
  intro B n
  let F := (histories A n).filter (R.paid B o (fun _ => B))
  have hw (w) (hm : w ∈ F) := (mem_histories ..).mp (mem_filter.mp hm).1
  have hs' := M.shadow_upper o n F hw
  rw [sum_congr rfl (fun w _ => R.weight_start o w)] at hs'
  have hu := hh B (R.start o) n F hw (fun w hm h' =>
    inherited_use_bound M R o l B (Nat.cast_nonneg _) w ((weightPath_pos ..).mp h')
      (mem_filter.mp hm).2)
  rw [normalized,div_le_iff₀ (pow_pos M.eigen.pos n)]
  refine hs'.trans ((mul_le_mul_of_nonneg_left hu
    (mul_nonneg hD.le (pow_pos M.eigen.pos n).le)).trans_eq ?_)
  unfold d
  rw [neg_neg,mul_comm (n:ℝ)]
  ring

theorem failed_mean (h : Formation p κ γ) (hg : 1 ≤ γ) (hf : ¬Passing M R o) :
    Gap M R o p ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ B, 0 ≤ B →
      Block.factor (survival M R o B) / M.eigen.root ≤ r := by
  refine ⟨?_,uniform_loss M R o hf⟩
  by_cases hc : R.Cut
  · obtain ⟨l,hl⟩ := not_forall.mp (fun h' => hf ⟨hc,h'⟩)
    exact mean_gap M R o h hg l (lt_of_not_ge hl)
  exact cut_gap M R o h hc

theorem bounded (h : Formation p κ γ) (hc : R.Cut)
    (hw : ∀ l, ¬positiveCircuit (R.lifted o) (net (R.lists o l))) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ,
      c*M.eigen.root^n ≤ Z M R o p n ∧ Z M R o p n ≤ d*M.eigen.root^n := by
  obtain ⟨B,hB,hp⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (bounded_identity M R o hc hw)).and h.pos).exists
  obtain ⟨d,hd,hu⟩ := h.ceiling (service M R o)
  refine ⟨_,d,mul_pos hp (inv_pos.mpr (zero_lt_one.trans_le M.distortion_ge)),hd,fun n => ?_⟩
  have hl := h.one_size (service M R o) n B
  rw [normalized_mix,normalized,hB n] at hl
  have hh := M.shadow_lower o n (histories A n) (fun w => (mem_histories n w).mp)
  rw [M.eigen.law.totalPath,mul_one] at hh
  have ht := hu n
  rw [normalized_mix] at ht
  exact ⟨(le_div_iff₀ (pow_pos M.eigen.pos n)).mp
    ((mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos M.eigen.pos n)).mpr hh) hp.le).trans hl),
    (div_le_iff₀ (pow_pos M.eigen.pos n)).mp ht⟩

end RenewableSelfRevision.Size

