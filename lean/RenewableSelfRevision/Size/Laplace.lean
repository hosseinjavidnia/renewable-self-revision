import RenewableSelfRevision.Size.Basic

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

def outside (b : ℕ → ℝ) (ε : ℝ) (n : ℕ) := {B : ℕ | ε ≤ |(B:ℝ)/b n - 1|}

def outsideMass (p : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (ε : ℝ) (n : ℕ) :=
  selected p F n (outside b ε n)

theorem outside_zero : outsideMass p F b 0 = mix p F := by
  funext n
  have he : outside b 0 n = univ := eq_univ_of_forall fun B => abs_nonneg ((B:ℝ)/b n - 1)
  rw [outsideMass,he,selected_univ]

def Upper (Z speed : ℕ → ℝ) (q : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, Z n ≤ c * exp (-(q * speed n))

def Lower (Z speed : ℕ → ℝ) (q : ℝ) :=
  ∀ᶠ n in atTop, exp (-(q * speed n)) ≤ Z n

theorem Formation.lower (h : Formation p κ γ) (hf : Service F)
    (hb : Tendsto b atTop atTop) {x c d q : ℝ} (hx : 0 < x) (hc : 0 < c)
    {f : ℕ → ℝ} (hL : ∀ᶠ n in atTop, c * exp (-f n) ≤ F (pick b x n) n)
    (ht : Tendsto (fun n => f n/b n^γ) atTop (𝓝 d)) (hq : κ*x^γ+d < q) :
    Lower (mix p F) (fun n => b n ^ γ) q := by
  have hl := h.selected_price hb hx
  have hv := (speed_grows hb h.shape).const_div_atTop (log c)
  have he := ((hl.add ht).sub hv).eventually_lt_const (show κ*x^γ+d-0 < q by simpa)
  filter_upwards [hL,he,(pick_grows hb hx).eventually h.pos,
    hb.eventually (eventually_gt_atTop 0)] with n hn h' hp hB
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn hp.le).trans (h.one_size hf n _))
  rw [← exp_log hp,← exp_log hc,← exp_add,← exp_add,exp_le_exp]
  rw [← add_div,←sub_div] at h'
  linarith [(div_lt_iff₀ (rpow_pos_of_pos hB γ)).mp h']

theorem Formation.upper (h : Formation p κ γ) (hf : Service F)
    (hm : ∀ i j n, i ≤ j → F i n ≤ F j n)
    (hb : Tendsto b atTop atTop) {ε : ℝ} (he : ε < 1)
    {k q C : ℝ} (hk : k < κ) (hk' : 0 ≤ k) (hc : 0 < C) {f : ℕ → ℕ → ℝ}
    (hu : ∀ᶠ B in atTop, ∀ n, F B n ≤ C * exp (-f B n))
    (hoff : ∀ᶠ n in atTop, ∀ B ∈ outside b ε n, 0 < B →
      q * b n ^ γ ≤ k * (B:ℝ)^γ + f B n) :
    Upper (outsideMass p F b ε) (fun n => b n ^ γ) q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.and (eventually_gt_atTop 0))
  refine h.sum_bound hf hk (s := outside b ε) (u := fun n => q * b n ^ γ)
    (mul_pos hc (exp_pos (k*(N:ℝ)^γ))) ?_
  have hsmall := (hb.const_div_atTop (N:ℝ)).eventually_lt_const (sub_pos.mpr he)
  filter_upwards [hoff,hsmall] with n hn hn' B hB
  let T := max B N
  have hT : T ∈ outside b ε n := by
    rcases le_total N B with h1|h1
    · rwa [show T = B from max_eq_left h1]
    · rw [show T = N from max_eq_right h1]
      exact le_trans (by linarith) (neg_le_abs ((N:ℝ)/b n - 1))
  have ht : (T:ℝ)^γ ≤ (B:ℝ)^γ + (N:ℝ)^γ := by
    rcases le_total N B with h1|h1
    · rw [show T = B from max_eq_left h1]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show T = N from max_eq_right h1]
      exact le_add_of_nonneg_left (by positivity)
  have hv := hN T (le_max_right _ _)
  have hl := hn T hT hv.2
  refine ((hm B T n (le_max_left _ _)).trans (hv.1 n)).trans ?_
  rw [mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left ht hk'])) hc.le



variable {Z Y v : ℕ → ℝ} {a d q : ℝ}

theorem Upper.absorb (h : Upper Z v d) (hv : Tendsto v atTop atTop) (hq : q < d) :
    ∀ᶠ n in atTop, Z n ≤ exp (-(q * v n)) := by
  obtain ⟨c,hc,hu⟩ := h
  filter_upwards [hu,(hv.const_div_atTop (log c)).eventually_lt_const (sub_pos.mpr hq),
    hv.eventually (eventually_gt_atTop 0)] with n hn h' hp
  refine hn.trans ?_
  rw [←exp_log hc,←exp_add,exp_le_exp]
  linarith [(div_lt_iff₀ hp).mp h']

theorem ratio_zero (hv : Tendsto v atTop atTop) (hy : ∀ n, 0 ≤ Y n)
    (hu : Upper Y v d) (hl : Lower Z v q) (hq : q < d) :
    Tendsto (fun n => Y n / Z n) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (hv.const_mul_atTop (sub_pos.mpr hr))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hl] with n hn
    exact div_nonneg (hy n) ((exp_pos _).le.trans hn)
  filter_upwards [hl,hu.absorb hv hr'] with n hn h'
  rw [Function.comp_apply,div_le_iff₀ ((exp_pos _).trans_le hn)]
  refine h'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hn (exp_pos _).le))
  rw [←exp_add]
  exact le_of_eq (by congr 1;ring)

theorem log_cost (hv : Tendsto v atTop atTop)
    (hu : ∀ d, d < a → Upper Z v d)
    (hl : ∀ q, a < q → Lower Z v q) :
    (∀ᶠ n in atTop, 0 < Z n) ∧ Tendsto (fun n => -log (Z n)/v n) atTop (𝓝 a) := by
  have hp : ∀ᶠ n in atTop, 0 < Z n :=
    (hl _ (lt_add_one a)).mono (fun _ hn => (exp_pos _).trans_le hn)
  refine ⟨hp,tendsto_order.2 ⟨fun d hd => ?_,fun q hq => ?_⟩⟩
  · obtain ⟨c,hc,hc'⟩ := exists_between hd
    obtain ⟨e,he,he'⟩ := exists_between hc'
    filter_upwards [hp,(hu e he').absorb hv he,hv.eventually (eventually_gt_atTop 0)]
      with n h hn h'
    have hh := log_le_log h hn
    rw [log_exp] at hh
    rw [lt_div_iff₀ h']
    linarith [mul_lt_mul_of_pos_right hc h']
  · obtain ⟨r,hr,hr'⟩ := exists_between hq
    filter_upwards [hl _ hr,hv.eventually (eventually_gt_atTop 0)] with n hn h'
    have hh := log_le_log (exp_pos _) hn
    rw [log_exp] at hh
    rw [div_lt_iff₀ h']
    linarith [mul_lt_mul_of_pos_right hr' h']

theorem Formation.outside_mono (h : Formation p κ γ) (hf : Service F)
    {ε δ : ℝ} (hd : δ ≤ ε) (n : ℕ) :
    outsideMass p F b ε n ≤ outsideMass p F b δ n := by
  refine ((h.finite hf n).indicator _).tsum_le_tsum (fun B => ?_)
    ((h.finite hf n).indicator _)
  have he : outside b ε n ⊆ outside b δ n := fun _ h' => hd.trans h'
  by_cases hB : B ∈ outside b ε n
  · rw [indicator_of_mem hB,indicator_of_mem (he hB)]
  rw [indicator_of_notMem hB]
  by_cases hB' : B ∈ outside b δ n
  · rw [indicator_of_mem hB'];exact mul_nonneg (h.nn _) (hf.nn _ _)
  rw [indicator_of_notMem hB']

structure Result (p : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (γ a : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < mix p F n
  log_cost : Tendsto (fun n => -log (mix p F n)/(a*b n^γ)) atTop (𝓝 1)
  concentration : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => outsideMass p F b ε n / mix p F n) atTop (𝓝 0)

theorem Formation.conclude (h : Formation p κ γ) (hf : Service F)
    (hb : Tendsto b atTop atTop) (ha : 0 < a)
    (hl : ∀ q, a < q → Lower (mix p F) (fun n => b n^γ) q)
    (hu : ∀ d, d < a → Upper (outsideMass p F b 0) (fun n => b n^γ) d)
    (ht : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ d > a, Upper (outsideMass p F b ε)
      (fun n => b n^γ) d) :
    Result p F b γ a := by
  have hv := speed_grows hb h.shape
  rw [outside_zero] at hu
  obtain ⟨hp,hh⟩ := log_cost hv hu hl
  refine ⟨hp,?_,fun ε he => ?_⟩
  · have hc := hh.div_const a
    rw [div_self ha.ne'] at hc
    exact hc.congr' (Eventually.of_forall fun _ => by rw [div_div,mul_comm _ a])
  obtain ⟨d,hd,hd'⟩ := ht (min ε (1/2)) (lt_min he (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  refine ratio_zero hv (fun n => h.selected_nonneg hf n _) ?_ (hl r hr) hr'
  obtain ⟨c,hc,hU⟩ := hd'
  exact ⟨c,hc,hU.mono fun n hn => (h.outside_mono hf (min_le_left _ _) n).trans hn⟩


end RenewableSelfRevision.Size

