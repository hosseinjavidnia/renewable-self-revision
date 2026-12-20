import RenewableSelfRevision.Size.Critical
import RenewableSelfRevision.Size.Surplus
import RenewableSelfRevision.Routed.Regimes

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
open Markov Markov.Law Reserve Transport Perron
variable {S A V : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V]
    (M : Block S A) (R : Routes M.eigen.law V) (o : S)

theorem packet_monotone {B D x y : ℝ} (hb : B ≤ D) (hx : x ≤ y) (hy : y ≤ D)
    {w : List ℝ} (hw : funded B x w) :
    funded D y w ∧ remaining B x w ≤ remaining D y w ∧ remaining D y w ≤ D := by
  refine ⟨?_,?_,remaining_cap hy _⟩
  · induction w generalizing x y with
    | nil => exact ⟨(funded_bounds hw).1.trans hx,hy⟩
    | cons a w ih =>
      rw [funded] at hw ⊢
      exact ⟨hw.1.trans hx,hy,hw.2.2.1.trans hx,
        ih (min_le_min hb (sub_le_sub_right hx a)) (min_le_left _ _) hw.2.2.2⟩
  induction w generalizing x y with
  | nil => simpa [remaining,run]
  | cons a w ih =>
    have he (r z : ℝ) :
        remaining r z (a::w) = remaining r (min r (z-a)) w := by
      have he : max 0 (r-z+a) = r - min r (z-a) := by
        rcases le_total r (z-a) with h|h
        · rw [min_eq_left h,max_eq_left (by linarith),sub_self]
        · rw [min_eq_right h,max_eq_right (by linarith)];ring
      rw [remaining,remaining,run,he]
    rw [he,he]
    exact ih (min_le_min hb (sub_le_sub_right hx a)) (min_le_left _ _) hw.2.2.2

omit [Fintype V] in
theorem paid_monotone {B D : ℝ} (hb : B ≤ D) {x y : V → ℝ} (hx : x ≤ y)
    (hy : ∀ j, y j ≤ D) {w : List A} (hw : R.paid B o x w) : R.paid D o y w := by
  induction w generalizing o x y with
  | nil => trivial
  | cons a w ih =>
    rw [Routes.paid] at hw ⊢
    have hh j := packet_monotone hb (hx j) (hy j) (hw.1 j)
    refine ⟨fun j => (hh j).1,ih _ ?_ ?_ hw.2⟩
    · intro j
      rw [Routes.advance,Routes.advance]
      cases R.prev o a j with
      | none => exact min_le_min hb le_rfl
      | some u => exact (hh u).2.1
    · intro j
      rw [Routes.advance]
      cases R.prev o a j with
      | none => exact min_le_left _ _
      | some u => exact (hh u).2.2

def normalized (B n : ℕ) := survival M R o B n / M.eigen.root^n

omit [Fintype V] in
theorem service : Service (normalized M R o) := by
  refine ⟨fun B n => div_nonneg (M.mass_nn ..) (pow_pos M.eigen.pos n).le,
    _,zero_lt_one.trans_le M.distortion_ge,fun B n => ?_⟩
  exact (M.mass_shadow M.eigen.law (i := o) (z := o) (fun _ => rfl) _ n).2.trans
    (mul_le_of_le_one_right (zero_le_one.trans M.distortion_ge)
      (probability_le_one _ _ _ _))

omit [Fintype V] in
theorem physical_monotone (i j n : ℕ) (h : i ≤ j) :
    normalized M R o i n ≤ normalized M R o j n := by
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  refine div_le_div_of_nonneg_right ?_ (pow_pos M.eigen.pos n).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
      paid_monotone M R o hh (fun _ => hh) (fun _ => le_rfl) (Finset.mem_filter.mp hw).2⟩)
    fun w _ _ => M.weight_nn _ _

theorem physical_critical (h : Passing M R o) (hc : Transport.Critical M R o) :
    Critical (normalized M R o) (Routed.chi M R o) := by
  obtain ⟨hp,_,hu⟩ := Routed.critical_case M R o h hc
  refine ⟨service M R o,hp,physical_monotone M R o,fun δ hd => ?_⟩
  obtain ⟨C,hC,hb⟩ := hu δ hd
  exact ⟨C,hC,tendsto_natCast_atTop_atTop.eventually hb⟩

theorem physical_surplus (h : Passing M R o) (hc : ¬Transport.Critical M R o)
    {α : ℝ} (ha : 0 < α) (hα : leastRoot (R.lifted o) (R.lists o) α) :
    Surplus (normalized M R o) α := by
  refine ⟨service M R o,ha,physical_monotone M R o,fun δ hd hd' => ?_⟩
  exact ⟨_,mul_pos (zero_lt_one.trans_le M.distortion_ge) (exp_pos 1),
    tendsto_natCast_atTop_atTop.eventually
      (Transport.physical_surplus M R o h hc hα hd hd')⟩



def raw (B n : ℕ) := survival M R o B n

def Z (p : ℕ → ℝ) (n : ℕ) := ∑' B : ℕ, p B * survival M R o B n

def share (p : ℕ → ℝ) (n : ℕ) (s : Set ℕ) := selected p (raw M R o) n s / Z M R o p n

omit [Fintype V] in
theorem finite_histories (h : Formation p κ γ) (n : ℕ) :
    Summable (fun B : ℕ => p B * survival M R o B n) := by
  refine ((h.finite (service M R o) n).mul_right (M.eigen.root^n)).congr ?_
  intro B
  rw [normalized,mul_assoc,div_mul_cancel₀ _ (pow_pos M.eigen.pos n).ne']

omit [Fintype V] in
theorem normalized_mix (n : ℕ) :
    mix p (normalized M R o) n = Z M R o p n / M.eigen.root^n := by
  simp only [mix,normalized,Z,←mul_div_assoc,tsum_div_const]

omit [Fintype V] in
theorem share_eq (n : ℕ) (s : Set ℕ) :
    selected p (normalized M R o) n s / mix p (normalized M R o) n =
      share M R o p n s := by
  have he : selected p (normalized M R o) n s =
      selected p (raw M R o) n s / M.eigen.root^n := by
    rw [selected,selected,←tsum_div_const]
    refine tsum_congr fun B => ?_
    by_cases h : B ∈ s
    · rw [indicator_of_mem h,indicator_of_mem h,normalized,raw,mul_div_assoc]
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_div]
  rw [he,normalized_mix,div_div_div_cancel_right₀ (pow_pos M.eigen.pos n).ne']
  rfl

structure Conclusion (p : ℕ → ℝ) (b : ℕ → ℝ) (γ a : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < Z M R o p n
  rate : Tendsto (fun n => -log (Z M R o p n / M.eigen.root^n)/(a*b n^γ))
    atTop (𝓝 1)
  concentration : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => share M R o p n (outside b ε n)) atTop (𝓝 0)

omit [Fintype V] in
theorem result {a : ℝ} (h : Result p (normalized M R o) b γ a) :
    Conclusion M R o p b γ a := by
  rcases h with ⟨hp,hr,hc⟩
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hp] with n hn
    rw [normalized_mix,lt_div_iff₀ (pow_pos M.eigen.pos n),zero_mul] at hn
    exact hn
  · simpa only [normalized_mix] using hr
  · simpa only [outsideMass,share_eq] using hc

theorem size_critical (h : Formation p κ γ) (hp : Passing M R o)
    (hc : Transport.Critical M R o) :
    Conclusion M R o p (criticalSize κ γ (Routed.chi M R o)) γ ((1+γ/2)*κ) :=
  result M R o (critical h (physical_critical M R o hp hc))

theorem size_surplus (h : Formation p κ γ) (hp : Passing M R o)
    (hc : ¬Transport.Critical M R o)
    (hm : Nonempty (Moving (R.lifted o) (R.lists o))) :
    ∃ α, 0 < α ∧ leastRoot (R.lifted o) (R.lists o) α ∧
      Conclusion M R o p (surplusSize α) γ κ := by
  obtain ⟨α,⟨ha,hα⟩,_⟩ := surplus_root M R o hp hc hm
  exact ⟨α,ha,hα,result M R o (surplus h (physical_surplus M R o hp hc ha hα))⟩


end RenewableSelfRevision.Size
