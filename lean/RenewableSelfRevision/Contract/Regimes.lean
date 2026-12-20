import RenewableSelfRevision.Contract.Shadow
import RenewableSelfRevision.Perron.Loss

noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A ι : Type*} [Fintype A] [Fintype S] [Fintype ι] {I : ι → Type*}
  [∀ j, Fintype (I j)] [Nonempty S] (M : Perron.Block S A) (P : ∀ j, Cells S A (I j))
  (o : S) {B : ℝ}
open Perron Perron.Block Real Finset
local notation "Q" => M.eigen.law

def survival (B : ℝ) := M.mass o (localPaid Q P B o)

omit [Fintype ι] in
theorem uniform_loss (h : ¬ Passing Q P o) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ B, 0 ≤ B →
      factor (survival M P o B) / M.eigen.root ≤ r := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨s,hs,hh⟩ := (M.dual_factor Q (net (charges P j)) o (lt_of_not_ge hj)).exists
  refine ⟨_,exp_pos _,hs,fun B _ => ?_⟩
  let F (n : ℕ) := (histories A n).filter (localPaid Q P B o)
  refine hh B o o F (fun _ _ hw => (mem_histories ..).mp (mem_filter.mp hw).1)
    (fun _ _ _ => rfl) ?_
  intro n w hw _
  have hs := ((P j).outer Q ((mem_filter.mp hw).2 j)).2
  have ht := ((run_le (le_refl (0:ℝ)) _ _).mp (hs _ [] (List.append_nil _).symm)).1
  rwa [book_sum,zero_add] at ht

theorem bounded_identity (h : ∀ j, ¬positiveCircuit Q (net (charges P j))) :
    ∀ᶠ B in atTop, ∀ n, survival M P o B n = ∑ w ∈ histories A n, M.weight o w := by
  filter_upwards [bounded Q P h] with B hB n
  rw [survival,mass,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases ha : M.eigen.law.admissible o w
  · rw [if_pos (hB o w ha)]
  · have hh := le_antisymm (le_of_not_gt fun h' => ha ((M.eigen.law.weightPath_pos ..).mp h'))
      (M.eigen.law.weightPath_nn o w)
    simp [M.eigen.telescoping,hh]

omit [Fintype ι] in
theorem upper_mass (B : ℝ) (n : ℕ) :
    survival M P o B n / M.eigen.root^n ≤ M.distortion := by
  exact (M.mass_shadow Q (i := o) (z := o) (fun _ => rfl) _ n).2.trans
    (mul_le_of_le_one_right (zero_le_one.trans M.distortion_ge) (probability_le_one _ _ _ _))

omit [Fintype ι] in
theorem upper_factor (B : ℝ) : factor (survival M P o B) ≤ M.eigen.root := by
  apply factor_le (zero_lt_one.trans_le M.distortion_ge) M.eigen.pos.le (M.mass_nn _ _)
  exact fun n => (div_le_iff₀ (pow_pos M.eigen.pos n)).mp (upper_mass M P o B n)

theorem lower_mass (h : Passing Q P o) {r : ℝ} (hr : chi Q P o < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ n : ℕ,
      c * exp (-(r/B^2)*n) ≤ survival M P o B n / M.eigen.root^n := by
  obtain ⟨a,ha,hl⟩ := lower_shadow Q P o h (neg_lt_neg hr)
  have hc := zero_lt_one.trans_le M.distortion_ge
  refine ⟨_,mul_pos (inv_pos.mpr hc) ha,?_⟩
  filter_upwards [hl] with B hb n
  rw [mul_assoc,← neg_div,mul_comm (-r / _)]
  exact (mul_le_mul_of_nonneg_left (hb n o) (inv_nonneg.mpr hc.le)).trans
    (M.mass_shadow Q (i := o) (z := o) (fun _ => rfl) _ n).1

theorem approach (h : Passing Q P o) :
    Tendsto (fun B => factor (survival M P o B)) atTop (𝓝 M.eigen.root) := by
  obtain ⟨r,hr⟩ := exists_gt (chi Q P o)
  obtain ⟨c,hc,hl⟩ := lower_mass M P o h hr
  have ht : Tendsto (fun B : ℝ => r/B^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have hs : Tendsto (fun B => exp (-(r/B^2)) * M.eigen.root) atTop (𝓝 M.eigen.root) := by
    simpa using ht.neg.rexp.mul_const M.eigen.root
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds ?_
    (Eventually.of_forall (upper_factor M P o))
  filter_upwards [hl] with B hB
  refine (factor_bounds hc (zero_lt_one.trans_le M.distortion_ge)
    (mul_pos (exp_pos _) M.eigen.pos).le M.eigen.pos.le (fun n => ⟨?_,
      (div_le_iff₀ (pow_pos M.eigen.pos n)).mp (upper_mass M P o B n)⟩)).1
  rw [mul_pow,← exp_nat_mul,mul_comm (n : ℝ),← mul_assoc]
  exact (le_div_iff₀ (pow_pos M.eigen.pos n)).mp (hB n)

theorem criterion :
    IsLUB ((fun B => factor (survival M P o B)) '' Ici 0) M.eigen.root ↔ Passing Q P o := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨r,_,hr,hu⟩ := uniform_loss M P o hf
    exact (mul_lt_of_lt_one_left M.eigen.pos hr).not_ge (h.2 (by
      rintro _ ⟨B,hB,rfl⟩
      exact (div_le_iff₀ M.eigen.pos).mp (hu B hB)))
  · intro h
    constructor
    · rintro _ ⟨B,_,rfl⟩
      exact upper_factor M P o B
    · intro r hr
      apply le_of_tendsto (approach M P o h)
      filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
      exact hr ⟨B,hB,rfl⟩



theorem critical_case (h : Passing Q P o) (hc : Nonempty (Critical Q P o))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ B in atTop, ∀ n : ℕ,
      c * exp (-((chi Q P o+δ)/B^2)*n) ≤ survival M P o B n / M.eigen.root^n ∧
      survival M P o B n / M.eigen.root^n ≤ d * exp (-((chi Q P o-δ)/B^2)*n) := by
  obtain ⟨c,hl,hh⟩ := lower_mass M P o h (lt_add_of_pos_right (chi Q P o) hd)
  obtain ⟨d,hd',hu⟩ := upper_shadow Q P o hc (neg_lt_neg (sub_lt_self (chi Q P o) hd))
  have hD := zero_lt_one.trans_le M.distortion_ge
  refine ⟨c,_,hl,mul_pos hD (zero_lt_one.trans_le hd'),?_⟩
  filter_upwards [hh,hu] with B hb hk n
  refine ⟨hb n,?_⟩
  rw [mul_assoc,← neg_div,mul_comm (-_ / _)]
  exact (M.mass_shadow Q (i := o) (z := o) (fun _ => rfl) _ n).2.trans
    (mul_le_mul_of_nonneg_left (hk n o) hD.le)

theorem critical_limit (h : Passing Q P o) (hc : Nonempty (Critical Q P o)) :
    Tendsto (fun B => B^2 * log (M.eigen.root / factor (survival M P o B))) atTop
      (𝓝 (chi Q P o)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := exists_between he
  obtain ⟨c,d,hc',hd',hu⟩ := critical_case M P o h hc hd
  filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with B hB hb
  obtain ⟨_,h1,h2⟩ := loss_bounds M.eigen.pos hc' hd' hB
  have hh := (div_le_iff₀' (pow_pos hb 2)).mp h1
  have hk := (le_div_iff₀' (pow_pos hb 2)).mp h2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

omit [Fintype ι] in
theorem surplus_means (h : Passing Q P o) (hc : ¬Nonempty (Critical Q P o)) :
    meanSurplus Q (charges P) o ∧ meanSurplus Q (guarded P) o := by
  have hh : meanSurplus Q (charges P) o := by
    intro j
    exact lt_of_le_of_ne (h j.val) fun hz => hc ⟨⟨j.val,hz,j.property⟩⟩
  refine ⟨hh,?_⟩
  intro j
  rw [totals]
  exact hh ⟨j.val,by rw [← totals];exact j.property⟩

theorem surplus_root (h : Passing Q P o) (hc : ¬Nonempty (Critical Q P o))
    (hm : Nonempty (Moving Q (charges P))) :
    ∃! α, 0 < α ∧ leastRoot Q (charges P) α :=
  least_root_exists _ _ _ (surplus_means M P o h hc).1 hm

omit [Fintype ι] in
theorem guarded_root {α : ℝ} (hα : leastRoot Q (charges P) α) :
    leastRoot Q (guarded P) α := by
  obtain ⟨⟨j,hj⟩,hh⟩ := hα
  constructor
  · refine ⟨⟨j.val,by rw [totals];exact j.property⟩,?_⟩
    rw [totals];exact hj
  · intro j t ht he
    rw [totals] at he
    exact hh ⟨j.val,by rw [← totals];exact j.property⟩ t ht he

omit [Fintype ι] in
theorem mass_mono {F G : List A → Prop} (h : ∀ w, F w → G w) (n : ℕ) :
    M.mass o F n ≤ M.mass o G n := by
  exact sum_le_sum_of_subset_of_nonneg (fun w hw =>
    mem_filter.mpr ⟨(mem_filter.mp hw).1,h w (mem_filter.mp hw).2⟩)
    fun w _ _ => M.weight_nn o w

theorem surplus_case (h : Passing Q P o) (hc : ¬Nonempty (Critical Q P o))
    {α δ : ℝ} (hα : leastRoot Q (charges P) α) (hd : 0 < δ) (hdα : δ < α) :
    ∀ᶠ B in atTop, ∀ n : ℕ,
      (M.distortion * exp 1)⁻¹ * exp (-exp (-(α-δ)*B)*n) ≤
        survival M P o B n / M.eigen.root^n ∧
      survival M P o B n / M.eigen.root^n ≤
        (M.distortion * exp 1) * exp (-exp (-(α+δ)*B)*n) := by
  obtain ⟨ht,hg⟩ := surplus_means M P o h hc
  filter_upwards [inner Q P,M.surplus_mass Q (guarded P) o hd hdα hg
    (guarded_root M P hα) (i := o) (z := o) (fun _ => rfl),
    M.surplus_mass Q (charges P) o hd hdα ht hα (i := o) (z := o) (fun _ => rfl)]
    with B hb hi ho n
  have hr := (pow_pos M.eigen.pos n).le
  constructor
  · refine (hi n).1.trans (div_le_div_of_nonneg_right (mass_mono M o ?_ n) hr)
    intro w hw
    exact hb o w fun j => by simpa only [Pi.zero_apply,sub_zero] using hw j
  · exact (div_le_div_of_nonneg_right
      (mass_mono M o (fun _ => outer Q P) n) hr).trans (ho n).2

theorem surplus_limit (h : Passing Q P o) (hc : ¬Nonempty (Critical Q P o))
    {α : ℝ} (hα : leastRoot Q (charges P) α) (ha : 0 < α) :
    Tendsto (fun B => log (log (M.eigen.root / factor (survival M P o B))) / B)
      atTop (𝓝 (-α)) := by
  refine log_limit (f := fun B => log (M.eigen.root / factor (survival M P o B))) ha
    fun δ hd hdα => ?_
  have hD := mul_pos (zero_lt_one.trans_le M.distortion_ge) (exp_pos 1)
  filter_upwards [surplus_case M P o h hc hα hd hdα] with B hB
  exact (loss_bounds M.eigen.pos (inv_pos.mpr hD) hD hB).2


end RenewableSelfRevision.Contract.Pool

