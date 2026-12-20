import RenewableSelfRevision.Response.HalfNormal
import RenewableSelfRevision.Predictor.Precision

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open MeasureTheory intervalIntegral

namespace Assay

theorem bell_cont : Continuous bell := by unfold bell; fun_prop

theorem bell_int : Integrable bell := by
  convert integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num) using 1
  ext t
  simp only [bell]
  congr 1
  ring

theorem cdf_complement (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have he : (∫ t in Iic (-x), bell t) = ∫ t in Ioi x, bell t := by
    simpa [bell] using (integral_comp_neg_Ioi x bell).symm
  have hh : (∫ t, bell t) = sqrt (2*π) := by
    convert integral_gaussian (1/2) using 1
    · congr 1;ext t
      simp only [bell]
      congr 1
      ring
    congr 1
    ring
  have hi := integral_Iic_add_Ioi (b:=x) bell_int.integrableOn bell_int.integrableOn
  unfold cdf
  rw [he]
  have hp : 0 < sqrt (2*π) := by positivity
  field_simp
  linarith

theorem cdf_grid (x : ℝ) :
    cdf x = 1/2 + (∫ y in (0:ℝ)..x, bell y)/sqrt (2*π) := by
  have hh : cdf 0 = 1/2 := by
    have := cdf_complement 0
    rw [neg_zero] at this
    linarith
  rw [←hh,cdf,cdf,←integral_Iic_sub_Iic bell_int.integrableOn bell_int.integrableOn]
  ring

theorem cdf_cont : Continuous cdf := by
  simp only [funext cdf_grid]
  exact continuous_const.add
    ((continuous_primitive (fun a b => bell_cont.intervalIntegrable a b) 0).div_const _)

theorem formula_cont (τ n : ℝ) : Continuous (formula τ n) := by
  unfold formula
  exact continuous_const.mul (by fun_prop) |>.mul (cdf_cont.comp (by fun_prop))

theorem bell_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : bell y ≤ bell x := by
  apply exp_le_exp.mpr
  linarith [pow_le_pow_left₀ hx h 2]

def lower (h : ℝ) (N : ℕ) := ∑ i ∈ range N, h * bell ((i+1)*h)
def upper (h : ℝ) (N : ℕ) := ∑ i ∈ range N, h * bell (i*h)

theorem grid_enclosure {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    (∫ y in (0:ℝ)..(N*h), bell y) ∈ Set.Icc (lower h N) (upper h N) := by
  induction N with
  | zero => simp [lower,upper]
  | succ N ih =>
    have hu : N*h ≤ (N+1)*h := by linarith
    have hv : 0 ≤ N*h := by positivity
    have hl := integral_mono_on hu (intervalIntegral.intervalIntegrable_const (c:=bell ((N+1)*h)))
      (bell_cont.intervalIntegrable _ _ (μ:=volume)) (fun t ht =>
        bell_mono (hv.trans ht.1) ht.2)
    have hr := integral_mono_on hu (bell_cont.intervalIntegrable _ _ (μ:=volume))
      (intervalIntegral.intervalIntegrable_const (c:=bell (N*h))) (fun t ht => bell_mono hv ht.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,show (N+1)*h-N*h=h by ring] at hl hr
    rw [Nat.cast_succ,←integral_add_adjacent_intervals
      (bell_cont.intervalIntegrable 0 (N*h)) (bell_cont.intervalIntegrable _ _)]
    unfold lower upper
    rw [sum_range_succ,sum_range_succ]
    exact ⟨add_le_add ih.1 hl,add_le_add ih.2 hr⟩

theorem grid_width {h : ℝ} (hh : 0 ≤ h) (N : ℕ) : upper h N - lower h N ≤ h := by
  have he := sum_range_sub (fun i : ℕ => h * bell (i*h)) N
  simp only [Nat.cast_succ,sum_sub_distrib,Nat.cast_zero,zero_mul,
    show bell 0 = 1 by simp [bell],mul_one] at he
  unfold upper lower
  linarith [mul_nonneg hh (show 0 ≤ bell (N*h) from (exp_pos _).le)]


structure Cell where
  left : ℚ
  right : ℚ
  quote : ℚ

def Cell.cover (e : Cell) := Set.Ioo (e.left:ℝ) (e.right:ℝ)

def Cell.covers (e : Cell) (τ n : ℝ) :=
  ∀ t ∈ e.cover, formula τ n t/2 < e.quote ∧ (e.quote:ℝ) < formula τ n t

theorem quote_at {τ n : ℝ} (hτ : 0 < τ) (hn : 0 ≤ n) (s : ℝ) :
    ∃ e : Cell, s ∈ e.cover ∧ e.covers τ n := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show formula τ n s/2 < formula τ n s by
    linarith [formula_pos hτ hn s])
  let U := {t | formula τ n t/2 < q ∧ (q:ℝ) < formula τ n t}
  have hh : U ∈ 𝓝 s := inter_mem (((formula_cont τ n).div_const 2).tendsto s
      (gt_mem_nhds hq₁)) ((formula_cont τ n).tendsto s (lt_mem_nhds hq₂))
  obtain ⟨a,b,hs,hsu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hs.1
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hs.2
  exact ⟨⟨u,v,q⟩,⟨hu',hv⟩,fun _ ht => hsu ⟨hu.trans ht.1,ht.2.trans hv'⟩⟩

theorem table {τ n : ℝ} (hτ : 0 < τ) (hn : 0 ≤ n) (H : ℝ) :
    ∃ B : Finset Cell, (∀ e ∈ B, e.covers τ n) ∧ ∃ η : ℚ, 0 < η ∧
      ∀ s ∈ Set.Icc (-H) H, ∃ e ∈ B, Metric.ball s η ⊆ e.cover := by
  choose e he hh using quote_at hτ hn
  have hh₁ (x : ℝ) : IsOpen (e x).cover := isOpen_Ioo
  have hh₂ : Set.Icc (-H) H ⊆ ⋃ x, (e x).cover := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,he x⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover (fun x => (e x).cover) hh₁ hh₂
  have hb : Set.Icc (-H) H ⊆ ⋃ x : S, (e x).cover := by
    intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hS hx)
    obtain ⟨hhy,h⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨⟨y,hhy⟩,h⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun x : S => hh₁ x) hb
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn hδ
  refine ⟨S.image e,fun f hf => ?_,η,by exact_mod_cast hη,fun s hs => ?_⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact hh x
  obtain ⟨x,hx⟩ := hd s hs
  exact ⟨e x,mem_image.mpr ⟨x,x.property,rfl⟩,
    (Metric.ball_subset_ball hη'.le).trans hx⟩

theorem bell_sandwich (x : ℝ) (m : ℕ) (hm : x^2/2 < m) :
    (1-(x^2/2)/m)^m ≤ bell x ∧ bell x ≤ ((1+(x^2/2)/m)^m)⁻¹ := by
  rw [bell,neg_div]
  exact RenewableSelfRevision.Predictor.exp_negative (by positivity) hm

theorem bell_converges (x : ℝ) :
    Tendsto (fun m : ℕ => ((1+(x^2/2)/m)^m)⁻¹-(1-(x^2/2)/m)^m) atTop (𝓝 0) :=
  RenewableSelfRevision.Predictor.corner_limit _


end Assay
end RenewableSelfRevision.Response

