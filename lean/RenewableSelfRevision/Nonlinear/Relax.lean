import RenewableSelfRevision.Nonlinear.PathApprox

/-! Test the two Gaussian schemes in the same enlarged closed set. First
remove the time discretization and then shrink the enlargement to zero. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology Metric
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K H : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T ε p q A : ℝ} (hT : 0 ≤ T)

theorem prob_relax (hb : LipschitzWith K b) (hG : IsClosed G) (T : ℝ) :
    Tendsto (fun n : ℕ => prob D b (cthickening (1/((n:ℝ)+1)) G) T)
      atTop (𝓝 (prob D b G T)) := by
  let f (n : ℕ) := live b (cthickening (1/((n:ℝ)+1)) G) T 0
  have hf : Antitone f := by
    intro i j hij w hw t
    exact cthickening_mono (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hij) _)) _ (hw t)
  have he : (⋂ n, f n) = live b G T 0 := by
    ext w
    constructor
    · intro hw t
      have hh := (mem_iInter.mp hw)
      have hd : flow b 0 w t ∈ closure G := by
        rw [closure_eq_iInter_cthickening]
        refine mem_iInter₂.mpr fun r hr => ?_
        obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr).exists
        exact cthickening_mono hi.le _ (hh i t)
      rwa [hG.closure_eq] at hd
    · intro hw
      exact mem_iInter.mpr fun i t => self_subset_cthickening _ (hw t)
  unfold prob
  rw [← he]
  exact mass_inter _ hf (fun n => (live_closed hb isClosed_cthickening _ _).measurableSet)

variable [DecidableEq ι]include hT

theorem relaxed_compare (hpq : p.HolderConjugate q)
    (hb : LipschitzWith K b) (hc : LipschitzWith H c) (hG : IsClosed G)
    (he : 0 < ε) (ha : Change D b c (cthickening ε G) A) :
    prob D b G T ≤ exp ((p-1)*T*A/2) * (prob D c (cthickening ε G) T)^(1/q) := by
  have hq := one_pos.trans (Real.holderConjugate_iff.mp hpq.symm).1
  rw [prob_event D hb hG,prob_event D hc isClosed_cthickening]
  refine event_compare (law D) (one_div_pos.mpr hq) (exp_pos _).le
    (f:=fun n => survives (slice hT n) b (cthickening ε G) n 0)
    (g:=fun n => survives (slice hT n) c (cthickening ε G) n 0)
    (fun _ => (survives_closed _ _ hc.continuous isClosed_cthickening _).measurableSet)
    ?_ (fun _ => approx_inside hT _ _ hb le_rfl he)
    (fun _ => approx_outside hT _ _ hc le_rfl isClosed_cthickening)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hh := sampled_compare D (slice hT n) hpq hb.continuous hc.continuous
    isClosed_cthickening ha n 0
  rw [show (n:ℝ)*(slice hT n:ℝ) = T from show (n:ℝ)*(T/n) = T by field_simp] at hh
  exact hh

theorem finite_compare (hpq : p.HolderConjugate q)
    (hb : LipschitzWith K b) (hc : LipschitzWith H c) (hG : IsClosed G)
    (he : 0 < ε) (ha : Change D b c (cthickening ε G) A) :
    prob D b G T ≤ exp ((p-1)*T*A/2) * (prob D c G T)^(1/q) := by
  have hq := one_pos.trans (Real.holderConjugate_iff.mp hpq.symm).1
  refine ge_of_tendsto (((prob_relax D hc hG T).rpow_const
    (Or.inr (one_div_pos.mpr hq).le)).const_mul _) ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he] with n hn
  exact relaxed_compare D hT hpq hb hc hG (by positivity)
    (fun x hx => ha x (cthickening_mono hn.le G hx))

end RenewableSelfRevision.Nonlinear
