import RenewableSelfRevision.Tenure.Regions

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Entry Boundary.Population Finset

variable {ι : Type*} [Fintype ι] {U : ι → Experiment} {g c d : ι → ℝ}
  {a : ι → ℝ → ℕ → ℝ} {D : ι → ℝ → ℝ} {i : ι} {r : ℝ}

theorem floor (hp : ∀ j, Price (a j) (D j) (d j))
    (h : ∀ j B ε n, 0 ≤ U j B ε n)
    (hl : Estimates (U i) (g i) (-(c i))) (hr : d i + c i < r) :
    EventuallyAbove (joint a U) (g i) (-r) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show c i < r-d i by linarith)
  have he := (hp i).size.eventually (gt_mem_nhds (show d i < r-b by linarith))
  filter_upwards [he,(hp i).pos,(hp i).time,hl.lower (-b) (by linarith),
    eventually_gt_atTop (0:ℝ)] with B hB hn hT hL hB'
  have hu : D i B < (r-b)/B^2 := by rw [lt_div_iff₀ (by positivity)];linarith
  filter_upwards [hL] with ε hε
  filter_upwards [hε,hn,hT.eventually (gt_mem_nhds hu),
    eventually_gt_atTop (0:ℕ)] with n hh h' ht hn'
  have hv := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp ht
  have hw : exp (n * ((b-r)/B^2)) ≤ a i B n := by
    rw [←log_le_log_iff (exp_pos _) h',log_exp]
    linarith [show (n:ℝ) * ((b-r)/B^2) = -((r-b)/B^2 * n) by ring]
  apply le_trans _ (Finset.single_le_sum (f:=fun j => a j B n * U j B ε n)
    (fun j _ => mul_nonneg ((hp j).nn _ _) (h j B ε n)) (mem_univ i))
  refine le_trans ?_ (mul_le_mul hw hh (exp_pos _).le h'.le)
  rw [←exp_add]
  exact le_of_eq (congrArg exp (by ring))

def occurs (Z : Experiment) (N : ℝ → ℕ → ℕ) (u : ℝ) :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    Tendsto (fun n => any (Z B ε n) (N B n)) atTop (𝓝 u)

theorem threshold (hp : ∀ j, Price (a j) (D j) (d j))
    (h : ∀ j, Scored (U j) (g j) (c j))
    (hl : Estimates (U i) (g i) (-(c i)))
    (hi : Winner g (fun j => d j+c j) i)
    {N : ℝ → ℕ → ℕ} (hn : ∀ᶠ B in atTop, ∀ᶠ n in atTop, 0 < N B n)
    (ht : ∀ᶠ B in atTop, Tendsto (fun n => log (N B n)/(n:ℝ)) atTop (𝓝 (-g i+r/B^2)))
    (hz : ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, joint a U B ε n ≤ 1) :
    (r < d i+c i → occurs (joint a U) N 0) ∧ (d i+c i < r → occurs (joint a U) N 1) := by
  have hh := joint_score h hp hi
  constructor
  · intro hr
    obtain ⟨t,h',h''⟩ := exists_between hr
    filter_upwards [score_ceiling hh h'',hn,ht,eventually_gt_atTop (0:ℝ)] with B hB hN hT hB'
    filter_upwards [hB] with ε he
    apply fewer hN hT (he.mono fun _ he' => ⟨hh.nn _ _ _,he'⟩)
    rw [neg_div]
    linarith [div_lt_div_of_pos_right h' (show 0 < B^2 by positivity)]
  · intro hr
    obtain ⟨t,h',h''⟩ := exists_between hr
    filter_upwards [floor hp (fun j => (h j).nn) hl h',hn,ht,hz,
      eventually_gt_atTop (0:ℝ)] with B hB hN hT hZ hB'
    filter_upwards [hB,hZ] with ε he he'
    apply more hN hT (he.and he')
    rw [neg_div]
    linarith [div_lt_div_of_pos_right h'' (show 0 < B^2 by positivity)]

end RenewableSelfRevision.Tenure
