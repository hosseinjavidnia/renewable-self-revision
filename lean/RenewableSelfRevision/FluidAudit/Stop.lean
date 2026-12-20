import RenewableSelfRevision.FluidAudit.Noise
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {L T δ a b r e : ℝ} {Y X : ℝ → E} {F : ℝ → E → E}
    {w : ι → E} {N : ι → ℝ → ℕ} {n : ℕ}

structure Window (F : ℝ → E → E) (w : ι → E) (X Y : ℝ → E) (N : ι → ℝ → ℕ)
    (n : ℕ) (T L b r : ℝ) : Prop where
  stopped : ∃ t ∈ Icc 0 T, Calendar F X Y t L ∧ (t=T ∨ r ≤ error X Y t) ∧
    ∀ s ∈ Icc 0 t, ∃ u : ι → ℝ, (∀ i, u i ∈ Icc (0:ℝ) b) ∧
      (∫ z in (0:ℝ)..s, F z (X z)) = ∑ i, u i • w i ∧ X s = X 0 + count w N n u

omit [NormedSpace ℝ E] in
theorem weight_pos (w : ι → E) : 0 < 1+weight w :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)

def amp (w : ι → E) (L T : ℝ) := 2*(1+weight w)*exp (M L*T)
omit [NormedSpace ℝ E] in
theorem amp_pos (w : ι → E) (L T : ℝ) : 0 < amp w L T :=
  mul_pos (mul_pos (by norm_num) (weight_pos w)) (exp_pos _)

theorem Window.uniform_bound (h : Window F w X Y N n T L b r)
    (hl : 0 ≤ L) (hx : error X Y 0 ≤ δ)
    (hc : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ b → |(N i (n*t):ℝ)/n-t| ≤ δ)
    (hδ : δ*amp w L T < r) :
    ∀ t ∈ Icc 0 T, error X Y t ≤ δ*amp w L T := by
  obtain ⟨t,ht,cal,stop,law⟩ := h.stopped
  have hp := (norm_nonneg _).trans hx
  have hi : ∀ s ∈ Icc 0 t, ‖X s - Y 0 - (∫ z in (0:ℝ)..s, F z (X z))‖ ≤ δ*(1+weight w) := by
    intro s hs
    obtain ⟨u,hu,he,hr⟩ := law s hs
    have hn := noise_bound (w:=w) (N:=N) (n:=n) (u:=u)
      (fun i => hc i _ (hu i).1 (hu i).2)
    rw [hr,he,split,show X 0 + ((∑ i, u i • w i)+lost w N n u) - Y 0 -
      (∑ i, u i • w i) = (X 0-Y 0) + lost w N n u by abel,mul_add,mul_one]
    exact (norm_add_le _ _).trans (add_le_add hx hn)
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : error X Y s ≤ δ*amp w L T := by
    refine (cal.estimate hl (mul_nonneg hp (weight_pos w).le) hi s hs).trans ?_
    have hM : 0 ≤ M L := by unfold M;linarith
    have hz := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hM)
    unfold amp value
    convert mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (mul_nonneg hp (weight_pos w).le)) using 1
    ring
  rcases stop with e|e
  · subst t;exact he
  exact False.elim ((he t (right_mem_Icc.mpr ht.1)).not_gt (hδ.trans_le e))

end RenewableSelfRevision.FluidAudit
