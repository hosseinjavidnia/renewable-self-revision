import RenewableSelfRevision.PeriodAudit.Solitary
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

open MeasureTheory
variable {a b H β x : ℝ} {t : ℕ → ℝ}
theorem fixedBound (a b : ℝ) (hx : 0 < x)
    (ht : ∀ n, t n ∈ Icc 0 (2*H)) :
    ∃ L M, 0 < L ∧ 0 < M ∧ ∀ n, L ≤ x * oneStep a b H (t n) ∧
                          |x * oneStep a b H (t n)| ≤ M := by
  have hc := (continuous_const (y:=x)).mul (continuousStep a b H)
  obtain ⟨l,_,hl⟩ := isCompact_Icc.exists_isMinOn ⟨_,ht 0⟩ hc.continuousOn
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ht 0⟩ hc.continuousOn
  exact ⟨_,_,mul_pos hx (positiveStep a b H l),mul_pos hx (positiveStep a b H r),
    fun n => ⟨hl (ht n),by rw [abs_of_pos (mul_pos hx (positiveStep _ _ _ _))]; exact hr (ht n)⟩⟩

theorem absent (hh : 0 < H) (hb : 0 < β) (hx : 0 < x) (h : a+b ≤ 0)
    (ht : ∀ n, t n ∈ Icc 0 (2*H)) :
    Tendsto (fun n => single a b H β x n (t n)) atTop (𝓝 0) := by
  obtain ⟨_,M,_,hm,hM⟩ := fixedBound a b hx ht
  let f := fun n => x * oneStep a b H (t n)
  have hf (n : ℕ) : |f n| ≤ M := (hM n).2
  have hd (n : ℕ) := fixedNorm a b hh hb hx n (ht n).1
  have hr : 0 < mark a b H := exp_pos _
  rcases h.lt_or_eq with e|e
  · have hg : mark a b H < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos e hh)
    exact divide (vanish (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hg)
      (Eventually.of_forall hf)) zero_lt_one (Eventually.of_forall hd)
  have hg : mark a b H = 1 := by simp [mark,e]
  let g (n : ℕ) := norm a b H β x n (t n)
  have hs := stepCost a b H hb hx (show 0 < 2*H by positivity)
  have hu : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) ((tendsto_const_nhds (x:=(1:ℝ))).add_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs))
    dsimp [g,norm,initial]
    simp only [hg,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,one_mul]
    apply le_add_of_nonneg_right
    rcases (ht n).1.eq_or_lt with hn|hn
    · simp [←hn,weightStep]
    exact (stepCost a b H hb hx hn).le
  exact (vanish hu.inv_tendsto_atTop (Eventually.of_forall hf)).congr (by
    intro n; simp [single,hg,f,g,div_eq_mul_inv,mul_comm])

theorem present (hh : 0 < H) (hb : 0 < β) (hx : 0 < x) (h : 0 < a+b)
    (ht : ∀ n, t n ∈ Icc 0 (2*H)) :
    Tendsto (fun n => single a b H β x n (t n) -
      x * oneStep a b H (t n)/(weightStep a b H β x (2*H) / (mark a b H-1) +
        weightStep a b H β x (t n))) atTop (𝓝 0) := by
  obtain ⟨_,M,_,hm,hM⟩ := fixedBound a b hx ht
  let f := fun n => x * oneStep a b H (t n)
  let g := fun n => weightStep a b H β x (t n)
  have hf (n : ℕ) : |f n| ≤ M := (hM n).2
  have hg (n : ℕ) : 0 ≤ g n := by
    rcases (ht n).1.eq_or_lt with hn|hn
    · simp [g,←hn,weightStep]
    exact (stepCost a b H hb hx hn).le
  have hr : 1 < mark a b H := one_lt_exp_iff.mpr (mul_pos h hh)
  have hc := stepCost a b H hb hx (show 0 < 2*H by positivity)
  have hz (n : ℕ) : |(fun _ => (0:ℝ)) n| ≤ M := by simpa using hm.le
  simpa only [component,denominator,single,norm,initial,zero_mul,mul_zero,add_zero,f,g] using
    supercritical hr (le_refl 0) (zero_lt_one.trans hr) hf hz hg hz hc 0

theorem constantOrbit (ha : 0 < a) (hb : 0 < β) :
    0 < a/β ∧ ∀ t : ℝ, HasDerivAt (fun _ => a/β) ((a-β*(a/β))*(a/β)) t := by
  refine ⟨div_pos ha hb,fun t => ?_⟩
  rw [mul_div_cancel₀ _ hb.ne',sub_self,zero_mul]
  exact hasDerivAt_const _ _

end RenewableSelfRevision.PeriodAudit
