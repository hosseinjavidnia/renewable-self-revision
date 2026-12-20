import RenewableSelfRevision.Kinetic.Coverage

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Predictor First Set Real Filter Topology MeasureTheory

variable {β ν ε X Y l u p q h t : ℝ}

def activation (ν β B : ℝ) := ν*exp (-β*B)

theorem ratio (hn : 0 < ν) (β X Y : ℝ) :
    activation ν β Y / activation ν β X = exp (-β*(Y-X)) := by
  rw [activation,activation,mul_div_mul_left _ _ hn.ne',mul_sub,exp_sub]

theorem barrier (hn : 0 < ν) (hb : 0 < β) (he : |X-Y| ≤ ε) :
    activation ν β Y ∈ Icc
      (exp (-β*ε)*activation ν β X) (exp (β*ε)*activation ν β X) := by
  have hp : 0 < activation ν β X := by unfold activation; positivity
  obtain ⟨hl,hu⟩ := abs_le.mp he
  rw [mem_Icc,←le_div_iff₀ hp,←div_le_iff₀ hp,ratio hn,exp_le_exp,exp_le_exp]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hb.le,
    mul_le_mul_of_nonneg_left hu hb.le]

theorem ordered_rates {k₁ k₂ m₁ m₂ : ℝ}
    (hi : exp (-β*ε)*k₁ ≤ m₁) (hj : m₂ ≤ exp (β*ε)*k₂)
    (hk : 0 < k₂) (hr : exp (2*β*ε) < k₁/k₂) : m₂ < m₁ := by
  have he := (lt_div_iff₀ hk).mp hr
  refine hj.trans_lt (lt_of_lt_of_le ?_ hi)
  have hc := mul_lt_mul_of_pos_left he (exp_pos (-β*ε))
  rwa [←mul_assoc,←exp_add,show -β*ε+2*β*ε=β*ε by ring] at hc

theorem deployed (hn : 0 < ν) (hb : 0 < β) (he : |X-Y| ≤ ε)
    (hk : activation ν β X ∈ Icc l u) (hl : 0 ≤ l)
    (hh : h ∈ Icc p q) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    repair (activation ν β Y) h t ∈ Icc
      (repair (exp (-β*ε)*l) q t) (repair (exp (β*ε)*u) p t) := by
  have he' := barrier hn hb he
  have hu : activation ν β Y ∈ Icc (exp (-β*ε)*l) (exp (β*ε)*u) :=
    ⟨(mul_le_mul_of_nonneg_left hk.1 (exp_pos _).le).trans he'.1,
      he'.2.trans (mul_le_mul_of_nonneg_left hk.2 (exp_pos _).le)⟩
  have h₀ := mul_nonneg (exp_pos (-β*ε)).le hl
  have hh' := hp.trans hh.1
  have hy := h₀.trans hu.1
  exact ⟨(repair_mono h₀ (hh'.trans hh.2) ht hu.1).trans (repair_anti hy ht hh.2),
    (repair_anti hy ht hh.1).trans (repair_mono hy hp ht hu.2)⟩

theorem race_upper {k : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    repair k h t ≤ k*t := by
  refine le_trans (b:=∫ _ in (0:ℝ)..t, k) ?_ (by simp [mul_comm])
  refine intervalIntegral.integral_mono_on ht (by apply Continuous.intervalIntegrable; fun_prop)
    intervalIntegrable_const (fun x hx => ?_)
  exact mul_le_of_le_one_right hk (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (add_nonneg hk hh) hx.1)))

theorem origin (ht : 0 ≤ t) :
    Tendsto (fun z : ℝ × ℝ => repair z.1 z.2 t)
      (𝓝[Ici (0:ℝ) ×ˢ Ici (0:ℝ)] (0,0)) (𝓝 0) := by
  have hh : Tendsto (fun z : ℝ × ℝ => z.1*t)
      (𝓝[Ici (0:ℝ) ×ˢ Ici (0:ℝ)] (0,0)) (𝓝 0) := by
    simpa using (continuous_fst.continuousWithinAt (x:=((0:ℝ),(0:ℝ)))
      (s:=Ici (0:ℝ) ×ˢ Ici (0:ℝ))).tendsto.mul_const t
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [self_mem_nhdsWithin] with z hz using repair_nonneg _ hz.1 ht
  filter_upwards [self_mem_nhdsWithin] with z hz using race_upper hz.1 hz.2 ht

end RenewableSelfRevision.Kinetic
