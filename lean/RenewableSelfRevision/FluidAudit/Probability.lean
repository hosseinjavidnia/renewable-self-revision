import RenewableSelfRevision.FluidAudit.Stop
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {L T δ a b r e : ℝ} {Y X : ℝ → E} {F : ℝ → E → E}
    {w : ι → E} {N : ι → ℝ → ℕ} {n : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem eventual_small {A B : ℕ → Set Ω} (ha : ∀ n, MeasurableSet (A n))
    (hb : ∀ n, MeasurableSet (B n)) (ht : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0))
    (hg : ∀ᵐ u ∂μ, ∀ᶠ n in atTop, u ∈ A n → u ∈ B n) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
  let v := fun n => (A n \ B n).indicator (1:Ω → ℝ)
  have he : Tendsto (fun n => ∫ u, v n u ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (measurable_const.indicator ((ha n).diff (hb n))).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      apply ae_of_all
      intro u
      simp only [v,indicator,Pi.one_apply]
      split <;> simp
    filter_upwards [hg] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu] with n hn
    simp [v,indicator]
    exact hn
  simp only [v,integral_indicator_one ((ha _).diff (hb _)),integral_zero] at he
  have hh := he.add ht
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hh
  refine le_trans (measureReal_mono (s₂:=A n \ B n ∪ B n) (by intro u hu;by_cases hx : u ∈ B n;exact .inr hx;exact .inl ⟨hu,hx⟩)) ?_
  exact measureReal_union_le _ _

def exceed (T e : ℝ) (X : ℕ → Ω → ℝ → E) (Y : ℝ → E) (n : ℕ) :=
  {u | ∃ t ∈ Icc 0 T, e < error (X n u) Y t}
def initial (δ : ℝ) (X : ℕ → Ω → ℝ → E) (Y : ℝ → E) (n : ℕ) :=
  {u | δ < error (X n u) Y 0}

theorem convergence (N : ι → Ω → ℝ → ℕ) (X : ℕ → Ω → ℝ → E)
    (hu : ∀ i, ∀ᵐ x ∂μ, Monotone (N i x))
    (hm : ∀ i, ∀ n : ℕ, Measurable (fun x => N i x ((n:ℝ)^2)))
    (h : ∀ i, ∀ n j : ℕ, μ.real {x | N i x ((n:ℝ)^2)=j} = Predictor.poisson ((n:ℝ)^2) j)
    (hL : 0 ≤ L) (hb : 0 < b) (hr : 0 < r)
    (hw : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, Window F w (X n x) Y (fun i => N i x) n T L b r)
    (hi : ∀ δ : ℝ, 0 < δ → (∀ n, MeasurableSet (initial δ X Y n)) ∧
        Tendsto (fun n => μ.real (initial δ X Y n)) atTop (𝓝 0))
    (he : 0 < e) (ha : ∀ n, MeasurableSet (exceed T e X Y n)) :
    Tendsto (fun n => μ.real (exceed T e X Y n)) atTop (𝓝 0) := by
  let δ := (min r e / 2) / amp w L T
  have hd : 0 < δ := div_pos (half_pos (lt_min hr he)) (amp_pos w L T)
  have hp : δ*amp w L T < min r e := by
    unfold δ
    rw [div_mul_cancel₀ _ (amp_pos w L T).ne']
    exact half_lt_self (lt_min hr he)
  apply eventual_small ha (hi δ hd).1 (hi δ hd).2
  filter_upwards [hw,uniform N hu hm h] with x hx h1
  filter_upwards [hx,h1 b δ hb hd] with n hn h2
  rintro ⟨t,ht,ht'⟩
  change δ < error (X n x) Y 0
  apply lt_of_not_ge
  intro hi'
  exact ht'.not_ge ((hn.uniform_bound hL hi' h2 (lt_min_iff.mp hp).1 _ ht).trans
    (lt_min_iff.mp hp).2.le)

end RenewableSelfRevision.FluidAudit
