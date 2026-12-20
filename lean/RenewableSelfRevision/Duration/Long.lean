import RenewableSelfRevision.Duration.Degenerate

/-! On long horizons, a positive diffusion variance is necessary and
sufficient for uniform exhaustion at zero drift. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Markov Markov.Law Reserve Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype A]
  (Q : Law S A) (L : S → A → List ℝ)
  {B x : ℝ} {h : ℝ → ℕ} {i : S} {w : List A}

def anyStart (B : ℝ) (i : S) (w : List A) :=
  ∃ x ∈ Set.Icc (0:ℝ) 1, fundedFrom Q L B x i w

theorem outer (hB : 0 < B) (h : anyStart Q L B i w) :
    ∃ y, 0 ≤ y ∧ Q.endpoints (fun _ : Unit => L)
      (inRegion (Service.box Unit) B) y i w := by
  obtain ⟨x,hx,hw⟩ := h
  have hn := mul_nonneg hB.le hx.1
  refine ⟨fun _ => B*x,fun _ => hn,?_⟩
  intro a b e
  have hu := ((funded_iff hn _).mp hw) (Q.book L i a) (Q.book L (Q.last i a) b)
    (by rw [e,Q.book_append])
  have hl := end_nonneg hn (Q.book L i a)
  refine ⟨fun _ => run (B*x) (Q.book L i a) / B,
    ⟨fun _ => div_nonneg hl hB.le,fun _ => (div_le_one hB).mpr hu⟩,?_⟩
  intro j
  rw [balances,mul_div_cancel₀ _ hB.ne']

theorem reliable_limit (hr : Reliable Q L h)
    (x : ℝ → ℝ) (i : ℝ → S) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ᶠ B in atTop, x B ∈ Set.Icc (0:ℝ) (1-δ)) :
    Tendsto (fun B => prob Q L B (x B) (h B) (i B)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun θ hθ => ?_,fun θ hθ => ?_⟩
  · filter_upwards [hr δ hδ θ hθ,hx] with B he hb
    exact he _ hb _
  · exact Eventually.of_forall fun _ => (Order.prob_le_one Q _ _ _).trans_lt hθ

theorem unreliable_limit (hu : Unreliable Q L h)
    (x : ℝ → ℝ) (i : ℝ → S)
    (hx : ∀ᶠ B in atTop, x B ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun B => prob Q L B (x B) (h B) (i B)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun θ hθ => ?_,fun θ hθ => ?_⟩
  · exact Eventually.of_forall fun _ => hθ.trans_le (Order.prob_nonneg Q _ _ _)
  · filter_upwards [hu θ hθ,hx] with B he hb
    exact he _ hb _

variable [Fintype S] (o : S)

theorem long_bound (hm : mean Q o L = 0) (hv : 0 < variance Q o L) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ᶠ B in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ n : ℕ, ∀ i,
      prob Q L B x n i ≤ C * Real.exp (-(d*(n/B^2))) := by
  let ℓ := fun _ : Unit => ContinuousLinearMap.id ℝ ℝ
  let χ := Service.chi (ContinuousLinearMap.pi ℓ) (Lower.lawMap Q o (net L))
  have hχ : 0 < χ := Service.chi_pos (ContinuousLinearMap.pi ℓ)
    (Lower.lawMap Q o (net L)) () hv
  obtain ⟨C,hC,hu⟩ := Service.uniform_upper_outer Q o (net L) (fun _ : Unit => L) ℓ
    (anyStart Q L) (f:=fun _ => 0) hm (fun _ _ _ => rfl)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hb j v _ hp => by
      simpa only [add_zero,one_mul] using outer Q L hb hp)
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (show -χ < -(χ/2) by linarith)
  refine ⟨C,χ/2,one_pos.trans_le hC,half_pos hχ,?_⟩
  filter_upwards [hu] with B hB x hx n i
  rw [show -(χ/2*(n/B^2)) = (n:ℝ)*(-(χ/2)/B^2) by ring]
  exact (Q.probability_mono fun _ _ he => ⟨x,hx,he⟩).trans (hB n i)

theorem long (hm : mean Q o L = 0) (hv : 0 < variance Q o L)
    (hh : Tendsto (fun B => (h B:ℝ)/B^2) atTop atTop) : Unreliable Q L h := by
  obtain ⟨C,d,_,hd,hu⟩ := long_bound Q L o hm hv
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hh.const_mul_atTop hd)).const_mul C
  rw [mul_zero] at he
  intro θ hθ
  filter_upwards [hu,he.eventually_lt_const hθ] with B hB heB x hx i
  exact (hB x hx _ i).trans_lt heB

theorem long_iff (hm : mean Q o L = 0)
    (hh : Tendsto (fun B => (h B:ℝ)/B^2) atTop atTop) :
    Unreliable Q L h ↔ 0 < variance Q o L := by
  refine ⟨fun hu => ?_,fun hv => long Q L o hm hv hh⟩
  exact lt_of_le_of_ne (variance_nn Q L o) (fun e =>
    limits_unique Q L (degenerate Q o L e.symm) o hu)

theorem long_limit_iff (hm : mean Q o L = 0)
    (hh : Tendsto (fun B => (h B:ℝ)/B^2) atTop atTop)
    (x : ℝ → ℝ) (i : ℝ → S) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ᶠ B in atTop, x B ∈ Set.Icc (0:ℝ) (1-δ)) :
    Tendsto (fun B => prob Q L B (x B) (h B) (i B)) atTop (𝓝 0) ↔
      0 < variance Q o L := by
  refine ⟨fun hu => ?_,fun hv => unreliable_limit Q L (long Q L o hm hv hh) x i ?_⟩
  · refine lt_of_le_of_ne (variance_nn Q L o) fun e => ?_
    have he := reliable_limit Q L (h:=h) (degenerate Q o L e.symm) x i hδ hx
    exact zero_ne_one (tendsto_nhds_unique hu he)
  · exact hx.mono fun _ he => ⟨he.1,he.2.trans (sub_le_self _ hδ.le)⟩

end RenewableSelfRevision.Duration
