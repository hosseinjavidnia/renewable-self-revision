import RenewableSelfRevision.Upper.Rates

/-! A common finite pressure threshold for strict exponential estimates
determines both iterated rates, even if early capacities have zero mass. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law MeasureTheory Filter Topology
variable {S A : Type*} [Fintype A]
  {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop} {base P : ℝ}

/-- The two inequalities express exactly the ordered estimates needed for
the limiting conclusion. Neither rate nor its existence is assumed. -/
structure Bounds (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop)
    (base P : ℝ) : Prop where
  nn : ∀ i w, 0 ≤ p i w
  mono : Tolerance F
  upper : ∀ r, P < r → Ordered p F base r
  lower : ∀ r, r < P → OrderedLower p F base r

def finiteRate (x : EReal) : Prop := x ≠ ⊤ ∧ x ≠ ⊥

theorem finite_between {x : EReal} {a b : ℝ} (ha : (a:EReal) ≤ x) (hb : x ≤ (b:EReal)) :
    finiteRate x ∧ a ≤ x.toReal ∧ x.toReal ≤ b := by
  have ht := (hb.trans_lt (EReal.coe_lt_top b)).ne
  have hl := ((EReal.bot_lt_coe a).trans_le ha).ne'
  exact ⟨⟨ht,hl⟩,by simpa using EReal.toReal_le_toReal ha (EReal.coe_ne_bot _) ht,
    by simpa using EReal.toReal_le_toReal hb hl (EReal.coe_ne_top _)⟩

theorem Bounds.interval (h : Bounds p F base P) (a b : ℝ) (ha : a < P) (hb : P < b) :
    ∀ᶠ B in atTop, ∀ i x, gammaInf p F i B ≤ x → x ≤ gammaSup p F i B →
      finiteRate x ∧ base + a/B^2 ≤ x.toReal ∧ x.toReal ≤ base + b/B^2 := by
  filter_upwards [lower_gamma h.nn h.mono (h.lower a ha),upper_gamma h.nn h.mono (h.upper b hb)]
    with B hl hu i x hi hs
  exact finite_between ((hl i).trans hi) (hs.trans (hu i))

theorem Bounds.finite (h : Bounds p F base P) :
    ∀ᶠ B in atTop, ∀ i, finiteRate (gammaSup p F i B) ∧ finiteRate (gammaInf p F i B) := by
  filter_upwards [h.interval (P-1) (P+1) (by linarith) (by linarith)] with B hb i
  exact ⟨(hb i _ (gamma_le p F i B) le_rfl).1,(hb i _ le_rfl (gamma_le p F i B)).1⟩

theorem Bounds.loss (h : Bounds p F base P)
    (j : ℝ → S) (x : ℝ → EReal)
    (hx : ∀ B, gammaInf p F (j B) B ≤ x B ∧ x B ≤ gammaSup p F (j B) B) :
    Tendsto (fun B => B^2 * (base - (x B).toReal)) atTop (𝓝 (-P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.interval (P-ε/2) (P+ε/2) (by linarith) (by linarith),
    eventually_gt_atTop (0:ℝ)] with B hB hp
  obtain ⟨_,hl,hu⟩ := hB _ _ (hx B).1 (hx B).2
  have h1 := (div_le_iff₀ (sq_pos_of_pos hp)).mp (le_sub_iff_add_le'.mpr hl)
  have h2 := (le_div_iff₀ (sq_pos_of_pos hp)).mp (sub_le_iff_le_add'.mpr hu)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem Bounds.capacity (h : Bounds p F base P) (j : ℝ → S) :
    Tendsto (fun B => B^2 * (base - (gammaSup p F (j B) B).toReal)) atTop (𝓝 (-P)) ∧
    Tendsto (fun B => B^2 * (base - (gammaInf p F (j B) B).toReal)) atTop (𝓝 (-P)) :=
  ⟨h.loss j _ (fun B => ⟨gamma_le p F (j B) B,le_rfl⟩),h.loss j _ (fun B => ⟨le_rfl,gamma_le p F (j B) B⟩)⟩

theorem Bounds.extended (h : Bounds p F base P) (j : ℝ → S) :
    Tendsto (fun B => ((B^2:ℝ):EReal) * ((base:EReal) - gammaSup p F (j B) B))
      atTop (𝓝 ((-P:ℝ):EReal)) ∧
    Tendsto (fun B => ((B^2:ℝ):EReal) * ((base:EReal) - gammaInf p F (j B) B))
      atTop (𝓝 ((-P:ℝ):EReal)) := by
  constructor
  · refine Tendsto.congr' ?_ (EReal.tendsto_coe.mpr (h.capacity j).1)
    filter_upwards [h.finite] with B hf
    rw [EReal.coe_mul,EReal.coe_sub,EReal.coe_toReal (hf (j B)).1.1 (hf (j B)).1.2]
  · refine Tendsto.congr' ?_ (EReal.tendsto_coe.mpr (h.capacity j).2)
    filter_upwards [h.finite] with B hf
    rw [EReal.coe_mul,EReal.coe_sub,EReal.coe_toReal (hf (j B)).2.1 (hf (j B)).2.2]

theorem loss_ratio {d : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : Tendsto (fun B => B^2 * d B) atTop (𝓝 c)) {s : ℝ} (hs : 0 < s) :
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (s*B) / d B) atTop (𝓝 (1/s^2)) := by
  constructor
  · filter_upwards [hd.eventually_const_lt hc] with B h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have h := (hd.comp (tendsto_id.const_mul_atTop hs)).div hd hc.ne'
  rw [div_self hc.ne'] at h
  refine Tendsto.congr' ?_ (h.div_const (s^2))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
  simp only [Pi.div_apply,Function.comp_apply,id_eq,mul_pow,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem Bounds.doubling (h : Bounds p F base P) (hp : P < 0) (j : ℝ → S) :
    let d := fun B => base - (gammaSup p F (j B) B).toReal
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (2*B) / d B) atTop (𝓝 (1/4)) := by
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using
    loss_ratio (neg_pos.mpr hp) (h.capacity j).1 (show (0:ℝ)<2 by norm_num)

end RenewableSelfRevision.Upper
