import RenewableSelfRevision.Entry.Rates

noncomputable section
namespace RenewableSelfRevision.Size
open Filter Topology Set Real Finset Entry
open scoped Classical
variable {X Y : Experiment} {a : ℝ → ℕ → ℝ} {D : ℝ → ℝ} {d B ε : ℝ}

/-- Entry probabilities may vanish for some finite ages. A finite real
asymptotic price at a given capacity requires eventual positivity there. -/
structure Price (a : ℝ → ℕ → ℝ) (D : ℝ → ℝ) (d : ℝ) : Prop where
  nn : ∀ B n, 0 ≤ a B n
  pos : ∀ᶠ B in atTop, ∀ᶠ n in atTop, 0 < a B n
  time : ∀ᶠ B in atTop,
    Tendsto (fun n => -log (a B n)/(n:ℝ)) atTop (𝓝 (D B))
  size : Tendsto (fun B => B^2*D B) atTop (𝓝 d)

def charged (a : ℝ → ℕ → ℝ) (X : Experiment) : Experiment :=
  fun B ε n => a B n * X B ε n

theorem Price.fixed {w : ℝ → ℝ} (h : ∀ B, 0 < w B) :
    Price (fun B _ => w B) (fun _ => 0) 0 :=
  ⟨fun B _ => (h B).le,Eventually.of_forall fun _ => Eventually.of_forall fun _ => h _,
    Eventually.of_forall fun B =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (-log (w B)),
    by simp⟩

theorem Price.grows (ha : Price a D d) (hg : Growing X) : Growing (charged a X) := by
  filter_upwards [hg] with B hB ε η he hε n
  exact mul_le_mul_of_nonneg_left (hB ε η he hε n) (ha.nn _ _)

theorem eventual_bound {r : ℝ} (hh : higher X B ε < r) :
    ∀ᶠ n in atTop, X B ε n ≤ exp (n*r) := by
  filter_upwards [eventually_lt_of_limsup_lt hh,eventually_gt_atTop (0:ℕ)] with n hn hp
  exact le_of_not_gt fun h' => hn.not_ge ((Upper.rateOf_exp hp r).symm.trans_le
    (Upper.rateOf_mono n h'.le))

theorem higher_bound {r : ℝ} (h : ∀ᶠ n in atTop, X B ε n ≤ exp (n*r)) :
    higher X B ε ≤ r := by
  refine limsup_le_of_le (h:=?_)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  exact (Upper.rateOf_mono n hn).trans_eq (Upper.rateOf_exp hp _)

theorem shift_bound {c : ℕ → ℝ} (hc : ∀ᶠ n in atTop, 0 < c n)
    (ht : Tendsto (fun n => -log (c n)/(n:ℝ)) atTop (𝓝 d))
    (h : ∀ᶠ n in atTop, Y B ε n = c n * X B ε n) :
    higher Y B ε + d ≤ higher X B ε := by
  by_contra! h'
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h'
  obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real hr
  have he := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hq')
  have hf : higher Y B ε ≤ ((r-d:ℝ):EReal) := by
    refine higher_bound ?_
    filter_upwards [eventual_bound hq,h,hc,eventually_gt_atTop (0:ℕ),
      ht.eventually_const_lt (show d-(r-q) < d by linarith)] with n hn hw hC hp ht'
    rw [hw]
    refine (mul_le_mul_of_nonneg_left hn hC.le).trans ?_
    rw [← exp_log hC,←exp_add,exp_le_exp]
    linarith [(lt_div_iff₀ (Nat.cast_pos.mpr hp)).mp ht']
  rw [EReal.coe_sub,EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))] at hf
  exact hr'.not_ge hf

theorem higher_charged {c : ℕ → ℝ} (hc : ∀ᶠ n in atTop, 0 < c n)
    (ht : Tendsto (fun n => -log (c n)/(n:ℝ)) atTop (𝓝 d))
    (h : ∀ᶠ n in atTop, Y B ε n = c n * X B ε n) :
    higher Y B ε = higher X B ε - d := by
  apply le_antisymm
  · rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))]
    exact shift_bound hc ht h
  have h' : ∀ᶠ n in atTop, X B ε n = (c n)⁻¹ * Y B ε n := by
    filter_upwards [hc,h] with n hn hY
    rw [hY,inv_mul_cancel_left₀ hn.ne']
  have ht' : Tendsto (fun n => -log ((c n)⁻¹)/(n:ℝ)) atTop (𝓝 (-d)) := by
    simpa only [Real.log_inv,neg_div,neg_neg] using ht.neg
  have he := shift_bound (hc.mono fun _ hn => inv_pos.mpr hn) ht' h'
  rw [EReal.coe_neg] at he
  exact he

theorem gamma_charged (hc : ∀ᶠ n in atTop, 0 < a B n)
    (ht : Tendsto (fun n => -log (a B n)/(n:ℝ)) atTop (𝓝 d)) :
    gammaHi (charged a X) B = gammaHi X B - d := by
  have hh (e : ℝ) : higher (charged a X) B e = higher X B e - d :=
    higher_charged hc ht (Eventually.of_forall fun _ => rfl)
  apply le_antisymm
  · rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))]
    refine le_sInf ?_
    rintro _ ⟨e,he,rfl⟩
    rw [← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _)),←hh]
    exact sInf_le ⟨e,he,rfl⟩
  refine le_sInf ?_
  rintro _ ⟨e,he,rfl⟩
  rw [hh,EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)),EReal.sub_add_cancel]
  exact sInf_le ⟨e,he,rfl⟩


structure Scored (X : Experiment) (g c : ℝ) : Prop where
  nn : ∀ B ε n, 0 ≤ X B ε n
  grow : Growing X
  finite : ∀ᶠ B in atTop, Upper.finiteRate (gammaHi X B)
  loss : Tendsto (fun B => B^2 * (g - (gammaHi X B).toReal)) atTop (𝓝 c)

variable {g c : ℝ}

theorem score_estimates (h : Estimates X g c) (hn : ∀ B ε n, 0 ≤ X B ε n) :
    Scored X g (-c) :=
  ⟨hn,h.mono,h.capacity.1.mono fun _ hb => hb.1,h.capacity.2.1⟩

theorem Scored.charged (h : Scored X g c) (ha : Price a D d) :
    Scored (Size.charged a X) g (d+c) := by
  refine ⟨fun B ε n => mul_nonneg (ha.nn _ _) (h.nn _ _ _),ha.grows h.grow,?_,?_⟩
  · filter_upwards [h.finite,ha.pos,ha.time] with B hf hp ht
    rw [gamma_charged hp ht,←EReal.coe_toReal hf.1 hf.2,← EReal.coe_sub]
    exact ⟨EReal.coe_ne_top _,EReal.coe_ne_bot _⟩
  refine (ha.size.add h.loss).congr' ?_
  filter_upwards [h.finite,ha.pos,ha.time] with B hf hp ht
  rw [gamma_charged hp ht,EReal.toReal_sub hf.1 hf.2
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _),EReal.toReal_coe]
  ring

theorem Scored.base (h : Scored X g c) :
    Tendsto (fun B => (gammaHi X B).toReal) atTop (𝓝 g) := by
  have he := (tendsto_const_nhds (x:=g)).sub
    (h.loss.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
  rw [mul_div_cancel_left₀ _ (pow_pos hb 2).ne',sub_sub_cancel]

theorem Scored.lesser {g' c' : ℝ} (h : Scored X g c) (h' : Scored Y g' c')
    (hg : g < g') : ∀ᶠ B in atTop, gammaHi X B < gammaHi Y B := by
  filter_upwards [h.finite,h'.finite,h.base.eventually_lt h'.base hg] with B hx hy hu
  rw [←EReal.coe_toReal hx.1 hx.2,←EReal.coe_toReal hy.1 hy.2]
  exact EReal.coe_lt_coe_iff.mpr hu


end RenewableSelfRevision.Size

