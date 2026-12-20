import RenewableSelfRevision.Duration.Basic

/-! A threshold may sit at a jump. Only the two strict signs off the
threshold and an asymptotic response at zero are used below. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Filter Topology Set Real
variable {u a : ℝ → ℝ} {ν K θ d : ℝ}

def Isolated (u : ℝ → ℝ) (θ d : ℝ) :=
  d ∈ Ioo (0:ℝ) 1 ∧ (∀ x ∈ Icc (0:ℝ) 1, x < d → θ < u x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, d < x → u x < θ)

theorem width_intervals {S : Type*} {f : ℝ → ℝ → S → ℝ}
    (hm : AntitoneOn u (Icc (0:ℝ) 1)) (hi : Isolated u θ d)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ i, |f B x i-u x| < ε)
    (l r : ℝ) (hl : 0 ≤ l) (hl' : l < d) (hr : d < r) (hr' : r ≤ 1) :
    ∀ᶠ B in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ i,
      (x ≤ l → θ < f B x i) ∧ (θ ≤ f B x i → x < r) := by
  have ha : l ∈ Icc (0:ℝ) 1 := ⟨hl,hl'.le.trans (hr.le.trans hr')⟩
  have hb : r ∈ Icc (0:ℝ) 1 := ⟨hl.trans (hl'.le.trans hr.le),hr'⟩
  filter_upwards [hu _ (sub_pos.mpr (hi.2.1 l ha hl')),hu _ (sub_pos.mpr (hi.2.2 r hb hr))]
    with B h1 h2 x hx i
  constructor
  · intro h
    linarith [(abs_lt.mp (h1 x hx i)).1,hm hx ha h]
  · intro h
    by_contra! h'
    linarith [(abs_lt.mp (h2 x hx i)).2,hm hb hx h']

theorem inverse_zero (hK : 0 < K)
    (hk : Tendsto (fun x => (u 0-u x)/(K*x^ν)) (𝓝[>] 0) (𝓝 1))
    (hi : ∀ᶠ θ in 𝓝[<] (u 0), Isolated u θ (a θ)) :
    Tendsto a (𝓝[<] (u 0)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,hi.mono fun _ h => h.1.1⟩
  · exact fun _ h => hi.mono fun _ h' => h.trans h'.1.1
  · intro ε hε
    have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (min ε 1) ∧ u x < u 0 := by
      filter_upwards [hk.eventually_const_lt one_pos,self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hε one_pos))]
        with x hh hx hx'
      refine ⟨⟨hx,hx'⟩,sub_pos.mp ?_⟩
      exact (div_pos_iff_of_pos_right (mul_pos hK (rpow_pos_of_pos hx ν))).mp hh
    obtain ⟨x,hx,hx'⟩ := hu.exists
    filter_upwards [hi,eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx')] with θ h hθ
    have he : a θ ≤ x := by
      by_contra! h'
      exact (show u x < θ from hθ).not_ge (h.2.1 x ⟨hx.1.le,hx.2.le.trans (min_le_right ..)⟩ h').le
    exact he.trans_lt (hx.2.trans_le (min_le_left ..))

theorem relative_limit {b : ℝ → ℝ}
    (hk : Tendsto (fun x => (u 0-u x)/(K*x^ν)) (𝓝[>] 0) (𝓝 1))
    (ha : Tendsto a (𝓝[<] (u 0)) (𝓝[>] 0))
    (hb : Tendsto b (𝓝[<] (u 0)) (𝓝 1)) :
    Tendsto (fun θ => (u 0-u (a θ*b θ))/(K*(a θ)^ν)) (𝓝[<] (u 0)) (𝓝 1) := by
  obtain ⟨ha',hp⟩ := tendsto_nhdsWithin_iff.mp ha
  have he := hb.eventually_const_lt one_pos
  have hab : Tendsto (fun θ => a θ*b θ) (𝓝[<] (u 0)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha'.mul hb,?_⟩
    filter_upwards [hp,he] with θ h h'
    exact mul_pos h h'
  have hl := (hk.comp hab).mul (hb.rpow_const (p:=ν) (Or.inl one_ne_zero))
  rw [one_rpow,mul_one] at hl
  refine Tendsto.congr' ?_ hl
  filter_upwards [hp,he] with θ h h'
  simp only [Function.comp_apply,mul_rpow (show 0 < a θ from h).le h'.le]
  rw [← mul_assoc,← div_div,div_mul_cancel₀ _ (rpow_pos_of_pos h' ν).ne']

end RenewableSelfRevision.Duration
