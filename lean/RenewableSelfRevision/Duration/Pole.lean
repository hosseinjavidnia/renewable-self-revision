import RenewableSelfRevision.Duration.Boundary

/-! The inverse asymptotic follows by testing the response at a(1−a)
and a(1+a). Neither continuity nor exact equality at the inverse is assumed. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Filter Topology Set Real
variable {u a p : ℝ → ℝ} {ν K q : ℝ}

theorem isolated_asymptotic (hK : 0 < K)
    (hk : Tendsto (fun x => (u 0-u x)/(K*x^ν)) (𝓝[>] 0) (𝓝 1))
    (hi : ∀ᶠ θ in 𝓝[<] (u 0), Isolated u θ (a θ)) :
    Tendsto (fun θ => (u 0-θ)/(K*(a θ)^ν)) (𝓝[<] (u 0)) (𝓝 1) := by
  have ha := inverse_zero hK hk hi
  have hz := (tendsto_nhdsWithin_iff.mp ha).1
  have hl := relative_limit (b:=fun θ => 1-a θ) hk ha (by simpa using hz.const_sub 1)
  have hr := relative_limit (b:=fun θ => 1+a θ) hk ha (by simpa using hz.const_add 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [hi] with θ h
    have h1 := h.1.1
    have h2 := h.1.2
    have hx : a θ*(1-a θ) < a θ := by nlinarith
    refine div_le_div_of_nonneg_right ?_ (mul_pos hK (rpow_pos_of_pos h1 ν)).le
    exact sub_le_sub_left (h.2.1 _ ⟨mul_nonneg h1.le (sub_nonneg.mpr h2.le),
      hx.le.trans h2.le⟩ hx).le _
  · filter_upwards [hi,hz.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with θ h hb
    have h1 := h.1.1
    have hx : a θ < a θ*(1+a θ) := by nlinarith
    refine div_le_div_of_nonneg_right ?_ (mul_pos hK (rpow_pos_of_pos h1 ν)).le
    exact sub_le_sub_left (h.2.2 _ ⟨h1.le.trans hx.le,by nlinarith⟩ hx).le _

theorem general_pole (hK : 0 < K) (hν : 0 < ν) (hq : 0 < q)
    (hk : Tendsto (fun x => (u 0-u x)/(K*x^ν)) (𝓝[>] 0) (𝓝 1))
    (hi : ∀ᶠ θ in 𝓝[<] (u 0), Isolated u θ (a θ))
    (hp : ∀ᶠ θ in 𝓝[<] (u 0), p θ = π^2*q/(8*(a θ)^2)) :
    Tendsto (fun θ => p θ / ((π^2*q/8) * (K/(u 0-θ))^(2/ν)))
      (𝓝[<] (u 0)) (𝓝 1) := by
  have he := (isolated_asymptotic hK hk hi).rpow_const (p:=2/ν) (Or.inl one_ne_zero)
  rw [one_rpow] at he
  refine Tendsto.congr' ?_ he
  filter_upwards [hi,hp,self_mem_nhdsWithin] with θ h he hθ
  have hd : 0 < u 0 - θ := sub_pos.mpr hθ
  have ha : 0 < a θ := h.1.1
  rw [he,div_rpow hd.le (mul_pos hK (rpow_pos_of_pos ha ν)).le,
    mul_rpow hK.le (rpow_pos_of_pos ha ν).le,← rpow_mul ha.le,
    show ν*(2/ν) = 2 by field_simp,rpow_two,div_rpow hK.le hd.le]
  have h1 := rpow_pos_of_pos hd (2/ν)
  have h2 := rpow_pos_of_pos hK (2/ν)
  field_simp

end RenewableSelfRevision.Duration
