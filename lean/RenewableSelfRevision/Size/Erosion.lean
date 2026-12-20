import RenewableSelfRevision.Size.Roster

noncomputable section
namespace RenewableSelfRevision.Size
open Filter Topology Set Real Finset Entry
open scoped Classical
variable {X Y : Experiment} {a : ℝ → ℕ → ℝ} {D : ℝ → ℝ} {d B ε : ℝ}

variable {g c ξ : ℝ}

theorem optional (h : Scored X g c) (hy : ∀ B e n, 0 ≤ Y B e n)
    (hg : Growing Y) (hgap : ∃ q < g, ∀ᶠ B in atTop, gammaHi Y B ≤ q) :
    Scored (X+Y) g c ∧ ∀ᶠ B in atTop, gammaHi (X+Y) B = gammaHi X B := by
  let U := fun b : Bool => if b then Y else X
  have hn : ∀ b B e n, 0 ≤ U b B e n := by
    intro b;cases b
    · exact h.nn
    · exact hy
  have hm : ∀ b, Growing (U b) := by
    intro b;cases b
    · exact h.grow
    · exact hg
  have hu : unionMass U = X+Y := by
    funext B e n
    simp [unionMass,U,add_comm]
  obtain ⟨q,hq,hl⟩ := hgap
  have hh : ∀ᶠ B in atTop, gammaHi (X+Y) B = gammaHi X B := by
    filter_upwards [union_exact hn hm,hl,h.finite,h.base.eventually_const_lt hq] with B he ht hf hp
    have hc : (q:EReal) ≤ gammaHi X B := by
      rw [←EReal.coe_toReal hf.1 hf.2]
      exact EReal.coe_le_coe hp.le
    rw [←hu,he]
    apply le_antisymm
    · refine iSup_le fun b => ?_
      cases b
      · exact le_rfl
      · exact ht.trans hc
    exact le_iSup (fun b => gammaHi (U b) B) false
  refine ⟨⟨fun B e n => add_nonneg (h.nn _ _ _) (hy _ _ _),hu ▸ union_grows hm,?_,?_⟩,hh⟩
  · filter_upwards [hh,h.finite] with B he hf
    rwa [he]
  refine h.loss.congr' ?_
  filter_upwards [hh] with B he
  rw [he]

structure Denominator (a : ℝ → ℕ → ℝ) : Prop where
  pos : ∀ B n, 0 < a B n
  negligible : ∀ᶠ B in atTop, Tendsto (fun n => log (a B n)/(n:ℝ)) atTop (𝓝 0)

def ages (ξ : ℝ) (a : ℝ → ℕ → ℝ) (X : Experiment) : Experiment :=
  fun B e n => ξ^n * X B e n / a B n

theorem Denominator.price (h : Denominator a) :
    Price (fun B n => (a B n)⁻¹) (fun _ => 0) 0 := by
  refine ⟨fun _ _ => (inv_pos.mpr (h.pos _ _)).le,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => inv_pos.mpr (h.pos _ _),?_,
    by simp⟩
  filter_upwards [h.negligible] with B hb
  simpa only [Real.log_inv,neg_neg] using hb

theorem uneroded (h : Scored X g c) (ha : Denominator a) (hξ : 0 < ξ) :
    Scored (fun B e n => ages ξ a X B e n / ξ^n) g c := by
  have he : (fun B e n => ages ξ a X B e n / ξ^n) =
      charged (fun B n => (a B n)⁻¹) X := by
    funext B e n
    rw [ages,charged,mul_comm (ξ^n),div_right_comm,
      mul_div_cancel_right₀ _ (pow_pos hξ n).ne',div_eq_inv_mul]
  rw [he]
  simpa only [zero_add] using h.charged ha.price

theorem erosion_cost (ha : Denominator a) (hξ : 0 < ξ) :
    ∀ᶠ B in atTop, gammaHi (ages ξ a X) B = gammaHi X B - ((-log ξ:ℝ):EReal) := by
  have he : ages ξ a X = charged (fun B n => ξ^n / a B n) X := by
    funext B e n
    rw [ages,charged,div_mul_eq_mul_div]
  rw [he]
  filter_upwards [ha.negligible] with B hb
  refine gamma_charged
    (Eventually.of_forall fun n => div_pos (pow_pos hξ _) (ha.pos _ _)) ?_
  have ht := hb.sub_const (log ξ)
  rw [zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.log_div (pow_pos hξ n).ne' (ha.pos _ _).ne',Real.log_pow]
  have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp
  ring

end RenewableSelfRevision.Size
