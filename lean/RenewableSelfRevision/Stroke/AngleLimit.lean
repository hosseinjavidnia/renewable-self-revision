import RenewableSelfRevision.Stroke.Scale
import RenewableSelfRevision.Robin.Root

/-! No pole division before taking the limit in the discrete end equation. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {p : ℕ → ℕ} {u k : ℕ → ℝ} {l K : ℝ}

theorem scaled_low (hp : Tendsto p atTop atTop) : scaled p (low ∘ p) (π/2) := by
  have h := ((tendsto_natCast_div_add_atTop (3/2:ℝ)).mul_const (π/2)).comp hp
  rw [one_mul] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,low]
  field_simp

theorem scaled_high (hp : Tendsto p atTop atTop) : scaled p (high ∘ p) π := by
  have h := ((tendsto_natCast_div_add_atTop (2:ℝ)).mul_const π).comp hp
  rw [one_mul] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,high]
  ring

theorem edge_limit (hp : Tendsto p atTop atTop) (hu : scaled p u l) (hk : scaled p k K)
    (he : ∀ᶠ n in atTop, sin (((p n:ℝ)+2)*k n) =
      ratio ρ (u n)*sin (((p n:ℝ)+1)*k n)) :
    K*cos K = -(ρ.val*l)*sin K := by
  have hs := scaled_add hp hk
  have h1 := scaled_sin hp hk
  have h2 := scaled_cos hp hk
  have h3 := scaled_ratio ρ hp hu
  unfold scaled at h1 h2 h3
  have h4 := (h3.sub h2).mul ((continuous_sin.tendsto K).comp hs)
  rw [sub_zero,show l * -ρ.val = -(ρ.val*l) by ring] at h4
  apply tendsto_nhds_unique (h1.mul ((continuous_cos.tendsto K).comp hs))
  refine h4.congr' ?_
  filter_upwards [he] with n hn
  rw [show ((p n:ℝ)+2)*k n = ((p n:ℝ)+1)*k n + k n by ring,sin_add] at hn
  dsimp
  linear_combination -(p n:ℝ) * hn

theorem angle_result (hp : Tendsto p atTop atTop) (hu : scaled p u l)
    (hs : ∀ᶠ n in atTop, 0 ≤ u n)
    (hk : scaled p (fun n => angle ρ (p n) (u n)) K) :
    K ∈ Set.Ioo 0 π ∧ Robin.beta K = ρ.val*l ∧ K^2 = Robin.eigen (ρ.val*l) := by
  have hl := le_of_tendsto_of_tendsto (scaled_low hp) hk
    (.of_forall fun n => mul_le_mul_of_nonneg_left (angle_mem ρ (u n) (p n)).1 (by positivity))
  have hr := le_of_tendsto_of_tendsto hk (scaled_high hp)
    (.of_forall fun n => mul_le_mul_of_nonneg_left (angle_mem ρ (u n) (p n)).2 (by positivity))
  have he := edge_limit ρ hp hu hk (hs.mono fun n hn => boundary ρ (u n) (p n) hn)
  have hc : K < π := by
    refine lt_of_le_of_ne hr fun h => ?_
    rw [h,cos_pi,sin_pi] at he
    linarith [pi_pos]
  have hI : K ∈ Set.Ioo 0 π := ⟨pi_div_two_pos.trans_le hl,hc⟩
  have hβ : Robin.beta K = ρ.val*l := by
    rw [Robin.beta,div_eq_iff (sin_pos_of_pos_of_lt_pi hI.1 hI.2).ne']
    linarith
  exact ⟨hI,hβ,by rw [← hβ,Robin.trig_eigen hI]⟩

theorem angle_box (B : ℕ) : B*angle ρ B s ∈ Set.Icc (0:ℝ) π := by
  have ht := interior (angle_mem ρ s B)
  exact ⟨mul_nonneg (by positivity) ht.1.le,by linarith [ht.1,ht.2]⟩

end RenewableSelfRevision.Stroke
