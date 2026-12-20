import RenewableSelfRevision.Formation.Schedule
import RenewableSelfRevision.Predictor.Race

open Real Set Filter Topology RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Predictor
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- A trial uses one substrate. The first conversion can be followed by
relaxation; there is no second conversion using the same packet. -/
def strain (k b ℓ t : ℝ) := oneJump k (k+b) ℓ t

theorem strain_eq (k b ℓ t : ℝ) :
    strain k b ℓ t = exp (-(ℓ*t))*repair k (b-ℓ) t := by
  rw [strain,oneJump,repair,← intervalIntegral.integral_const_mul]
  congr 1
  ext s
  rw [mul_assoc, ← exp_add,mul_left_comm (exp _),← exp_add]
  ring_nf

variable {k K b ℓ t u d : ℝ}

theorem monotone_strain (hk : 0 ≤ k) (hK : k < K) (hb : ℓ ≤ b) (ht : 0 < t) :
    strain k b ℓ t < strain K b ℓ t := by
  rw [strain_eq,strain_eq]
  exact mul_lt_mul_of_pos_left (repair_strict hk (sub_nonneg.mpr hb) ht hK) (exp_pos _)

theorem strain_bounds (hk : 0 < k) (hl : 0 ≤ ℓ) (ht : 0 < t) :
    exp (-(ℓ*t))*repair k b t ≤ strain k b ℓ t ∧ strain k b ℓ t ≤ repair k b t := by
  constructor
  · rw [repair,strain,oneJump,←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.le (Continuous.intervalIntegrable
      (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    rw [mul_comm (exp _)]
    refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
    · apply mul_le_mul_of_nonneg_left _ hk.le
      rw [neg_mul]
    exact exp_le_exp.mpr (by nlinarith [hs.1])
  rw [repair,strain,oneJump]
  refine intervalIntegral.integral_mono_on ht.le (Continuous.intervalIntegrable
    (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  rw [neg_mul]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith [hs.2]))

theorem derivative (hk : 0 < k) (hb : 0 ≤ b) (ht : 0 < t) :
    let a := k+b
    let d := b/a^2*(1-exp (-(a*t))) + k/a*(exp (-(a*t))*t)
    0 < d ∧ HasDerivAt (fun x => repair x b t) d k := by
  intro a d
  have ha : 0 < a := by unfold a;linarith
  have hx : 0 < 1-exp (-(a*t)) := sub_pos.mpr (exp_lt_one_iff.mpr (by
    exact neg_lt_zero.mpr (by positivity)))
  refine ⟨add_pos_of_nonneg_of_pos (by positivity) (by positivity),?_⟩
  have h := (hasDerivAt_id k).add_const b
  have hf := ((hasDerivAt_id k).div h ha.ne').mul
    (((h.mul_const t).neg.exp).const_sub 1)
  have he : (fun x => repair x b t) =ᶠ[𝓝 k] (fun x => x/(x+b)*(1-exp (-((x+b)*t)))) := by
    filter_upwards [lt_mem_nhds hk] with x hx using repair_eq _ _ _ (by positivity)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hf using 1
  simp only [d,a,id_eq,one_mul,mul_one,Pi.neg_apply,Pi.div_apply]
  have h0 : 0 < k+b := ha
  field_simp
  ring

theorem derivative_strain (hk : 0 < k) (hb : ℓ ≤ b) (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun x => strain x b ℓ t) d k := by
  obtain ⟨hp,hd⟩ := derivative hk (sub_nonneg.mpr hb) ht
  simp only [strain_eq]
  exact ⟨_,mul_pos (exp_pos _) hp,hd.const_mul _⟩


def wall (A₁ A₀ V₁ V₀ d : ℝ) :=
  ((A₁*d*V₁ + (1-A₁*d)*V₀) + (A₀*d*V₀ + (1-A₀*d)*V₁))/2

theorem contrast {A₁ A₀ V₁ V₀ : ℝ} (ha : A₀ < A₁) (hv : V₀ < V₁) (hd : 0 < d) :
    let cov := (A₁*V₁+A₀*V₀)/2 - ((A₁+A₀)/2)*((V₁+V₀)/2)
    cov = (A₁-A₀)*(V₁-V₀)/4 ∧ 0 < cov ∧
    wall A₁ A₀ V₁ V₀ d - (V₁+V₀)/2 = (d/2)*(A₁-A₀)*(V₁-V₀) ∧
    (V₁+V₀)/2 < wall A₁ A₀ V₁ V₀ d ∧
    (∀ a, wall a a V₁ V₀ d = (V₁+V₀)/2) ∧
    (∀ p : ℝ, 0 < p → (V₁+V₀)/2 < wall (p*A₁) (p*A₀) V₁ V₀ d) := by
  intro cov
  have hp := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hv)
  have hc : cov = (A₁-A₀)*(V₁-V₀)/4 := by unfold cov;ring
  refine ⟨hc,by rw [hc];positivity,?_,?_,?_,?_⟩
  · unfold wall;ring
  · unfold wall;linarith [mul_pos hd hp]
  · intro a;unfold wall;ring
  intro p h
  unfold wall
  linarith [mul_pos h (mul_pos hd hp)]

def displacement (E₀ E J reject ζ ℓ t : ℝ) (strained : Bool) :=
  if J+reject ≤ E₀+(if strained then E else 0) then repair ζ ℓ t else 0

theorem transport {E₀ E J reject ζ : ℝ} (h0 : E₀ < J) (hr : 0 ≤ reject)
    (h1 : J+reject < E₀+E) (hz : 0 < ζ) (hl : 0 ≤ ℓ) (ht : 0 < t) :
    displacement E₀ E J reject ζ ℓ t false = 0 ∧
    displacement E₀ E J reject ζ ℓ t true = repair ζ ℓ t ∧
    0 < repair ζ ℓ t :=
  ⟨if_neg (by simp;linarith),if_pos (by simpa using h1.le),(repair_range hz hl ht).1⟩

theorem pressure {B I J D a : ℝ} (hJ : J ∈ Icc (0:ℝ) B)
    (hd : B < D) (hi : D < I-B) (ha : a ∈ Icc (B-J) B) :
    a < D ∧ B < a+I-D ∧ a+I ≤ B+I ∧ min B (a+I-D) = B := by
  have hp : B < a+I-D := by linarith [ha.1,hJ.2]
  exact ⟨ha.2.trans_lt hd,hp,add_le_add_right ha.2 _,min_eq_left hp.le⟩

end RenewableSelfRevision.Hardware
