import RenewableSelfRevision.Airy.Taylor

/-! Strict generator inequalities give one-step exponential inequalities
for every sufficiently fine fair Euler mesh. The Taylor points vary over
a fixed compact product, so the step threshold is uniform in the state. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

def raw (d : ℝ → ℝ) (h x σ : ℝ) := x + (σ*h + h^2*d x)
def mean (d : ℝ → ℝ) (f : ℝ → ℝ) (h x : ℝ) :=
  (f (raw d h x 1) + f (raw d h x (-1)))/2

def params := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
theorem params_compact : IsCompact params := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

namespace Test
variable (F : Test) (d : ℝ → ℝ) (r : ℝ)

def G (x : ℝ) := F.q x/2 + d x*F.p x - r*F.f x

def expanded (h x : ℝ) (v : ℝ × ℝ × ℝ) :=
  d x*F.p x + ((1+h*d x)^2 * F.q (x+v.1*(1*h+h^2*d x)) +
    (-1+h*d x)^2 * F.q (x+v.2.1*(-1*h+h^2*d x)))/4 -
    (r*exp (v.2.2*(r*h^2)))*F.f x

theorem expanded_zero (x : ℝ) (v : ℝ × ℝ × ℝ) : F.expanded d r 0 x v = F.G d r x := by
  simp [expanded,G]
  ring

theorem exact_remainder (h x : ℝ) :
    ∃ v ∈ params, mean d F.f h x - exp (r*h^2)*F.f x = h^2 * F.expanded d r h x v := by
  obtain ⟨a,ha,he⟩ := F.taylor x (1*h+h^2*d x)
  obtain ⟨b,hb,hf⟩ := F.taylor x (-1*h+h^2*d x)
  obtain ⟨c,hc,hg⟩ := exp_step r h
  refine ⟨(a,b,c),⟨ha,hb,hc⟩,?_⟩
  rw [mean,raw,raw,he,hf,hg]
  simp only [expanded]
  ring

variable {d r} {K : Set ℝ} (hd : Continuous d) (hk : IsCompact K)
include hd hk

theorem generator {σ : ℝ} (hg : ∀ x ∈ K, 0 < σ * F.G d r x) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ K, 0 ≤ σ * (mean d F.f h x - exp (r*h^2)*F.f x) := by
  have he : ∀ᶠ h : ℝ in 𝓝 0, ∀ p ∈ K ×ˢ params, 0 < σ * F.expanded d r h p.1 p.2 := by
    refine (hk.prod params_compact).eventually_forall_of_forall_eventually ?_
    intro p hp
    have hc : Continuous (fun t : ℝ × (ℝ × ℝ × ℝ × ℝ) =>
        σ * F.expanded d r t.1 t.2.1 t.2.2) := by
      have hh := F.smooth
      unfold expanded
      fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt
      (by simpa only [expanded_zero] using hg p.1 hp.1)
  filter_upwards [he] with h hh x hx
  obtain ⟨v,hv,he'⟩ := F.exact_remainder d r h x
  rw [he',mul_left_comm]
  exact mul_nonneg (sq_nonneg _) (hh (x,v) ⟨hx,hv⟩).le

theorem generator_upper (hg : ∀ x ∈ K, F.G d r x < 0) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ K, mean d F.f h x ≤ exp (r*h^2)*F.f x := by
  filter_upwards [F.generator hd hk (σ:=-1) (r:=r)
    (fun x hx => by simpa using hg x hx)] with h hh x hx
  linarith [hh x hx]

theorem generator_lower (hg : ∀ x ∈ K, 0 < F.G d r x) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ K, exp (r*h^2)*F.f x ≤ mean d F.f h x := by
  filter_upwards [F.generator hd hk (σ:=1) (r:=r)
    (fun x hx => by simpa using hg x hx)] with h hh x hx
  linarith [hh x hx]

end Test
end RenewableSelfRevision.Airy
