import RenewableSelfRevision.Boundary.Wait

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Exposure
open Real Topology Filter
variable {a g d h T : ℝ}

def f (d g T : ℝ) := d*g/(d+g)*exp (-(g*T))
def base (d g a T : ℝ) := g*a^2/((d+g)*(2*a+d))*exp (-((a+d)*T))
def edge (h g T : ℝ) := h*g*exp (g*T)/(g-h*exp (g*T))

theorem survival (hg : 0 ≤ g) (ht : 0 ≤ T) :
    (Boundary.Clock.timer g).real (Boundary.Clock.quiet g T) = exp (-(g*T)) := by
  rw [MeasureTheory.measureReal_def,Boundary.Clock.one hg ht,ENNReal.toReal_ofReal (exp_pos _).le]

theorem balance (ha : 0 < a) (hg : 0 < g) (hd : 0 ≤ d) (T : ℝ) :
    let b := g/((d+g)*(2*a+d))
    let x := b*(a+d)
    let y := b*a
    let z := d/(d+g)
    x+y+z=1 ∧ y ≤ x ∧ x*a=y*(a+d) ∧ (x+y)*d=z*g ∧
      (x+y)*d*exp (-(g*T)) = f d g T ∧ y*a*exp (-((a+d)*T)) = base d g a T ∧
      z*g*exp (-(d*T)) = f g d T := by
  dsimp only [base,f]
  have hw : 0 < 2*a+d := by positivity
  have hk : 0 < d+g := by positivity
  refine ⟨?_,mul_le_mul_of_nonneg_left (by linarith) (by positivity),?_⟩
  · field_simp;ring
  refine ⟨by ring,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem crossing (hd : 0 ≤ d) (hg : 0 < g) (hu : h < g*exp (-(g*T))) :
    h ≤ f d g T ↔ edge h g T ≤ d := by
  rw [exp_neg,←div_eq_mul_inv,lt_div_iff₀ (exp_pos _)] at hu
  rw [f,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),le_div_iff₀ (by positivity),
    edge,div_le_iff₀ (sub_pos.mpr hu)]
  constructor <;> intro <;> linarith

theorem separation (hd : 0 < d) (hg : 0 < g) (ht : 0 < T) (h : a+d < g) :
    f d g T < d/(d+g)*g*exp (-((a+d)*T)) := by
  rw [f,div_mul_eq_mul_div d (d+g) g]
  exact mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right h ht))) (by positivity)

theorem feasible (ha : 0 < a) (hg : 0 < g) (T : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h < g*exp (-(g*T)) ∧ h < base (edge h g T) g a T := by
  have he : edge 0 g T = 0 := by simp [edge]
  have hc : ContinuousAt (fun h => base (edge h g T) g a T) 0 := by
    have hu : ContinuousAt (fun h => edge h g T) 0 := by
      unfold edge
      fun_prop (disch := simp [hg.ne'])
    have hp : (edge 0 g T+g)*(2*a+edge 0 g T) ≠ 0 := by rw [he];positivity
    unfold base
    fun_prop (disch := assumption)
  have hl : (0:ℝ) < base (edge 0 g T) g a T := by rw [he];unfold base;positivity
  exact ((continuousAt_id.eventually_lt continuousAt_const (by
    change 0 < g*exp (-(g*T)); positivity)).and
    (continuousAt_id.eventually_lt hc hl)).filter_mono nhdsWithin_le_nhds

theorem rare (hg : 0 < g) (T : ℝ) :
    Tendsto (fun d => f d g T) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun d => f d g T) 0 := by
    unfold f
    fun_prop (disch := simp [hg.ne'])
  simpa [f] using (hc.continuousWithinAt (s:=Set.Ioi 0)).tendsto

end RenewableSelfRevision.HistoricalBasal.Exposure
