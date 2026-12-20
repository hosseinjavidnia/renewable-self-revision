import RenewableSelfRevision.Probe.Widths
import RenewableSelfRevision.RobinPass.Endpoint
import RenewableSelfRevision.Perron.Mass

/-! No change in the physical reference law. Remove the terminal Perron
vector and use the exact one-coordinate pressure with a width determined
independently of the operating chain. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Upper Markov Markov.Law
open Joint Reserve Lower Real
open scoped Classical
variable {S Z A κ : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype Z] [Fintype κ]
    (M : Perron.Block S A) (Q : Law Z A) (f : Z → S) (o : Z)
    (L : κ → Z → A → List ℝ) (W : Z → A → List ℝ)
    {a : ℝ} (F : ℝ → Z → List A → Prop)

def flat {Z A : Type*} (F : ℝ → Z → List A → Prop) (B _ : ℝ) := F B

structure Shadow : Prop where
  rows : ∀ z a, M.eigen.law.p (f z) a = Q.p z a
  destination : ∀ z a, 0 < Q.p z a → f (Q.dest z a) = M.dest (f z) a

omit [Fintype Z] in
theorem weights (h : Shadow M Q f) :
    Factor Q (physical M f) (flat F) (log M.eigen.root) 0 (log M.distortion) ∧
    normalization Q (physical M f) (flat F) (log M.eigen.root) 0 (log M.distortion) := by
  have hc : 0 < M.distortion := zero_lt_one.trans_le M.distortion_ge
  have hu := M.lift_weights Q f h.rows h.destination
  constructor
  · intro B ε _ _ i w _
    have hh := M.shadow_upper (f i) w.length {w} (by simp)
    simpa [Joint.physical,exp_add,exp_nat_mul,exp_log M.eigen.pos,exp_log hc,hu,
      mul_comm M.distortion] using (show M.weight (f i) w ≤ M.distortion*M.eigen.root^w.length*
        M.eigen.law.weightPath (f i) w from by simpa using hh)
  · intro B ε _ _ i w _
    have hh := M.shadow_lower (f i) w.length {w} (by simp)
    simpa [Joint.physical,exp_sub,exp_nat_mul,exp_log M.eigen.pos,exp_log hc,hu,
      div_eq_mul_inv,mul_comm M.distortion⁻¹] using (show M.distortion⁻¹*M.eigen.root^w.length*
        M.eigen.law.weightPath (f i) w ≤ M.weight (f i) w from by simpa using hh)

def price (v a : ℝ) := π^2*v/(8*a^2)
def linear := fun _ : Unit => ContinuousLinearMap.id ℝ ℝ

theorem single_price (hv : 0 < Duration.variance Q o W) (ha : 0 < a) :
    threshold Q o (net W) linear (0 : ℝ →L[ℝ] ℝ) (RobinPass.interval a) =
      -price (Duration.variance Q o W) a := by
  let X := ContinuousLinearMap.pi linear
  let D := lawMap Q o (net W)
  have he : threshold Q o (net W) linear (0 : ℝ →L[ℝ] ℝ) (box Unit) = -chi X D :=
    trivial_price _ _
  have hs := threshold_scale Q o (net W) linear (0 : ℝ →L[ℝ] ℝ) box_geometry ha
  have hh : chi X D = π^2*Duration.variance Q o W/8 := RobinPass.single_chi X D hv
  rw [he,hh,neg_neg] at hs
  rw [RobinPass.interval,price,← neg_inj,neg_neg,hs]
  field_simp

theorem quiet_upper (h : Shadow M Q f)
    (hm : Duration.mean Q o W = 0) (hv : 0 < Duration.variance Q o W)
    (ha : a ∈ Ioc (0:ℝ) 1) {d : ℝ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hn : ∀ᶠ B in atTop, 0 ≤ d B)
    (ht : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → F B i w →
      ∃ x, 0 ≤ x ∧ Q.endpoints (fun _ : Unit => W)
        (inRegion (RobinPass.interval a) ((1+d B)*B)) x i w)
    {r : ℝ} (hr : -price (Duration.variance Q o W) a < r) :
    Ordered (physical M f) (flat F) (log M.eigen.root) r := by
  rw [← single_price Q o W hv ha.1] at hr
  refine upper_estimate Q o (net W) (fun _ : Unit => W) linear (0 : ℝ →L[ℝ] ℝ)
    hm (fun _ _ _ => rfl) (interval_geometry ha) ?_ hd hn (weights M Q f F h).1 ?_ hr
  · exact ht.mono fun _ h' _ _ => h'
  · intro z
    exact ⟨0,fun _ _ _ _ _ _ _ _ => by simp [priceMap]⟩

theorem quiet (h : Shadow M Q f)
    (hm : Duration.mean Q o W = 0) (hv : 0 < Duration.variance Q o W)
    (hl : ∀ j, Duration.mean Q o (L j) < 0)
    (ha : a ∈ Ioc (0:ℝ) 1) {d : ℝ → ℝ}
    (ht : Readiness Q F L (fun _ : Unit => W) (RobinPass.interval a) d) :
    Bounds (physical M f) (flat F) (log M.eigen.root) (-price (Duration.variance Q o W) a) := by
  refine ⟨fun _ _ => M.weight_nn _ _,fun _ _ _ _ _ _ _ h' => h',
    fun _ => quiet_upper M Q f o W F h hm hv ha ht.vanish ht.nonneg ht.outer,?_⟩
  intro r hr
  rw [← single_price Q o W hv ha.1] at hr
  refine lower_estimate Q o (net W) L (fun _ : Unit => W) linear (0 : ℝ →L[ℝ] ℝ)
    hm hl (fun _ _ _ => rfl) (interval_geometry ha) ?_ ht.vanish ht.nonneg
    (weights M Q f F h).2 hr
  exact ht.inner.mono fun _ h' _ _ i w ha' _ => h' i w ha'

end RenewableSelfRevision.Probe
