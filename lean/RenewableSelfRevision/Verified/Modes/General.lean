import RenewableSelfRevision.Verified.Modes.Second
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

theorem general_limit (N : ℕ → ℕ) {f g w : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hw : Continuous w)
    (r : ℕ → ℕ → ℝ) (hr : ∀ n, Monotone (r n))
    {s t : ℝ} (h0 : ∀ n, r n 0 = s) (h1 : ∀ n ≥ 1, r n (N n) = t)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < N n, r n (k+1) - r n k < δ) :
    Tendsto (fun n => left f w (r n) (N n)) atTop (𝓝 (parts f g w s t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := ∫ x in s..t, |g x|
  have hb : 0 ≤ B := intervalIntegral.integral_nonneg
    (by simpa only [h0,h1 1 le_rfl] using hr 1 (Nat.zero_le (N 1))) (fun _ _ => abs_nonneg _)
  let e := ε / (B+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s:=Icc s t) hw.continuousOn) e he
  filter_upwards [eventually_ge_atTop 1,hmesh δ hδ] with n hn hm
  have hp (k) (hk : k < N n) (x : ℝ) (hx : x ∈ Icc (r n k) (r n (k+1))) :
      |w x - w (r n (k+1))| ≤ e := by
    have hl := hr n (Nat.zero_le k)
    have hh := hr n (Nat.succ_le_of_lt hk)
    rw [h0] at hl
    rw [h1 n hn] at hh
    have h := hu x ⟨hl.trans hx.1,hx.2.trans hh⟩ (r n (k+1))
      ⟨(hl.trans hx.1).trans hx.2,hh⟩ (by
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact (sub_le_sub_left hx.1 _).trans_lt (hm k hk))
    rw [Real.dist_eq] at h
    exact h.le
  have h := bound_left hd hg hw (hr n) hp
  rw [h0,h1 n hn] at h
  rw [Real.dist_eq]
  refine h.trans_lt (show B * e < ε from ?_)
  have : (B+1)*e = ε := by unfold e; field_simp
  linarith


structure Mesh (s t : ℝ≥0) where
  N : ℕ → ℕ
  p : ℕ → ℕ → ℝ≥0
  mono : ∀ n, Monotone (p n)
  start : ∀ n, p n 0 = s
  last : ∀ n ≥ 1, p n (N n) = t
  fine : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ k < N n, (p n (k+1) : ℝ) - p n k < δ

def uniform {s t : ℝ≥0} (h : s ≤ t) : Mesh s t where
  N := id
  p := grid s t
  mono := grid_mono s t
  start n := by simp [grid]
  last n hn := NNReal.eq (ticks_end h n hn)
  fine := ticks_fine h

namespace Mesh
variable {s t : ℝ≥0} (R : Mesh s t)
def real (n k : ℕ) : ℝ := R.p n k

theorem limit {f g w : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hw : Continuous w) :
    Tendsto (fun n => left f w (R.real n) (R.N n)) atTop (𝓝 (parts f g w s t)) :=
  general_limit R.N hd hg hw _ (fun n _ _ h => NNReal.coe_le_coe.mpr (R.mono n h))
    (fun n => congrArg NNReal.toReal (R.start n))
    (fun n hn => congrArg NNReal.toReal (R.last n hn)) R.fine

def weights (f : ℝ → ℝ) (n k : ℕ) : ℝ →L[ℝ] ℝ :=
  f (R.real n k) • ContinuousLinearMap.id ℝ ℝ

def sum (f : ℝ → ℝ) (n : ℕ) := Wiener.testSum (R.p n) (R.N n) (R.weights f n)
def v (f : ℝ → ℝ) (n : ℕ) := Wiener.testVar scalar (R.p n) (R.N n) (R.weights f n)

theorem law (f : ℝ → ℝ) (n : ℕ) :
    HasLaw (R.sum f n) (gaussianReal 0 (R.v f n)) Noise.BM :=
  Wiener.weighted_partition scalar (R.mono n) (R.N n) (R.weights f n)

theorem sum_limit {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (w : Path) :
    Tendsto (fun n => R.sum f n w) atTop (𝓝 (X f g s t w)) := by
  have he (n) : R.sum f n w = left f (fun u => w u.toNNReal) (R.real n) (R.N n) := by
    simp [sum,Wiener.testSum,weights,left,real]
  simp_rw [he]
  exact R.limit hd hg (show Continuous (fun u : ℝ => w u.toNNReal) by fun_prop)

theorem var_limit {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    Tendsto (fun n => (R.v f n : ℝ)) atTop (𝓝 (∫ x in (s:ℝ)..(t:ℝ), f x ^ 2)) := by
  have he (n) : (R.v f n : ℝ) = left (fun u => f u ^ 2) id (R.real n) (R.N n) := by
    rw [v,Wiener.testVar,NNReal.coe_sum,left]
    apply Finset.sum_congr rfl
    intro k _
    rw [NNReal.coe_mul,Wiener.energy_real,Wiener.dt,NNReal.coe_sub (R.mono n (Nat.le_succ k))]
    simp [weights,scalar,real,mul_comm]
  simp_rw [he]
  let d := fun x => 2 * f x * g x
  have hd' (x) : HasDerivAt (fun u => f u ^ 2) (d x) x := by
    simpa [d,Pi.pow_def] using (hd x).pow 2
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hc : Continuous d := by unfold d; fun_prop
  have e : (∫ x in (s:ℝ)..(t:ℝ), f x ^ 2) = parts (fun x => f x ^ 2) d id s t := by
    have hu := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u:=fun x => f x ^ 2) (v:=id) (v':=fun _ => 1) (fun x _ => hd' x)
      (fun x _ => hasDerivAt_id x) (hc.intervalIntegrable s t)
      (continuous_const.intervalIntegrable _ _)
    simpa [parts] using hu
  rw [e]
  exact R.limit hd' hc continuous_id
end Mesh

end RenewableSelfRevision.Modes
