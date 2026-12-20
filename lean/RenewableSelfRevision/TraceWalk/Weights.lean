import RenewableSelfRevision.TraceWalk.Sandwich
import RenewableSelfRevision.TraceWalk.WalkLaw
import RenewableSelfRevision.TraceWalk.Boundary
import RenewableSelfRevision.Upper.Transfer

/-! Weights on the polygonal and limiting paths, with the original attempted
step functional and the original conditioning at each integer step. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
variable (hv : ∀ i, 0 < v i) {T : ℝ} (ht : 0 ≤ T) (x : ι → ℝ)
  (J : Set (ℝ × C(Time T,ι → ℝ)))

def lift := (fun z : ℝ × C(Time T,Space ι) => (z.1,Wiener.project (readout ι) T z.2)) ⁻¹' J

theorem lift_closed (h : IsClosed J) : IsClosed (lift J) :=
  h.preimage (continuous_fst.prodMk ((Wiener.project_continuous _ _).comp continuous_snd))

theorem lift_open (h : IsOpen J) : IsOpen (lift J) :=
  h.preimage (continuous_fst.prodMk ((Wiener.project_continuous _ _).comp continuous_snd))

def windowMass (d : ℝ) :=
  ∫ w, Upper.weight ht (price v m) (lift J) (d,w)
    ∂((chain v hv).sequenceLaw (T:=T) (increment v) () (scale v B) : Measure C(Time T,Space ι))

def value :=
  ∫ w, Upper.weight ht (price v m) (lift J) (0,w) ∂Wiener.window (walk v hv) T

def target :=
  ∫ w in Wiener.project (readout ι) T ⁻¹' Wiener.reflectedEvent T G x,
    Wiener.terminalWeight ht (price v m) w ∂Wiener.window (walk v hv) T

theorem value_integral (h : MeasurableSet J) :
    value v m hv ht J =
      ∫ w in Wiener.project (readout ι) T ⁻¹' {p | (0,p) ∈ J},
        Wiener.terminalWeight ht (price v m) w ∂Wiener.window (walk v hv) T := by
  have ha : MeasurableSet {p | (0,p) ∈ J} := h.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator (ha.preimage (Wiener.project_continuous _ _).measurable)]
  unfold value
  apply integral_congr_ae
  filter_upwards with w
  simp only [Upper.weight,lift,Set.indicator,Set.mem_preimage,Set.mem_setOf_eq]

variable {G x} {γ : ℝ} (hg : Joint.Geometry G γ)
include hg

theorem outside_value :
    value v m hv ht (outside G x T) = target v m G hv ht x := by
  rw [value_integral v m hv ht _ (outside_closed ..).measurableSet,target]
  rw [show {p | (0,p) ∈ outside G x T} = Wiener.reflectedEvent T G x from
    Set.ext (outside_zero G x T hg.compact.isClosed ⟨_,hg.box⟩)]

theorem inside_value (hx : 0 ≤ x) (hi : Room G x) :
    value v m hv ht (inside G x T) = target v m G hv ht x := by
  rw [value_integral v m hv ht _ (inside_open _ _ _ hg.down).measurableSet,target]
  have hs := strict_ae hg ht (noise v hv) hx hi
    (fun r => ⟨rate v (fun _ => r),rate_drift v _ _ (walk_diagonal v hv) hv⟩)
  rw [noise,← Wiener.project_window] at hs
  have hh := ae_of_ae_map (Wiener.project_continuous _ _).measurable.aemeasurable hs
  exact setIntegral_congr_set (show _ =ᵐ[Wiener.window (walk v hv) T] _ from hh.mono
    fun _ h => propext h)

theorem mass_upper {B : ℝ} (hb : 0 < B) (hx : 0 ≤ x) {y : ι → ℝ} (hy : x ≤ y) :
    mass v m G B (horizon T (scale v B)) y ≤
      windowMass v m B hv ht (outside G x T) (2 * error v B) := by
  rw [expectation v m G B _ hv,windowMass,sequenceLaw,distribution_integral]
  apply Law.expect_mono
  intro w hw
  by_cases ha : accepted G B y w
  · have hh : (_,_) ∈ lift (outside G x T) :=
      show (2 * error v B,(chain v hv).scaledPath (increment v) () T (scale v B) w) ∈ _
        from upper v hv hg.down hg.nn hb hx hy ha
    rw [scored,if_pos ha,Upper.weight,Set.indicator_of_mem hh,Wiener.terminalWeight,
      Wiener.lastTime,terminal_eq v m B hv ht hw]
  · rw [scored,if_neg ha]
    exact Upper.weight_nn .. 

theorem mass_lower {B : ℝ} (hb : 0 < B) {d : ℝ} (hd : 0 ≤ d)
    {y : ι → ℝ} (hy : 0 ≤ y) (hxy : ∀ i, y i ≤ x i + d) :
    windowMass v m B hv ht (inside G x T) (d + B⁻¹) ≤
      mass v m G B (horizon T (scale v B)) y := by
  rw [expectation v m G B _ hv,windowMass,sequenceLaw,distribution_integral]
  apply Law.expect_mono
  intro w hw
  by_cases hp : (d + B⁻¹,(chain v hv).scaledPath (increment v) () T (scale v B) w)
      ∈ lift (inside G x T)
  · have ha := lower v hv hg.down ht hb hw hy hd hxy hp
    rw [scored,if_pos ha,Upper.weight,Set.indicator_of_mem hp,Wiener.terminalWeight,
      Wiener.lastTime,terminal_eq v m B hv ht hw]
  · rw [Upper.weight,Set.indicator_of_notMem hp,scored]
    split
    · rw [multiplier_eq]
      exact (Real.exp_pos _).le
    · exact le_rfl

end RenewableSelfRevision.TraceWalk
