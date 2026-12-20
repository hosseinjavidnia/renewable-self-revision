import RenewableSelfRevision.Verified.Parent.ParentLifetime

noncomputable section
namespace RenewableSelfRevision.Parent.Diagnostic
open HistoricalBasal HistoricalBasal.Repaired HistoricalBasal.Repaired.State Channel
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped ENNReal Classical

def adverse : Finset Channel := {damage,death,hostile}
def delta (a : Rates) := a.d+(a.δ+a.ρ)
def enabled (on : Bool) := if on then active intact else adverse

def entry (a : Rates) (on : Bool) :=
  if uptake ∈ enabled on then (a.rates uptake).1 else 0

theorem contrast (a : Rates) : entry a false = 0 ∧ entry a true = a.u ∧
    entry a false ≠ entry a true := by
  simp [entry,enabled,adverse,active,Rates.rates,a.hu.ne]

def acquired (on : Bool) (t : ℝ) :=
  {w : History | uptake ∈ enabled on ∧ w 0 ∈ win (enabled on) uptake ∧ w 0 uptake ≤ t}

theorem disabled (t : ℝ) : acquired false t = ∅ := by
  ext w
  simp [acquired,enabled,adverse]

theorem uptake_chance (a : Rates) {t : ℝ} (ht : 0 ≤ t) :
    (draws a.rates).real (acquired true t) = Renewal.pulse a.u (delta a) t := by
  have he : acquired true t = (Function.eval 0) ⁻¹'
      (win (active intact) uptake ∩ {x | x uptake ∈ Iic t}) := by
    ext x; simp [acquired,enabled,active]
  have hm : MeasurableSet (win (active intact) uptake ∩ {x | x uptake ∈ Iic t}) :=
    (win_meas _ _).inter ((measurable_pi_apply uptake) measurableSet_Iic)
  have hu : uptake ∈ active intact := by decide
  have hp := total_pos a.rates (active_nonempty intact)
  haveI := isProbabilityMeasure_expMeasure hp
  have h := cdf_expMeasure_eq hp t
  rw [cdf_eq_real,if_pos ht] at h
  have hd : 0 < delta a := add_pos a.hd (add_pos a.hδ a.hρ)
  have hr : 0 ≤ (a.rates uptake).1 / total a.rates (active intact) :=
    (div_pos (a.rates _).2 hp).le
  rw [measureReal_def,he,draws,(measurePreserving_eval_infinitePi
        (fun _ : ℕ => row a.rates) 0).measure_preimage hm.nullMeasurableSet,
      joint a.rates hu measurableSet_Iic,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr,
      ← measureReal_def,h,Renewal.pulse_eq t a.hu hd.le,(totals a).1,add_assoc]
  simp [Rates.rates,delta]
  left;ring

/-- At the inactive matched state all competing channels are adverse.
With active catalyst take the same adverse clocks, retained while enabled. -/
def quiet (t : ℝ) := {w : History | ∀ i ∈ adverse, t < w 0 i}

theorem quiet_chance (a : Rates) {t : ℝ} (ht : 0 ≤ t) :
    (draws a.rates).real (quiet t) = exp (-(delta a*t)) := by
  let V := Set.pi (↑adverse : Set Channel) (fun _ => Ioi t)
  have hm : MeasurableSet V := MeasurableSet.pi adverse.countable_toSet (fun _ _ => measurableSet_Ioi)
  have he : quiet t = (Function.eval 0) ⁻¹' V := rfl
  rw [measureReal_def,he,draws,(measurePreserving_eval_infinitePi
    (fun _ : ℕ => row a.rates) 0).measure_preimage hm.nullMeasurableSet,row]
  unfold V
  rw [Measure.infinitePi_pi _ (t:=fun _ => Ioi t) (fun _ _ => measurableSet_Ioi)]
  simp_rw [clocks,tail (Subtype.property (a.rates _)) ht]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),←Real.exp_sum,
    ENNReal.toReal_ofReal (exp_pos _).le]
  simp [Rates.rates,adverse,delta,add_mul]

theorem scale (a : Rates) (hu : a.u=10) (hd : a.d=1/3) (hl : a.δ=1/3) (hr : a.ρ=1/3) :
    entry a false ≠ entry a true ∧ acquired false (1/10) = ∅ ∧
    (draws a.rates).real (quiet (1/10)) = exp (-(1/10)) ∧
    3/4 < (draws a.rates).real (quiet (1/10)) ∧
    (draws a.rates).real (acquired true (1/10)) = 10/11*(1-exp (-(11/10))) ∧
    1/4 < (draws a.rates).real (acquired true (1/10)) := by
  refine ⟨(contrast a).2.2,disabled _,?_⟩
  have he : delta a = 1 := by norm_num [delta,hd,hl,hr]
  rw [quiet_chance a (by norm_num),uptake_chance a (by norm_num),he,hu,one_mul]
  refine ⟨rfl,?_,?_,Hereditary.catalyst.2.2⟩
  · linarith [add_one_le_exp (-(1/10))]
  · rw [Renewal.pulse_eq _ (by norm_num) (by norm_num)]
    norm_num

end RenewableSelfRevision.Parent.Diagnostic
