import RenewableSelfRevision.Verified.Population.Tape
import RenewableSelfRevision.Verified.Parent.ParentStream

/-! Every active clock is given its own interval in the unit mark.
The joint time and channel law agrees with the parent's independent race. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical

def order : Channel → ℕ
  | faithful => 0
  | changed => 1
  | uptake => 2
  | mend => 3
  | damage => 4
  | death => 5
  | hostile => 6

theorem order_inj : Function.Injective order := by
  intro i j
  cases i <;> cases j <;> decide

variable (a : Rates) (s : State)
def rate := total a.rates (active s)
theorem rate_pos : 0 < rate a s := total_pos _ (active_nonempty _)
def before (i : Channel) := (active s).filter fun j => order j < order i
def start (i : Channel) := total a.rates (before s i)
def stop (i : Channel) := start a s i + (a.rates i).1
def band (i : Channel) := Ioc (start a s i / rate a s) (stop a s i / rate a s)

variable {i j : Channel}
theorem sum_mono {I J : Finset Channel} (h : I ⊆ J) : total a.rates I ≤ total a.rates J :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun k _ _ => (a.rates k).2.le)

theorem stop_eq (i : Channel) : stop a s i = total a.rates (insert i (before s i)) := by
  simp [stop,start,RenewableSelfRevision.Parent.total,Finset.sum_insert,show i ∉ before s i by simp [before],add_comm]

theorem stop_le (hi : i ∈ active s) : stop a s i ≤ rate a s := by
  rw [stop_eq]
  exact sum_mono a (Finset.insert_subset hi (Finset.filter_subset _ _))

theorem stop_before (hi : i ∈ active s) (h : order i < order j) : stop a s i ≤ start a s j := by
  rw [stop_eq]
  apply sum_mono
  apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hi,h⟩)
  intro k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨h₁,lt_trans h₂ h⟩

theorem separate : (active s : Set Channel).PairwiseDisjoint (band a s) := by
  intro i hi j hj hij
  rw [Function.onFun,disjoint_left]
  rintro x hx hy
  rcases lt_or_gt_of_ne (show order i ≠ order j from fun h => hij (order_inj h)) with h | h
  · exact hy.1.not_ge (hx.2.trans (div_le_div_of_nonneg_right
      (stop_before a s hi h) (rate_pos _ _).le))
  · exact hx.1.not_ge (hy.2.trans (div_le_div_of_nonneg_right
      (stop_before a s hj h) (rate_pos _ _).le))

theorem size (hi : i ∈ active s) :
    coin (band a s i) = ENNReal.ofReal ((a.rates i).1 / rate a s) := by
  have hp := rate_pos a s
  have hs : 0 ≤ start a s i := Finset.sum_nonneg fun k _ => (a.rates k).2.le
  have ht : start a s i ≤ stop a s i := le_add_of_nonneg_right (a.rates i).2.le
  have he : coin.real (band a s i) = (a.rates i).1 / rate a s := by
    rw [band,coin_real (div_nonneg hs hp.le) ((div_le_one hp).mpr (stop_le a s hi))
      (div_le_div_of_nonneg_right ht hp.le),stop,add_div,add_sub_cancel_left]
  exact (ENNReal.ofReal_toReal (measure_ne_top coin _)).symm.trans (congrArg ENNReal.ofReal he)

theorem cover : coin (⋃ i ∈ active s,band a s i) = 1 := by
  rw [measure_biUnion_finset (separate a s) (fun _ _ => measurableSet_Ioc)]
  refine (Finset.sum_congr rfl fun _ hi => size a s hi).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _ => (div_pos (a.rates k).2 (rate_pos a s)).le),
    ←Finset.sum_div]
  exact (congrArg ENNReal.ofReal (div_self (rate_pos a s).ne')).trans ENNReal.ofReal_one

def pick (x : ℝ) : Option Channel :=
  if h : ∃ k ∈ active s, x ∈ band a s k then some h.choose else none

theorem picked {x : ℝ} (hi : i ∈ active s) (hx : x ∈ band a s i) : pick a s x = some i := by
  have h : ∃ k ∈ active s, x ∈ band a s k := ⟨i,hi,hx⟩
  rw [pick,dif_pos h]
  congr 1
  by_contra hn
  exact disjoint_left.mp (separate a s h.choose_spec.1 hi hn) h.choose_spec.2 hx

theorem selected {x : ℝ} (h : pick a s x = some i) : i ∈ active s ∧ x ∈ band a s i := by
  unfold pick at h
  split_ifs at h with hc
  · exact Option.some.inj h ▸ hc.choose_spec

theorem fresh_jump (hi : i ∈ active s) {B : Set ℝ} (hB : MeasurableSet B) :
    draw {x | pick a s x.2 = some i ∧ clock x / rate a s ∈ B} =
    row a.rates (win (active s) i ∩ {w | w i ∈ B}) := by
  have hp : MeasurePreserving Prod.fst draw (expMeasure 1) := measurePreserving_fst
  let f := fun t : ℝ => max t 0 / rate a s
  have hm : Measurable f := by unfold f; fun_prop
  have ht : MeasurePreserving f (expMeasure 1) (expMeasure (rate a s)) := by
    refine ⟨hm,?_⟩
    rw [←hp.map_eq,Measure.map_map hm hp.measurable]
    exact (holding (rate_pos a s)).map_eq
  have he : {x : Draw | pick a s x.2 = some i ∧ clock x / rate a s ∈ B} =
      (f ⁻¹' B) ×ˢ band a s i := by
    ext x
    exact ⟨fun h => ⟨h.2,(selected a s h.1).2⟩,fun h => ⟨picked a s hi h.2,h.1⟩⟩
  rw [he,draw,Measure.prod_prod,size a s hi,ht.measure_preimage hB.nullMeasurableSet,
    RenewableSelfRevision.Parent.joint a.rates hi hB,mul_comm]
  rfl

theorem regular : ∀ᵐ w ∂law, ∀ i, 0 < (w i).2 ∧ ∃ k, pick a s (w i).2 = some k := by
  rw [ae_all_iff]
  intro i
  have hp : MeasurePreserving (fun w : Tree => (w i).2) law coin :=
    (show MeasurePreserving Prod.snd draw coin from measurePreserving_snd).comp (at_node i)
  have he : ∀ᵐ x ∂coin, x ∈ ⋃ i ∈ active s,band a s i := by
    rw [ae_iff]
    change coin (⋃ i ∈ active s,band a s i)ᶜ = 0
    have hm : MeasurableSet (⋃ i ∈ active s,band a s i) :=
      MeasurableSet.biUnion (active s).countable_toSet (fun _ _ => measurableSet_Ioc)
    rw [measure_compl hm
        (measure_ne_top _ _),cover,measure_univ,tsub_self]
  filter_upwards [hp.quasiMeasurePreserving.ae he] with w hw
  obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hw
  have hs : 0 ≤ start a s k := Finset.sum_nonneg fun j _ => (a.rates j).2.le
  exact ⟨(div_nonneg hs (rate_pos _ _).le).trans_lt hx.1,k,picked a s hk hx⟩

end Population
