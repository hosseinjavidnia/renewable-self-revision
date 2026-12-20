import RenewableSelfRevision.Verified.Population.Forest
import RenewableSelfRevision.Verified.Population.Lineage

noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical

variable (f : Bool → Rates)

def fatalRate := min (f false).δ (f true).δ
def cutoff := 1 - fatalRate f / cap f

theorem min_pos : 0 < fatalRate f :=
  lt_min (f false).hδ (f true).hδ

theorem fatal_le (g : Bool) : fatalRate f ≤ (f g).δ := by
  cases g
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem cutoff_interval : cutoff f ∈ Ico (0:ℝ) 1 := by
  have hc : 0 < cap f := (forest f).positive
  have h : (f false).δ ≤ rate (f false) intact := by
    rw [rate,(totals (f false)).1]
    linarith [(f false).hu,(f false).hd,(f false).hρ]
  exact ⟨sub_nonneg.mpr ((div_le_one hc).mpr
    ((fatal_le f false).trans (h.trans (cap_ge f false intact)))),
    sub_lt_self _ (div_pos (min_pos f) hc)⟩

theorem continue_mark (s : Option Person) (w : Tree)
    (h : (forest f).update s w false ≠ none) : (root w).2 ≤ cutoff f := by
  obtain _ | ⟨g,t⟩ := s
  · exact (h rfl).elim
  change (pick (f g) t (root w).2).bind (fun i => next g t i false) ≠ none at h
  cases hh : pick (f g) t (root w).2 with
  | none => exact (h (by rw [hh];rfl)).elim
  | some i =>
    obtain ⟨hi,hx⟩ := selected _ _ hh
    rw [hh] at h
    have hc : Population.order i < Population.order death := by
      cases i <;> first | decide | exact (h (by cases t <;> rfl)).elim
    have hd : death ∈ active t := by cases t <;> decide
    have hs := stop_before (f g) t hi hc
    have ht := stop_le (f g) t hd
    change start (f g) t death + (f g).δ ≤ rate (f g) t at ht
    have hr := rate_pos (f g) t
    have he : stop (f g) t i / rate (f g) t ≤ 1 - (f g).δ / rate (f g) t := by
      rw [le_sub_iff_add_le,←add_div,div_le_one hr]
      exact (add_le_add hs (le_refl _)).trans ht
    exact hx.2.trans (he.trans (sub_le_sub_left
      (div_le_div₀ (f g).hδ.le (fatal_le f g) hr (cap_ge f g t)) _))

def established (g : Bool) (w : Tree) : Prop :=
  let P := forest f
  let s := some (g,intact)
  P.good w ∧
  (∀ i, P.stamp s w i < P.finish s w i) ∧
  (∀ T : ℝ, 0 ≤ T → (P.occupied s w T).Nonempty) ∧
  (∀ (n : ℕ) (T : ℝ), ∃ i : Node, n ≤ i.count true ∧ P.state s w i ≠ none ∧ T < P.stamp s w i)

theorem leads_to_survival (g : Bool) :
    ∀ᵐ w ∂law, w ∈ event f g → established f g w := by
  filter_upwards [(forest f).nonexplosive,(forest f).forward,mortal_ae (cutoff_interval f),
      Population.regular (f g) intact] with w hg hf hm hp
  intro h
  have hd := continuation f g (w:=w) (fun i => (hp i).1) h
  exact ⟨hg,hf _,(forest f).alive hg hd,
    (forest f).arbitrarily_late ((forest f).descendants (continue_mark f) hd hm) hg⟩

/-- A measurable set of positive probability on which the full forest
exists for all time, has finite event records in each bounded interval,
and has descendants beyond every generation and every time. -/
theorem establishment (g : Bool)
    (hm : 1 < RenewableSelfRevision.HistoricalBasal.Hereditary.mean (f g).q (f g).u (f g).b (D (f g))) :
    let a := f g
    let m := RenewableSelfRevision.HistoricalBasal.Hereditary.mean a.q a.u a.b (D a)
    ∃ E : Set Tree, MeasurableSet E ∧ 0 < 1-1/m ∧ 1-1/m ≤ law.real E ∧
      ∀ w ∈ E, established f g w := by
  intro a m
  have h : D a*(a.b+a.u+D a) < a.q*a.u*a.b := by
    have hx := safe a
    have hu := a.hu
    have hb := a.hb
    exact (one_lt_div (by positivity)).mp hm
  obtain ⟨hp,hq⟩ := lower f g h
  obtain ⟨N,hN,hM,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp (leads_to_survival f g))
  have he : MeasurableSet (event f g) := MeasurableSet.iInter (surv_meas _ _ _)
  refine ⟨event f g \ N, he.diff hM,hp,?_,?_⟩
  · rwa [measureReal_diff_null ((measureReal_eq_zero_iff).mpr h0)]
  · intro w hw
    by_contra hn
    exact hw.2 (hN (fun hs => hn (hs hw.1)))

def slow (r : ℝ) (hr : 0 < r) : Rates where
  q := 9/10
  u := 10
  b := 1
  d := 1/3
  δ := 1/3
  ρ := 1/3
  r := r
  hq := by norm_num
  hq' := by norm_num
  hu := by norm_num
  hb := by norm_num
  hd := by norm_num
  hδ := by norm_num
  hρ := by norm_num
  hr := hr

def exampleFamily (r : ℝ) (hr : 0 < r) (g : Bool) :=
  if g then (slow r hr).faster (c:=10) (by norm_num [slow]) else slow r hr

theorem example_establishment (r : ℝ) (hr : 0 < r) :
    ∃ E : Set Tree, MeasurableSet E ∧ (23/30 : ℝ) ≤ law.real E ∧
      ∀ w ∈ E, established (exampleFamily r hr) true w := by
  have hx : RenewableSelfRevision.HistoricalBasal.Hereditary.mean (exampleFamily r hr true).q
      (exampleFamily r hr true).u (exampleFamily r hr true).b (D (exampleFamily r hr true)) = 30/7 := by
    norm_num [RenewableSelfRevision.HistoricalBasal.Hereditary.mean,exampleFamily,slow,Rates.faster,D]
  obtain ⟨E,hE,_,hh,hs⟩ := establishment (exampleFamily r hr) true (by rw [hx]; norm_num)
  exact ⟨E,hE,by rw [hx] at hh; norm_num at hh; exact hh,hs⟩

end Population
