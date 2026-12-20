import RenewableSelfRevision.HistoricalFieldForward.Cumulative
import RenewableSelfRevision.HistoricalDynamics.FieldLaw
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Counter
open HistoricalFieldPaths
variable {I : Type*}

def seen (p : ℝ → I) (t u : ℝ) := p (Sample.cutoff t u)
open Classical in
def lower (p : ℝ → I) (t : ℝ) (N : ℕ) := ∑ i ∈ Finset.range N,
  if ∃ q, chain (seen p t) (i+1) q then (1:ℝ) else 0

theorem increase [TopologicalSpace I] (p : ℝ → I) (hr : ∀ t ≥ 0, ContinuousWithinAt p (Ici t) t)
    [DiscreteTopology I] {s t : ℝ} (hst : s ≤ t) (N : ℕ) :
    lower p s N ≤ lower p t N := by
  classical
  rcases hst.eq_or_lt with h|h
  · rw [h]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h₁ h₂ <;> try norm_num
  exfalso
  apply h₂
  obtain ⟨q,hq⟩ := h₁
  have he (u) (hu : u < s) : seen p s u = seen p t u := by
    simp [seen,Sample.cutoff,min_eq_left hu.le,min_eq_left (hu.trans h).le]
  by_cases hu : (q:ℝ) < s
  · exact ⟨q,(agree he hu).mp hq⟩
  obtain ⟨r,hrq,hc,hd⟩ := hq
  have hi : (r:ℝ) < s := by
    by_contra! h'
    exact hd (by simp [seen,Sample.cutoff,min_eq_right h',min_eq_right (not_lt.mp hu)])
  have hz : 0 < s := by
    by_contra! hs
    exact hd (by simp [seen,Sample.cutoff,max_eq_left ((min_le_right ..).trans hs)])
  have ho : ∀ᶠ u in 𝓝[≥] s, p u = p s :=
    (hr s hz.le).tendsto (isOpen_discrete {p s} |>.mem_nhds rfl)
  obtain ⟨δ,hδ,heq⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp ho
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn (lt_min hδ h)
  obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw'
  refine ⟨w,r,by exact_mod_cast hi.trans hw,(agree he hi).mp hc,?_⟩
  rw [← he r hi]
  have hw₃ : p w = p s := heq ⟨hw.le,hw₁⟩
  simpa only [seen,Sample.cutoff,min_eq_left hw₂.le,max_eq_right (hz.trans hw).le,hw₃,
    min_eq_right (not_lt.mp hu),max_eq_right hz.le] using hd

theorem continuous_clock [TopologicalSpace I] [DiscreteTopology I] (p : ℝ → I)
    (hr : ∀ t ≥ 0, ContinuousWithinAt p (Ici t) t) {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => count (seen p n) / (n:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun t => count (seen p t) / t) atTop (𝓝 a) := by
  classical
  have hm : Monotone (fun t => count (seen p t)) := by
    intro s t hst
    obtain ⟨n,hn,hn'⟩ := ((h.eventually_const_lt ha).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t))).exists
    have hu : IsBoundedUnder (· ≤ ·) atTop (lower p n) := by
      have hh : {b | ∀ᶠ i in atTop, lower p n i ≤ b}.Nonempty := by
        by_contra! hem
        change 0 < limsup (lower p n) atTop / (n:ℝ) at hn
        rw [limsup_eq,hem,Real.sInf_empty,zero_div] at hn
        exact (lt_irrefl _ hn)
      exact isBoundedUnder_of_eventually_le hh.choose_spec
    refine limsup_le_limsup (Eventually.of_forall (increase p hr hst))
      (isCoboundedUnder_le_of_le _ (x:=(0:ℝ)) ?_)
      (hu.mono_le (Eventually.of_forall (increase p hr hn')))
    intro i
    exact Finset.sum_nonneg fun j _ => by split <;> simp
  simpa using HistoricalDynamics.Fields.interpolate hm (d:=1) (by simpa using h)

end Counter

end RenewableSelfRevision.HistoricalFieldForward
