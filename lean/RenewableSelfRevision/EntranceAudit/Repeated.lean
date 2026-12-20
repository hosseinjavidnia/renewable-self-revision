import RenewableSelfRevision.EntranceAudit.Join
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {d p : ℝ} {x : Y} {A : Set Ω}

omit [PolishSpace Y] [BorelSpace Y] in
theorem visits {w : Ω}
    (h : volume {s : ℝ | 0 ≤ s ∧ P.Z w s ∈ U} = ⊤) : Returns P.Z U w := by
  intro t _
  by_contra! h'
  have hu : {s : ℝ | 0 ≤ s ∧ P.Z w s ∈ U} ⊆ Icc 0 t :=
    fun s hs => ⟨hs.1,le_of_not_gt fun hl => h' s hl.le hs.2⟩
  have hm := measure_mono (μ:=volume) hu
  rw [h,Real.volume_Icc] at hm
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hm)

theorem renewable {π : Measure Y} [IsProbabilityMeasure π]
    (hc : ∀ y ∈ B, (P.view y).compatible (P.law y))
    (hu : MeasurableSet U) (hm : 0 < π U) (hd : 0 < d) (ha : P.Readable d A)
    (hr : ∀ y ∈ B, ∀ C ⊆ U, IsCompact C → 0 < π C →
      ∀ᵐ w ∂P.law y, volume {s : ℝ | 0 ≤ s ∧ P.Z w s ∈ C} = ⊤)
    (hp : 0 < p) (hg : ∀ y ∈ U, ENNReal.ofReal p ≤ P.law y A) :
    ∀ y ∈ B, ∀ᵐ w ∂P.law y, P.recurrent U A w := by
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hm.ne'
  have h1 : p ≤ 1 := by
    have hh := (hg z hz).trans (prob_le_one)
    simpa using hh
  intro y hy
  exact P.harris (hc y hy) hu hm hd ha
    (fun C hs hk hv => (hr y hy C hs hk hv).mono fun _ h => P.visits h) hp h1 hg

theorem entire {π : Measure Y} [IsProbabilityMeasure π]
    (hc : ∀ y ∈ B, (P.view y).compatible (P.law y))
    (hu : MeasurableSet U) (hm : 0 < π U) (hd : 0 < d) (ha : P.Readable d A)
    (hr : ∀ y ∈ B, ∀ C ⊆ U, IsCompact C → 0 < π C →
      ∀ᵐ w ∂P.law y, volume {s : ℝ | 0 ≤ s ∧ P.Z w s ∈ C} = ⊤)
    (hp : 0 < p) (hg : ∀ y ∈ U, ENNReal.ofReal p ≤ P.law y A)
    (hb : IsClosed B) (hf : MeasurableSet D)
    (he : (P.view x).Down (P.hit D)) :
    P.law x (P.goodEnd B D ∩ {w | P.recurrent U A w}) = P.success x B D univ :=
  P.entry hb hf hu hd.le ha he (P.renewable hc hu hm hd ha hr hp hg)

end Process
end RenewableSelfRevision.EntranceAudit
