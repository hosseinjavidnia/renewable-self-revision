import RenewableSelfRevision.PeriodAudit.Complete
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

namespace Season
variable (d : Season) {β : ℝ} {x : V} {s : ℝ}

theorem correct (hb : 0 < β) (hx : base x) (hr : 1 < large d.turn) :
    d.active β (d.cycle β x) := by
  let y := head d.turn x
  let u := d.partialLoad β y d.T / (large d.turn-1)
  have hy : ∀ i, 0 < y i := head_pos d.edge hx
  have hp := div_pos (d.charge_strict hb hy) (sub_pos.mpr hr)
  have hu (t : ℝ) (ht : 0 ≤ t) : u + d.partialLoad β y t ≠ 0 :=
    (add_pos_of_pos_of_nonneg hp (d.charge hb (fun i => (hy i).le) ht)).ne'
  constructor
  · apply continuousOn_pi.mpr
    intro i
    exact (d.line _ i).continuousOn.div
      (continuous_const.add (d.partial_cont β _)).continuousOn
      (fun t ht => hu t ht.1)
  intro t ht he
  apply hasDerivAt_pi.mpr
  intro i
  have h := (d.flow y t i he).div ((d.derivative β y t).const_add u) (hu _ ht.1.le)
  convert h using 1
  change ((if t ≤ d.H then d.a else d.b).gen *ᵥ
      (fun j => d.linear y t j / (u+d.partialLoad β y t))) i -
    β * (d.linear y t 0 / (u+d.partialLoad β y t)+d.linear y t 1 / (u+d.partialLoad β y t)) *
      (d.linear y t i / (u+d.partialLoad β y t)) = _
  have := hu _ ht.1.le
  simp only [load,mulVec,dotProduct,Fin.sum_univ_two]
  field_simp

theorem regime (hb : 0 < β) (hx : base x) {w : ℕ → ℝ → V} (hw : d.sequence β x w)
    {t : ℕ → ℝ} (ht : d.phase t) (i : Fin 2) :
    (large d.turn ≤ 1 → Tendsto (fun n => w n (t n) i) atTop (𝓝 0)) ∧
    (1 < large d.turn → Tendsto (fun n => w n (t n) i - d.cycle β x (t n) i) atTop (𝓝 0)) := by
  constructor
  · intro h
    exact (d.collapse hb hx ht i h).congr (fun n =>
      congrFun (d.agree hb hx hw n (ht n)).symm i)
  intro h
  exact (d.attract hb hx ht i h).congr (fun n => by rw [d.agree hb hx hw n (ht n)])

theorem unique_cycle (hb : 0 < β) (hx : base x) (hr : 1 < large d.turn)
    {y : ℝ → V} (hy : d.active β y) (hy0 : base (y 0)) (he : y d.T = y 0) :
    EqOn y (d.cycle β x) (Icc 0 d.T) := by
  have hw : d.sequence β (y 0) (fun _ => y) := ⟨rfl,fun _ => hy,fun _ => he.symm⟩
  intro t ht
  ext i
  have hu := (d.regime hb hy0 hw (t:=fun _ => t) (fun _ => ht) i).2 hr
  rw [d.same hy0 hx β] at hu
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu)

theorem no_cycle (hb : 0 < β) (hr : large d.turn ≤ 1) {y : ℝ → V}
    (hy : d.active β y) (hy0 : base (y 0)) (he : y d.T = y 0) : False := by
  have hw : d.sequence β (y 0) (fun _ => y) := ⟨rfl,fun _ => hy,fun _ => he.symm⟩
  have hu (i : Fin 2) : y 0 i = 0 :=
    tendsto_nhds_unique tendsto_const_nhds ((d.regime hb hy0 hw (t:=fun _ => 0)
      (fun _ => left_mem_Icc.mpr d.duration.le) i).1 hr)
  linarith [hu 0,hu 1,hy0.2.2]
end Season

end RenewableSelfRevision.PeriodAudit
