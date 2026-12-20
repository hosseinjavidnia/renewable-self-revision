import RenewableSelfRevision.Kinetic.PrecisionPath

noncomputable section
namespace RenewableSelfRevision.Kinetic.Precision
open Set Real Filter Topology MeasureTheory ProbabilityTheory First Chamber
open scoped Classical

variable {l H ε δ L η J r p a b α : ℝ}

/-- The output of a fixed finite codebook can be rounded out again.
The rounding endpoints depend on the enclosure, never on a hidden rate. -/
theorem round_out {x y : ℝ} (hd : y-x < ε) :
    ∃ a b : ℚ, Icc x y ⊆ Icc (a:ℝ) b ∧ (b:ℝ)-a < ε := by
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn (show y-ε < x by linarith)
  obtain ⟨b,h₃,h₄⟩ := exists_rat_btwn (show y < a+ε by linarith)
  exact ⟨a,b,Icc_subset_Icc h₂.le h₃.le,by linarith⟩

namespace Timer
variable (T : Timer l H ε δ L η J)

theorem code {x y : Fin T.count → ℝ} (he : ∀ i, tick T.res (x i) = tick T.res (y i)) :
    T.same x = T.same y := by
  unfold same
  simp_rw [he]

abbrev Record := Fin T.count → Fin (tick T.res (stopTime l)+1) × Bool

theorem finite_records {w : Tapes T.count} (h : ∀ i, time (w i) ∈ Ioc 0 (stopTime l)) :
    ∃ z : T.Record, ∀ i, ((z i).1).val = tick T.res (time (w i)) ∧ (z i).2 = Precision.report (w i) :=
  ⟨fun i => (⟨_,Nat.lt_succ.mpr (tick_bound _ (h i).2)⟩,Precision.report (w i)),
    fun _ => ⟨rfl,rfl⟩⟩

theorem space : (Set.univ : Set T.Record).Finite := Set.finite_univ

theorem rates (hr : 0 < r) (hp : p ∈ Ioo (0:ℝ) 1) :
    let a := r*p
    let b := r*(1-p)
    0 < a ∧ 0 < b ∧ a+b = r ∧ mark a b = p ∧ Kinetics (Bench.rates r p) := by
  have he : r*p + r*(1-p) = r := by ring
  exact ⟨mul_pos hr hp.1,mul_pos hr (sub_pos.mpr hp.2),he,
    by dsimp only [mark]; rw [he,mul_div_cancel_left₀ _ hr.ne'],Bench.kinetics hr hp⟩

theorem complete (hr : r ∈ Icc l H) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ B : Set (Trial T.count), MeasurableSet B ∧
      0 < (law T.count (r*p) (r*(1-p))).real B ∧
      ∀ z ∈ B, T.correct (r*p) (r*(1-p)) z := by
  obtain ⟨ha,hb,he,_⟩ := rates (T.low.trans_le hr.1) hp
  exact T.witness ha hb (he.symm ▸ hr)

end Timer

/-- All design parameters precede the choice of the unknown pair. -/
theorem affordable (hl : 0 < l) (hu : l ≤ H) (he : 0 < ε) (hd : 0 < δ)
    (ha : 0 < α) (ha' : α ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (hJ : 1 ≤ J) :
    ∃ T : Timer l H ε δ (log (2*J/α)) η J,
      (∀ w : List Bench.Outcome, w.length = T.count →
        Charged (Bench.charges T.memory) ∧ Bench.available T.count T.memory w 0 0) ∧
      ∀ r ∈ Icc l H, ∀ p ∈ Ioo (0:ℝ) 1,
        ∃ B : Set (Trial T.count), MeasurableSet B ∧
          0 < (law T.count (r*p) (r*(1-p))).real B ∧
          ∀ z ∈ B, T.correct (r*p) (r*(1-p)) z := by
  have hp : 0 < log (2*J/α) := log_pos ((one_lt_div ha).mpr (by linarith))
  obtain ⟨C⟩ := choose (hl.trans_le hu) he hd hp hη (hη'.trans hJ)
  obtain ⟨T⟩ := timer C hl
  exact ⟨T,fun w hw => ⟨(T.valid w hw).1,(T.valid w hw).2.2⟩,
    fun _ hr _ hp => T.complete hr hp⟩

end RenewableSelfRevision.Kinetic.Precision
