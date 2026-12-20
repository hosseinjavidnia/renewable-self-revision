import RenewableSelfRevision.ReadoutAudit.Contact
import RenewableSelfRevision.Predictor.Commit
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

namespace Early
open ProbabilityTheory RenewableSelfRevision.Hardware.Trial

theorem private_choice {choice draw : Z → Bool} (hd : Measurable draw)
    (hc : Measurable choice) (hf : ∀ b, ν.real (draw ⁻¹' {b}) = 1/2)
    (hi : IndepFun choice draw ν) {hit cold switch : Set Z}
    (hs : ν.real switch ≤ 0.001) (hz : ν.real cold ≤ 0.001)
    (hw : ∀ z ∈ hit, z ∉ switch → z ∉ cold → choice z = draw z) :
    Rival i ν hit := by
  left
  refine ⟨{z | choice z = draw z},switch ∪ cold,?_,(Predictor.equiprobable hd hc hf hi).le,
    (measureReal_union_le ..).trans (by linarith)⟩
  intro z h
  by_cases e : z ∈ switch ∪ cold
  · exact Or.inr e
  exact Or.inl (hw z h (fun k => e (Or.inl k)) (fun k => e (Or.inr k)))

omit [IsProbabilityMeasure ν] in theorem loaded {P C E hit : Set Z} (h : hit ⊆ P ∩ C ∪ E)
    (hP : ν.real P < 0.86) (hC : ν.real C ≤ optimistic i) (hE : ν.real E ≤ interference i)
    (hi : IndepSet P C ν) : Rival i ν hit := by
  right
  refine ⟨P,E,C,h,hE,hP,?_⟩
  have he : ν.real (P ∩ C) = ν.real P*ν.real C := by
    rw [measureReal_def,measureReal_def,measureReal_def,hi.measure_inter_eq_mul,ENNReal.toReal_mul]
  exact he.trans_le (mul_le_mul_of_nonneg_left hC measureReal_nonneg)

theorem duty (d : Desk i n ε α τ) (b : Bool) : d.μ.real (d.matchRace b) ≤ optimistic i := by
  apply (d.supported b).2.trans
  cases i <;>norm_num [Plant.compulsory,optimistic,lottery.1]

theorem cold (d : Desk i n ε α τ) (hs : d.Socket) (b : Bool) :
    d.μ.real {w | i = .catalyst ∧ d.cold b w} ≤ 0.001 := by
  cases i with
  | exchange => simp;norm_num
  | catalyst =>
    simp only [true_and]
    exact (d.independent b).2.2.1.trans_le (hs.cold rfl)

theorem switch (d : Desk i n ε α τ) (b : Bool) :
    d.μ.real {w | ¬d.ok b .quiet w} ≤ 0.001 :=
  (d.absent b .quiet).trans (by linarith [d.small.2])

end Early
end RenewableSelfRevision.ReadoutAudit

