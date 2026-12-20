import RenewableSelfRevision.Founding.Returns
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} {d : Desk i n ε α τ}
namespace Screen
variable (Y : d.Screen)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)
variable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)

open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing

/-- All mandatory activations consume a unit while the slot is full,
and have a new unit at the next opening. On this path only, replenishment
puts back exactly what was spent. Even the first packet is paid for. -/
theorem unselected {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Collar V} {M : Hardware.Marks V μ} {x y a z ρ : ℝ} {L E : Set Ω}
    {m g D : ℕ} (G : Growth ρ D (μ.real L)) (H : Feed C M x y a z L)
    (hm : C.sites.card ≤ m) (h : C.gap g) (hd : 1 ≤ g)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = g)
    (c : Lane.Limits) (t : List Lane.Need)
    (ht : c.Chain μ (L ∩ M.pattern C.sites (C.sitesFor p .renew)) t E)
    (hγ : γ ∈ Ioc (0:ℝ) 1) (hl : (0.51:ℝ)^l < 0.001) (hℓ : d.Support s l loss) :
    let k := deposit c t a z g m
    let a₀ := d.entrant s l loss
    ∃ B : d.Ready (μ.real E) γ s l loss,
      0 < k ∧ 0.995 < a₀ ∧ ∀ j : ℕ,
      let r := production k x y ρ g D*γ*a₀*(u*q*i.lower/2)^j
      0 < r ∧ r ≤ (Y.rig B hb hu hq hc).repeated q j ∧
      (Y.rig B hb hu hq hc).repeated q j =
        μ.real E*γ*a₀*(u*q*Y.signed true)^j := by
  intro k a₀
  obtain ⟨hk,hr,hf⟩ := site G H hm h hd p hp c t ht
  let B : d.Ready (μ.real E) γ s l loss :=
    ⟨⟨hr.trans_le hf,measureReal_le_one⟩,hγ,hl,hℓ⟩
  have ha : 0.995 < a₀ := (d.paid_row B).1.1
  have he : 0 < a₀ := by linarith
  have hv := i.bounds.1
  have hx := hu.1
  have hy := hq.1
  have hz := hγ.1
  have hr' : 0 < production k x y ρ g D := hr
  refine ⟨B,hk,ha,fun j => ⟨by positivity,?_,Y.all_reversed B hb hu hq hc j⟩⟩
  apply le_trans _ ((Y.rig B hb hu hq hc).exercise hy.le j)
  have heq : ∑ r, (Y.rig B hb hu hq hc).ν r = μ.real E*γ*a₀ :=
    (d.paid_row B).2.2.1
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hz.le) he.le) (by positivity)

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk

