import RenewableSelfRevision.Recovery.Desk
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard

abbrev ok (g : Guard) (w : d.Ω) : Bool := w (b,.gate g)
abbrev receipt (j : Fin n) (w : d.Ω) : Bool := w (b,.receipt j)
abbrev assay (w : d.Ω) : Fin n → Pairing := w (b,.comparison)
abbrev slopes (w : d.Ω) : Fin n → Gauge.Test := w (b,.slopes)
abbrev train (w : d.Ω) : Fin n → Pairing := w (b,.training)
abbrev evidence (w : d.Ω) : Fin n → Bool := w (b,.validation)
abbrev spare (w : d.Ω) : Bool := w (b,.contact)
abbrev best (w : d.Ω) : Bool := w (b,.race)

theorem chance_eq (g : Guard) :
    d.μ.real {w | d.ok b g w} = d.clocks g :=
  (law d.book (b,.gate g) {x | x = true}).trans (chance (d.runs g))

theorem absent (g : Guard) :
    d.μ.real {w | ¬d.ok b g w} ≤ ε/32 := by
  apply misses d.book (b,.gate g) {x | x = true}
  exact (d.clock g).1.trans_eq (chance (d.runs g)).symm

theorem readings :
    d.μ.real {w | ¬∀ j, d.receipt b j w} ≤ ε/32 := by
  have hh (j : Fin n) : d.μ.real {w | ¬d.receipt b j w} ≤ ε/(32*(n+1)) := by
    apply misses d.book (b,.receipt j) {x | x = true}
    exact (d.pilot_ok j).1.trans_eq (chance (d.reads j)).symm
  have he : {w | ¬∀ j, d.receipt b j w} ⊆ ⋃ j, {w | ¬d.receipt b j w} := by
    intro w h
    exact mem_iUnion.mpr (not_forall.mp h)
  refine (measureReal_mono he).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun j _ => hh j)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [d.small.1]

theorem supported : d.μ.real {w | d.best b w} ∈ Icc i.ideal i.compulsory := by
  have hh : d.μ.real {w | d.best b w} = i.compulsory*d.final :=
    (law d.book (b,.race) {x | x = true}).trans (chance (terminal_ok d.final_ok).2)
  rw [hh];exact (terminal_ok d.final_ok).1

theorem staged : d.μ.real {w | ¬d.spare true w} ≤ ε/8 := by
  apply misses d.book (true,.contact) {x | x = true}
  exact d.productive.trans_eq (chance (d.socket_ok true)).symm

theorem raw : d.μ.real (wrong (d.assay b) b) ≤ ε/8 := by
  apply misses d.book (b,.comparison) {x | report x ↔ b = true}
  refine (enough d.panel_ok b d.count).le.trans_eq (Eq.trans ?_
    (series_freq (pairs d.panel_ok b) {x : Fin n → Pairing | report x ↔ b = true}).symm)
  apply Finset.sum_congr rfl
  intro x _
  exact if_congr Iff.rfl rfl rfl

theorem sight :
    d.μ.real {w | ¬(Gauge.positive d.offset (d.slopes b w) ↔ b = true)} ≤ ε/32 := by
  refine le_trans ?_ d.share.2
  exact misses d.book (b,.slopes) {x | Gauge.positive d.offset x ↔ b = true}
    (Gauge.available d.panel_ok d.gauge b d.count.1 d.legal d.sharp)

theorem private_fit :
    d.μ.real {w | ¬(accepts (d.train b w) ↔ b = true)} ≤ ε/32 := by
  let B := pairs d.panel_ok b
  have hi : {w | ¬(accepts (d.train b w) ↔ b = true)} ⊆
      {w | ¬ |B.average (d.train b w)-B.value| < 0.009} :=
    fun w h hv => h (effect d.panel_ok b d.count.1 _ hv)
  refine (measureReal_mono hi).trans (le_trans ?_ d.share.2)
  exact misses d.book (b,.training) {x | |B.average x-B.value| < 0.009}
    (confidence B d.count.1 d.legal d.fresh)

theorem fresh_test :
    d.μ.real {w | ¬(cleared (d.evidence b w) ↔ b = true)} ≤ ε/32 := by
  let B := loss d.panel_ok b
  have hi : {w | ¬(cleared (d.evidence b w) ↔ b = true)} ⊆
      {w | ¬ |B.average (d.evidence b w)-B.value| < 0.009} :=
    fun w h hv => h (validation d.panel_ok b d.count.1 _ hv)
  refine (measureReal_mono hi).trans (le_trans ?_ d.share.2)
  exact misses d.book (b,.validation) {x | |B.average x-B.value| < 0.009}
    (confidence B d.count.1 d.legal d.fresh)

end Desk
end Tape
end RenewableSelfRevision.Recovery
