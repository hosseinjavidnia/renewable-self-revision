import RenewableSelfRevision.Founding.Costs
import RenewableSelfRevision.Hardware.Attachment
import RenewableSelfRevision.Ensemble.Installation
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing RenewableSelfRevision.Ensemble

/-- Processor growth observed before application. The two tables are
prefix masses before and after the first layer has set. -/
structure Growth (ρ : ℝ) (D : ℕ) (mass : ℝ) where
  p : ℕ → ℝ
  r : ℕ → ℝ
  layers : ℕ
  links : ℕ
  δ : ℝ
  live : ρ ∈ Ioc (0:ℝ) 1
  bound : layers ≤ D
  initial : p 0 = 1
  pick : ∀ j < layers, ρ*p j ≤ p (j+1)
  exchange : p layers = r 0
  nested : ∀ j < links, r j ≤ r 0
  attach : ∀ j < links, (1-δ)*r j ≤ r (j+1)
  loss : 0 ≤ δ
  control : links*δ ≤ 1/2
  terminal : r links = mass

theorem first_layer {ρ mass : ℝ} {D : ℕ} (a : Growth ρ D mass)
    (h : 0 ≤ mass) : ρ^D/2 ≤ mass := by
  have hh := layout a.p a.r (d:=a.layers) (D:=D) (n:=a.links) (N:=a.links)
    ⟨a.live.1.le,a.live.2⟩ a.loss a.bound le_rfl a.initial a.pick a.exchange a.nested
    a.attach (h.trans_eq a.terminal.symm)
  rw [←a.terminal,div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith [a.control]))
    (pow_nonneg a.live.1.le _)).trans hh

def deposit (c : Lane.Limits) (t : List Lane.Need) (a z : ℝ) (g m : ℕ) :=
  c.chance t * (a^(g+2)*z^m)

def production (c x y ρ : ℝ) (g D : ℕ) := c * (x^2*y^g) * (ρ^D/2)

theorem site {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Collar V} {M : Hardware.Marks V μ} {x y a z ρ : ℝ} {L F : Set Ω}
    {m g D : ℕ} (G : Growth ρ D (μ.real L)) (H : Feed C M x y a z L)
    (hm : C.sites.card ≤ m) (h : C.gap g) (hd : 1 ≤ g)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = g)
    (c : Lane.Limits) (t : List Lane.Need)
    (ht : c.Chain μ (L ∩ M.pattern C.sites (C.sitesFor p .renew)) t F) :
    let k := deposit c t a z g m
    0 < k ∧ production k x y ρ g D ∈ Ioc 0 (μ.real F) := by
  intro k
  have hL := first_layer G measureReal_nonneg
  have hv := H.founding hm h hd p hp c t .renew ht
  simp only [Feed.hardware,grains,Feed.lip,Feed.extra] at hv
  have hx := H.hx
  have hy := H.hy
  have ha := H.ha
  have hz := H.hz.1
  have hr := G.live.1
  have hc := c.positive t
  have hk : 0 < k := by unfold k deposit;positivity
  refine ⟨hk,by unfold production;positivity,?_⟩
  apply le_trans _ hv
  refine (mul_le_mul_of_nonneg_left hL (show 0 ≤ k * (x^2*y^g) by positivity)).trans_eq ?_
  unfold k deposit;ring

end RenewableSelfRevision.Recovery.Tape.Desk

