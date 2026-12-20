import RenewableSelfRevision.Founding.Founders
import RenewableSelfRevision.Recovery.Launch
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Design.Calendar
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
open Sizing Outcome Pace
variable {η ε τ v z : ℝ} {M H : ℕ} (c : Calendar H M η ε τ v)

/-- Install nothing before material entry. Use the same campaign for
both interfaces. The site counts can depend on the paid register size,
bench, and chosen length. The primer and variable seat and trench doses
do not participate in choosing the clock rates. -/
theorem deployment (hv : 0 < v) (hz : 0 < z)
    (base : ℕ → ℕ) (price degree start : ℕ)
    (g : ℕ → ℕ → Guard → ℕ) (j : ℕ → ℕ → Fin c.tests → ℕ)
    {P : Type*} [Finite P] (ρ D t : ℕ → ℕ → P → ℝ)
    (hρ : ∀ l K i, 0 < ρ l K i) (ht : ∀ l K i, 0 < t l K i)
    (trench : ℕ) (J L N : ℕ → ℕ → ℕ) {a γ : ℝ}
    (ha : 1 < a) (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ∃ (f : Initial.Fixture c.study) (k K : ℕ) (hazard r : ℝ)
      (dev : ∀ i, Desk i c.tests c.e c.level τ),
    0 < k ∧ start < K ∧ 17 ≤ K ∧
    cost (base k) price degree K < K.sqrt ∧ cost (base k) price degree K + K.sqrt < K ∧
    25*K < (tank K).W ∧ Exchange.capacity K ≤ (tank K).W ∧
    radius c.level k < min f.threshold z ∧
    hazard ∈ Ioo (0:ℝ) z ∧ 0 < r ∧
    (∀ i, 2*((1-exp (-(hazard*D k K i)))/(exp (-(hazard*D k K i))*ρ k K i)) < t k K i) ∧
    (∀ i, c.Runs (c.reserve (g k K) (j k K)) hazard r i (dev i) ∧
      1-5*c.level ≤ (f.bank i k).prob.real (f.credit i k)) ∧
    0 < Desk.fixing trench (J k K) ∧
    ∃ B t₀, 0 < B ∧ 0 < t₀ ∧
      ∀ T > (0:ℝ), ∃ β > (0:ℝ), β*T < 0.001 ∧
        ∀ i s, (dev i).Joined a B t₀ trench (J k K) (L k K) (N k K) γ s c.repeats
          ((dev i).lossCell s c.repeats c.study f k T β) := by
  obtain ⟨f,k,K,r₀,r,dev,hk,hK,hs,hm,hw,hc,hx,hb,hl,hr,hf,hd⟩ :=
    c.launch hv hz base price degree start g j ρ D t hρ ht
  obtain ⟨hp,B,t₀,hB,ht₀,hfix⟩ := Desk.adhesion trench (J k K) (L k K) (N k K) ha
  refine ⟨f,k,K,r₀,r,dev,hk,hK,hs,hm,hw,hc,hx,hb,hl,hr,hf,hd,hp,B,t₀,hB,ht₀,?_⟩
  intro T hT
  let β := 0.0005/T
  have hh : 0 < β := by unfold β; positivity
  have hu : β*T < 0.001 := by unfold β;rw [div_mul_cancel₀ _ hT.ne'];norm_num
  refine ⟨β,hh,hu,fun i s => ?_⟩
  have he := ((dev i).supports s c.repeats c.study f hk (lt_min_iff.mp hb).1 hT hh hu).1
  exact (dev i).joined hfix ((dev i).start_bounds c.retry he).1.1
    (fun _ h => ⟨h,hγ,c.retry,he⟩)

end RenewableSelfRevision.Recovery.Tape.Design.Calendar
