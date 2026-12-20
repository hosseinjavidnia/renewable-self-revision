import RenewableSelfRevision.Commissioning.Fixture
import RenewableSelfRevision.Commissioning.Rate
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Real MeasureTheory Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation RenewableSelfRevision.Recovery.Tape.Design
open scoped ENNReal Classical

/-- All choices of precision precede the plant sizes. The charge
coefficient can be assigned after both banks and their counts are known.
The exposure and switch allowances include refused and padded attempts. -/
theorem both (H M : ℕ) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) (τ : ℝ)
    (latency : ℕ → ℕ → ℕ → ℝ) :
    ∃ (c : Catalyst.Schedule H M η ε τ) (l : Layout c),
    latency c.pilot c.v c.tests < c.study.T ∧
    ∀ (fee : Initial.Fixture c.study → ℕ → ℕ) (j begin : ℕ)
      (Y : Type) [Finite Y] (ρ L t : ℕ → ℕ → Y → ℝ),
    (∀ k K y, 0 < ρ k K y) → (∀ k K y, 0 < t k K y) →
    ∀ (trench : ℕ) (J E N : ℕ → ℕ → ℕ) (w γ : ℝ), 1 < w → γ ∈ Ioc (0:ℝ) 1 →
    ∃ (f : Initial.Fixture c.study) (k K : ℕ) (hazard speed : ℝ)
      (dev : ∀ i, Desk i c.tests c.e c.level τ),
    let P := fee f k
    let D := padding c.tests P j K
    let q := Pace.chain speed (shifts (c:=c) P j K).width
        ((1+74*l.count.n+5*k+c.repeats)*D)
    begin < K ∧ Crew l f k K P j hazard speed dev ∧
    (∀ y, 2*((1-exp (-(hazard*L k K y)))/(exp (-(hazard*L k K y))*ρ k K y)) < t k K y) ∧
    0 < Desk.fixing trench (J k K) ∧
    ∃ (B T β b : ℝ) (hd : D ≤ K),
      0 < B ∧ 0 < T ∧ β*exposure l k = 0.0005 ∧ b ∈ Ioc (0:ℝ) β ∧
      q * exp (-(b*exposure l k)) = exp (-(β*exposure l k)) ∧
      ∀ i (Z : Shock (dev i)) old s, (i = .exchange → old = s) →
      ∀ a g, a ∈ Icc (0:ℝ) 0.001 → g ∈ Icc (0:ℝ) 1 →
      ∃ A, Admits l (dev i) f K D k β Z (physicalTail Z hd) A old s a g w B T
        trench (J k K) (E k K) (N k K) γ ∧
        ∀ z, (A z).pulse.value = normal (dev i) Z z := by
  obtain ⟨c,hl,hb⟩ := Catalyst.choose H M hη he τ latency
  obtain ⟨l⟩ := buy c hb
  refine ⟨c,l,hl,?_⟩
  intro fee j begin Y _ ρ L t hρ ht trench J E N w γ hw hγ
  obtain ⟨f,k,K,hazard,speed,dev,hk,hc,hq,hf,hfix,B,T,β,hB,hT,_,he',h⟩ :=
    deployment l fee j begin ρ L t hρ ht trench J E N hw hγ
  obtain ⟨b,hb',hs⟩ := holding (duration l k) he' hq
  have hd := (payment l.count hc.2.2.1).2.2.1
  refine ⟨f,k,K,hazard,speed,dev,hk,hc,hf,hfix,B,T,β,b,hd,hB,hT,he',hb',hs,?_⟩
  intro i Z old s ho a g ha hg
  exact (h i Z (physicalTail Z hd) old s ho a g ha hg).1

end RenewableSelfRevision.Commissioning
