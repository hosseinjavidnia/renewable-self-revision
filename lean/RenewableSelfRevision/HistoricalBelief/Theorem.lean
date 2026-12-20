import RenewableSelfRevision.HistoricalBelief.Deadline
import RenewableSelfRevision.HistoricalBelief.Tests
import RenewableSelfRevision.HistoricalBelief.Blind
import RenewableSelfRevision.HistoricalBasal.Canon

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open Set Filter Topology
open scoped Classical

variable {H M Q : Type*}

theorem capacity (p : H → Q → ℝ) (R : Set ℚ) (hs : Lottery.separates p R) :
    (∃ c : H → M,Conflict.colors (Lottery.game p R) c) ↔
    Nonempty (range p ↪ M) := by
  constructor
  · rintro ⟨c,hc⟩
    have hh := (Lottery.exact p R hs c).mp hc
    let x : range p → H := fun v => v.property.choose
    have he (v : range p) : p (x v) = v.val := v.property.choose_spec
    refine ⟨⟨fun v => c (x v),?_⟩⟩
    intro v w h
    exact Subtype.ext ((he v).symm.trans ((hh _ _ h).trans (he w)))
  rintro ⟨e⟩
  let c : H → M := fun x => e ⟨p x,mem_range_self x⟩
  exact ⟨c,(Lottery.exact p R hs c).mpr fun _ _ h => congrArg Subtype.val
    (e.injective h)⟩

namespace Conflict
variable [Fintype H] [Fintype Q] [Fintype M] [Nonempty M]
    (s : H → Q → Bool → ℝ) (w : H → Q → ℝ)
    (pick : H → Q → Bool) (fit : H → Q → Bool → ℝ)
    (d : M → Q → ℝ) (e : H → M → ℝ)
    {ε κ β r t v : ℝ}

theorem selects (hw : ∀ x q,0 ≤ w x q) (hl : (∑ x,∑ q,w x q)=1)
    (hd : ∀ m q,d m q ∈ Icc (0:ℝ) 1) (he : ∀ x,Predictor.Law (e x))
    (hf : ∀ x q a,|fit x q a-s x q a| ≤ ε)
    (hp : ∀ x q a,fit x q a ≤ fit x q (pick x q))
    (hb : floor s w β) (hk : ∀ c : H → M,¬colors s c)
    (hm : pay s w pick-κ ≤ t) (ha : r ≤ star s w - randomized s w d e)
    (hc : 2*ε+κ < β) (hr : 0 ≤ r) (hv : 0 < v) :
    r < t ∧ Tendsto (fun n : ℕ => v*t^n/(v*t^n+(1-v)*r^n)) atTop (𝓝 1) := by
  have hh := calibrated s w pick fit hw hl hf hp
  have hg := loss s w d hw hd e he hb hk
  have hu := window s w ((show star s w - 2*ε-κ ≤ t from by linarith))
    (ha.trans (sub_le_sub_left hg _)) hc
  exact ⟨hu,HistoricalInformation.odds hv hr hu⟩

end Conflict












end RenewableSelfRevision.HistoricalBelief
