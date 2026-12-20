import RenewableSelfRevision.HistoricalFieldPaths.Sample

/-! Agreement of the full observation and any longer tape on complete past
intervals. Countably many upper grids suffice for simultaneous agreement. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace System
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E]
    (S : System D E)
open Tape

variable (μ : Measure D) [IsProbabilityMeasure μ]

open Sample HistoricalFieldClosure.Stopping
variable [T2Space E] [SecondCountableTopology E] [BorelSpace E]
    (J : ∀ s, 0 ≤ s → S.base.Splice μ s)
include J

theorem later (x : E) (u : ℝ) (n k : ℕ) (hn : u ≤ n) (hk : n ≤ k) :
    ∀ᵐ z ∂S.law μ x, Tape.read (z k) u = Tape.read (z n) u := by
  induction k, hk using Nat.le_induction with
  | base => exact Eventually.of_forall fun _ => rfl
  | succ k hk ih =>
    filter_upwards [ih,S.keeps μ x k u,S.clock μ J x k] with z hz he ht
    exact (he (ht.symm ▸ (hn.trans (Nat.cast_le.mpr hk)))).trans hz

theorem agree (x : E) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : u < n) :
    ∀ᵐ z ∂S.law μ x, X z u = Tape.read (z n) u := by
  have he : u ≤ ((⌊u⌋₊+1:ℕ):ℝ) := by simpa using (Nat.lt_floor_add_one u).le
  filter_upwards [S.later μ J x u _ n he ((Nat.floor_lt hu).mpr hn)] with z hz
  rw [X,max_eq_left hu,hz]

theorem through (x : E) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (hn : t < n) :
    ∀ᵐ z ∂S.law μ x, ∀ u ∈ Icc 0 t, X z u = Tape.read (z n) u := by
  have all (i k) : ∀ᵐ z ∂S.law μ x, atGrid i k ∈ Icc 0 t →
      X z (atGrid i k) = Tape.read (z n) (atGrid i k) := by
    by_cases h : atGrid i k ∈ Icc 0 t
    · exact (S.agree μ J x h.1 n (h.2.trans_lt hn)).mono fun _ hz _ => hz
    exact Eventually.of_forall fun z e => (h e).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (all i)),
    S.agree μ J x ht n hn] with z hz he
  intro u hu
  rcases hu.2.eq_or_lt with rfl|hu'
  · exact he
  have hd : Tendsto (fun k => upper k u) atTop (𝓝[≥] u) := by
    simpa using upper_right hu.1 0
  have h1 := (Sample.right z u hu.1).tendsto.comp hd
  have h2 := (Tape.right (z n) u).tendsto.comp hd
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [(tendsto_nhdsWithin_iff.mp hd).1.eventually (gt_mem_nhds hu'),
    (tendsto_nhdsWithin_iff.mp hd).2] with k hk hk'
  exact hz k (index k u) ⟨hu.1.trans hk',le_of_lt hk⟩

end System

end RenewableSelfRevision.HistoricalFieldPaths
