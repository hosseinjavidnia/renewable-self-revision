import RenewableSelfRevision.HistoricalFieldForward.Projection
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Gaussian
open HistoricalFieldPaths HistoricalFieldAudit Cycle
open scoped NNReal
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    (G : Gate (X × (ι → ℝ))) (b : Background X) (m : ι → Mode) {r : ℝ} (hr : 0 < r)
local notation "T" => State (Fin 6) X ι
local notation "K" => Channels.kernel (channels hr) G b m 0
local notation "S" => Channels.law (channels hr) G b m 0
local notation "L" => Switch.run (Channels.law (channels hr) G b m 0)
local notation "J" => Construction.law (channels hr) G b m 0

variable (x : State (Fin 6) X ι) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hp : HistoricalFieldAudit.Test f)

include hf hp in
theorem ergodic [Nonempty ι] :
    ∀ᵐ z ∂(J) x, Tendsto (fun t => (∫ s in Ioc 0 t, f (Sample.X z s).2.2)/t)
      atTop (𝓝 (∫ y, f y ∂equilibrium m)) := by
  let y := embed 0 x.2.2
  let G₀ := always ι
  obtain ⟨i,hm⟩ := Finite.exists_min (fun i => (m i).a)
  have ha := (m i).ha
  have hc : ∀ phase : Fin 6, ∑ j : ι, (0 : Fin 6 → ι → ℝ) phase j ^ 2 ≤ (0:ℝ)^2 :=
    by simp
  obtain ⟨W,hV,hK,hW⟩ := skeleton m 0 G₀ hr (fun _ => le_rfl) (fun _ => zero_lt_one)
    ha hm le_rfl hc
  obtain ⟨δ,ρ,ν,hgeo,_,hl,_⟩ := W.conclusion y
  rw [← identified m hr hp hW hl]
  have hd := (channels hr).drift G₀ (fixed Unit) m 0 ha hm le_rfl hc
  have h := Construction.realization (channels hr) G b m 0 x
  have hF : HistoricalFieldAudit.Test (Function.uncurry (fun z : Construction.Ω (Fin 6) X ι =>
      fun t => f (Sample.X z t).2.2)) :=
    ⟨hp.1.comp (measurable_snd.comp (measurable_snd.comp h.1)),fun _ => hp.2 _⟩
  have hh (n : ℕ) (g : E ι → ℝ) : W.eval n g = eval m 0 G₀ hr n g := by
    funext z
    rw [Skeleton.eval,hW n]
    rfl
  have hg : HistoricalFieldAudit.Test (fun z : E ι => f z.2.2) :=
    ⟨hp.1.comp (measurable_snd.comp measurable_snd),fun _ => hp.2 _⟩
  refine Skeleton.ergodic hgeo hl y (fun t => P m 0 G₀ hr t y)
    (fun t ht => by rw [hV]; exact (hd y ht).1) ?_ (eval m 0 G₀ hr)
    (fun _ _ _ hg => test m 0 G₀ hr hg _) ?_ (fun _ _ _ _ => rfl) hF hg ?_
  · intro t ht
    rw [hV,hK]
    have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)
    refine (hd y ht).2.trans (add_le_add (mul_le_of_le_one_left (Vpos y) h1) ?_)
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (exp_pos _).le)
  · intro t ht g hg n z
    rw [hh,hh,← semigroup m 0 G₀ hr (Nat.cast_nonneg n) ht z (hg.int _),
      ← semigroup m 0 G₀ hr ht (Nat.cast_nonneg n) z (hg.int _),add_comm]
  intro s t hs ht l
  refine (pair G b m hr x hf hp s t hs ht G₀ l).trans ?_
  have hq : 0 ≤ t-s-⌊t-s⌋₊ := sub_nonneg.mpr (Nat.floor_le (sub_nonneg.mpr ht))
  rw [hh]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← semigroup m 0 G₀ hr (Nat.cast_nonneg _) hq z (hg.int _),add_sub_cancel]

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
