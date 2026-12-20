import RenewableSelfRevision.TrialAudit.Draw
import RenewableSelfRevision.TrialAudit.Cycle
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open Finset WitnessAudit.Graph
namespace Net
variable {S : Type} {g : Net S} {x y : State S} {u : List (Op S)} {j : S}

theorem isolated (hu : x.unused = false) (hx : j ∉ x.live)
    (hj : ∀ i, i ≠ j → ¬g.arcs i j) (h : Path g x u y) :
    y.unused = false ∧ j ∉ y.live := by
  induction h with
  | endAt => exact ⟨hu,hx⟩
  | @next x y i v hi hv ih =>
    apply ih
    · cases i <;> simp [move,hu]
    cases i with
    | grow t k =>
      have hn : j ≠ k := by
        intro he
        subst k
        exact hj t (fun h => hx (h ▸ hi.2.1)) hi.2.2.2
      simp [move,hx,hn]
    | _ => simp_all [move,fires]

def Restorable (g : Net S) : Prop :=
  ∀ j, ∃ x y u, x.unused = false ∧ j ∉ x.live ∧ Path g x u y ∧ j ∈ y.live

theorem single_hit (h : g.Restorable) (j : S) :
    ∃ i, i ≠ j ∧ g.arcs i j := by
  obtain ⟨x,y,u,hu,hx,hh,hy⟩ := h j
  by_contra! hno
  exact (isolated hu hx hno hh).2 hy

variable [Fintype S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Ω → Net S} {p : ℝ}

theorem obstruction (h : Edges (fun w => (d w).arcs) μ p) (A : Finset S) :
    μ.real {w | (d w).Restorable} ≤ (1-(1-p)^(Fintype.card S-1))^A.card := by
  haveI := h.indep.isProbabilityMeasure
  rw [← h.all A]
  refine measureReal_mono (fun w hw => Set.mem_iInter₂.mpr fun j _ hno => ?_)
  obtain ⟨i,hi,he⟩ := single_hit (show (d w).Restorable from hw) j
  exact Set.mem_iInter₂.mp hno i (mem_erase.mpr ⟨hi,mem_univ i⟩) he
theorem sparse {x b : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hu : ∀ n, x n ≤ 1)
    (hb : Tendsto b atTop atTop) (hs : ∀ᶠ n : ℕ in atTop, (n:ℝ)*x n ≤ log n - b n)
    (draw : ∀ n : ℕ, Ω → Net (Fin n)) (meas : ℕ → Measure Ω)
    (h : ∀ᶠ n in atTop, Edges (fun w => (draw n w).arcs) (meas n) (x n)) :
    Tendsto (fun n => (meas n).real {w | (draw n w).Restorable}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (HistoricalFormation.scarce hx hu hb hs) (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  let i : Fin n := ⟨0,hp⟩
  simpa [card_erase_of_mem (mem_univ i)] using obstruction hn (univ.erase i)
end Net
end RenewableSelfRevision.TrialAudit
