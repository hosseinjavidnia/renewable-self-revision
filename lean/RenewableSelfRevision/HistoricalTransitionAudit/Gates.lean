import RenewableSelfRevision.HistoricalTransitionAudit.Poisson
import RenewableSelfRevision.HistoricalDynamics.Continuity

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Poisson
open Predictor HistoricalDynamics Filter Topology Finset
open scoped Matrix Matrix.Norms.Operator Classical

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {a : ℝ} (N : Network S A)
  (Q : (S → A) → Matrix S S ℝ)

def rows (p : S → A) := Matrix.of fun i j => N.P i (p i) j

omit [Fintype A] [Nonempty A] in
theorem substoch (p : S → A) : Subkernel (rows N p) :=
  ⟨fun _ _ => N.pos _ _ _,fun _ => N.sub _ _⟩

omit [Fintype A] [Nonempty A] in
theorem powers (p : S → A) (n : ℕ) (i : S) (h : List S) :
    rings (rows N p) i n = N.life (fun _ => p) n h i := by
  induction n generalizing i h with
  | zero => simp [rings,Network.life,Matrix.one_apply]
  | succ n ih =>
    rw [Network.life,Network.row,rings,pow_succ']
    simp only [Matrix.mul_apply,←ih,rings,mul_sum]
    rw [sum_comm]
    rfl

variable (ha : 0<a) (hr : ∀ p,Step (Q p) a = rows N p)

include ha hr in
omit [Fintype A] [Nonempty A] in
theorem transfer (p : S → A) (i : S) :
    Tendsto (fun t => ∑ j,flow (Q p) t i j) atTop
      (𝓝 (⨅ n, N.life (fun _ => p) n [] i)) := by
  have hh := survival ha (Q:=Q p) (by rw [hr];exact substoch N p) i
  simp_rw [hr, fun n => powers N p n i []] at hh
  exact hh

include ha hr in
theorem optimal (i : S) :
    IsGreatest {l | ∃ p, Tendsto (fun t => ∑ j,flow (Q p) t i j) atTop (𝓝 l)} (N.v i) := by
  refine ⟨⟨N.best N.v,?_⟩,?_⟩
  · have hh := transfer N Q ha hr (N.best N.v) i
    have hu := tendsto_atTop_ciInf (decreasing (substoch N (N.best N.v)) i)
      (show BddBelow (Set.range (rings (rows N (N.best N.v)) i)) from
        ⟨0,by rintro _ ⟨j,rfl⟩;exact sum_nonneg fun _ _ =>
          ((substoch N _).pow _).nn _ _⟩)
    simp_rw [fun n => powers N (N.best N.v) n i []] at hu
    have hu' := hu.congr (fun n => powers N (N.best N.v) n i [])
    rwa [tendsto_nhds_unique hu' (N.survivalLimit [] i)] at hh
  · rintro l ⟨p,hp⟩
    rw [tendsto_nhds_unique hp (transfer N Q ha hr p i)]
    apply ge_of_tendsto (N.limit i)
    have h : BddBelow (Set.range (fun n => N.life (fun _ => p) n [] i)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨n,rfl⟩
      change (0:ℝ)≤N.life (fun _ => p) n [] i
      rw [←powers]
      exact sum_nonneg fun _ _ => ((substoch N p).pow _).nn _ _
    exact Eventually.of_forall fun n => (ciInf_le h n).trans (N.lifeUpper _ n [] i)

end RenewableSelfRevision.HistoricalTransitionAudit.Poisson
