import RenewableSelfRevision.HistoricalCore.S012_012_014
import RenewableSelfRevision.Learning.Damage

/-! S12.16, channel identification with distinguishable marks, including
marks on self jumps of the unflagged state. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open Set Topology Filter RenewableSelfRevision.Learning
open scoped Classical

structure Flags (S E : Type*) [Fintype S] [Fintype E] where
  start : S
  generator : Gen S
  fired : S → ℝ
  next : E → S
  r : E → ℝ
  target : E
  init : fired start = 0
  nextFlag : ∀ i, fired (next i) = if i = target then 1 else 0
  firstRow : ∀ v, generator v start = ∑ i, r i * (v (next i) - v start)

namespace Flags
variable {S E : Type*} [Fintype S] [Fintype E] (D : Flags S E)

def read : Gen S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj D.start).comp (ContinuousLinearMap.apply ℝ (S → ℝ) D.fired)

def law := response D.read D.generator

theorem derivative : Tendsto (fun h => D.law h / h) (𝓝[>] 0) (𝓝 (D.r D.target)) := by
  have he : D.read 1 = 0 := D.init
  have hs : D.read D.generator = D.r D.target := by
    change D.generator D.fired D.start = _
    simp [D.firstRow,D.init,D.nextFlag]
  simpa [he,hs,law] using response_leading D.read D.generator

theorem identify {S' E' : Type*} [Fintype S'] [Fintype E'] (F : Flags S' E')
    {p : ℝ} (hp : 0 < p)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), p * D.law t = p * F.law t) : D.r D.target = F.r F.target := by
  have eq : ∀ᶠ t in 𝓝[>] (0:ℝ), D.law t / t = F.law t / t :=
    h.mono (fun _ hx => congrArg (· / _) (mul_left_cancel₀ hp.ne' hx))
  exact tendsto_nhds_unique (D.derivative.congr' eq) F.derivative

end Flags

namespace Atlas
variable {V U I J : Type*} (P : Survey V I) (Q : Survey U J)
  (e : V ≃ U) (t : I ≃ J)

structure Match : Prop where
  fixed : ∀ A, P.gate A ↔ Q.gate (e '' A)
  readings : ∀ A i, P.measured A i = Q.measured (e '' A) (t i)
  targets : ∀ i, P.baseline i ↔ Q.baseline (t i)
  levels : ∀ i, P.threshold i = Q.threshold (t i)
  errors : ∀ i, P.tol i = Q.tol (t i)

variable {P Q e t}

theorem Match.equivalent (m : Match P Q e t) (A : Set V) : A ∈ P.passes ↔ e '' A ∈ Q.passes := by
  have heu : e '' univ = univ := image_univ_of_surjective e.surjective
  simp only [Survey.passes,Survey.intact,mem_setOf_eq,m.fixed,m.readings,m.targets,m.levels,
    m.errors,heu]
  refine and_congr_right (fun _ => and_congr ?_ (and_congr ?_ ?_))
  all_goals conv_rhs => rw [t.surjective.forall]

theorem Match.minimal (m : Match P Q e t) (A : Set V) :
    A ∈ minima P.passes ↔ e '' A ∈ minima Q.passes := transport e m.equivalent

theorem Match.possible (m : Match P Q e t) (x : V) :
    x ∈ ⋃₀ minima P.passes ↔ e x ∈ ⋃₀ minima Q.passes :=
  union_transport e m.equivalent x

theorem Match.necessary (m : Match P Q e t) (x : V) :
    x ∈ ⋂₀ minima P.passes ↔ e x ∈ ⋂₀ minima Q.passes := by
  rw [mem_sInter,mem_sInter]
  constructor
  · intro h B hb
    obtain ⟨A,rfl⟩ := (Set.image_surjective.mpr e.surjective) B
    exact mem_image_of_mem e (h _ ((m.minimal A).mpr hb))
  exact fun h A ha => e.injective.mem_set_image.mp (h _ ((m.minimal A).mp ha))

end Atlas
end RenewableSelfRevision.HistoricalCore
