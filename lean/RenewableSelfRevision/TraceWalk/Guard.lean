import RenewableSelfRevision.TraceWalk.PhysicalTest
import RenewableSelfRevision.TraceWalk.Conditional

/-! Exact ordered readiness is a measurable observation of the prepared
deficit. A general measured guard with vanishing scale error is also allowed. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable {G : Set (ι → ℝ)} {γ : ℝ} (hg : Joint.Geometry G γ)

theorem run_continuous (w : List ℝ) : Continuous (fun x => Reserve.run x w) := by
  induction w with
  | nil => exact continuous_id
  | cons a w ih => exact ih.comp (continuous_const.max (continuous_id.add continuous_const))

omit [Fintype S] [Fintype ι] in
theorem balances_continuous (w : List A) :
    Continuous (fun x : ι → ℝ => Q.balances L (B • x) s w) :=
  continuous_pi fun j => (run_continuous _).comp (continuous_const.mul (continuous_apply j))

omit [Fintype S] in
theorem inspect_measurable (t : Time T) (i : ι) (ε : ℝ) (w : List A) :
    MeasurableSet {x | inspect Q s L t i x ε B w} :=
  measurableSet_lt (((continuous_apply i).comp
    (balances_continuous Q s L (B:=B) (w.take (ticks B t)))).div_const _).measurable
    measurable_const

def exactGuard (G : Set (ι → ℝ)) (B : ℝ) (x : ι → ℝ) (w : List A) :=
  Q.everyStep L (inRegion G B) (B • x) s w

include hg in
omit [Fintype S] [Fintype ι] in
theorem exact_closed (w : List A) :
    IsClosed {x | exactGuard Q s L G B x w} := by
  have hc : IsClosed {y | inRegion G B y} := by
    have hh : {y | inRegion G B y} = (fun z => B • z) '' G := by
      ext y
      constructor
      · rintro ⟨z,hz,h⟩
        exact ⟨z,hz,(funext h).symm⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,fun _ => rfl⟩
    rw [hh]
    exact (hg.compact.image (continuous_const.smul continuous_id)).isClosed
  simp only [exactGuard,everyStep,endpoints,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun b =>
    isClosed_iInter fun _ => hc.preimage (balances_continuous Q s L u)) ?_
  refine isClosed_iInter fun u => isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun k => hc.preimage ?_
  exact continuous_pi fun j => (run_continuous _).comp
    ((continuous_apply j).comp (balances_continuous Q s L u))

def Prepared (G : Set (ι → ℝ)) (P : ℝ → (ι → ℝ) → List A → Prop) (e : ℝ → ℝ) :=
  (∀ᶠ B in atTop, ∀ w, MeasurableSet {x | P B x w}) ∧
  ∀ᶠ B in atTop, ∀ x ∈ G, Frame Q s L G B (e B) x (P B x)

include hg in
omit [Fintype S] in
theorem exact_prepared : Prepared Q s L G (exactGuard Q s L G) (fun _ => 0) := by
  refine ⟨Eventually.of_forall (fun _ w => (exact_closed Q s L hg w).measurableSet),
    Eventually.of_forall (fun B x _ => ?_)⟩
  simp only [Frame,add_zero,sub_zero,one_mul]
  exact ⟨fun _ h => h.1,fun _ h => h⟩

include hg in
omit [Fintype S] [Fintype ι] in
theorem exact_paid {x : ι → ℝ} (hx : 0 ≤ x) (hb : 0 < B)
    (h : exactGuard Q s L G B x w) (i : ι) :
    funded B (B-B*x i) (Q.book (L i) s w) := by
  refine Q.everyStep_funded L (P:=inRegion G B) ?_ (fun j => mul_nonneg hb.le (hx j)) h i
  rintro _ ⟨g,hu,h⟩ j
  rw [h j]
  exact mul_le_of_le_one_right hb.le (hg.cap _ hu j)

end RenewableSelfRevision.TraceWalk
