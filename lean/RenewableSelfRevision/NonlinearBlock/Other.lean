import RenewableSelfRevision.NonlinearBlock.Ordered
import RenewableSelfRevision.NonlinearBlock.Rank
import RenewableSelfRevision.Routed.Marked

/-! Payment of all coordinates outside the nonlinear block. A source
port can only receive the contents of another source port or a fresh
load. Critical balances are read exclusively from the nonlinear book. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Routed
open scoped Classical
variable {S A V : Type*} [Fintype S] [Fintype A] [Fintype V] {Q : Law S A}
    (R : Routes Q V) (o : S) (B : ℝ)

def sources (i : S) (x : V → ℝ) : List A → Prop
  | [] => True
  | a::w => (∀ v, R.replaced i v → funded B (x v) (R.use i a v)) ∧
             sources (Q.dest i a) (R.advance B i x a) w

omit [Fintype S] in
theorem sources_iff {i : S} {x y : V → ℝ} (h : ∀ v, R.replaced i v → x v = y v)
    {w : List A} (ha : Q.admissible i w) :
    sources R B i x w ↔ sources R B i y w := by
  induction w generalizing i x y with
  | nil => simp [sources]
  | cons a w ih =>
    rw [sources,sources]
    refine and_congr (forall_congr' fun v => forall_congr' fun hv => by rw [h v hv])
      (ih ?_ ha.2)
    intro v hv
    unfold Routes.advance
    cases he : R.prev i a v with
    | none => rfl
    | some u => simp only [h u (R.replaced_prev ha.1 he hv)]

omit [Fintype S] in
theorem sources_from_cut {B : ℝ} (hc : R.Cut) (hb : R.Sufficient B)
    {i : S} {x : V → ℝ} (hx : R.Ready B i x) {w : List A} (ha : Q.admissible i w) :
    sources R B i x w := by
  induction w generalizing i x with
  | nil => trivial
  | cons a w ih =>
    rw [sources]
    exact ⟨fun _ h => R.replaced_funded hc hb hx ha.1 h, ih (R.ready_step hc hb hx ha.1) ha.2⟩

def entire (U : Book (R.Lift o) A (CriticalLine R o)) (G : Set (State R o))
    (B : ℝ) (i : R.Lift o) (w : List A) :=
  sources R B (R.mode o i) (fun _ => B) w ∧
  (∀ l, ¬(load R o l = 0 ∧ moving R o l) →
    funded B B ((R.lifted o).book (R.lists o l) i w)) ∧
  visits (R.lifted o) U B i 0 w ⊆ G

theorem whole_access (U : Book (R.Lift o) A (CriticalLine R o))
    {G : Set (State R o)} {γ : ℝ} (hg : Geometry G γ)
    (hc : R.Cut) (hm : ∀ l, load R o l ≤ 0) :
    Access (R.lifted o) U (surplus R o) (entire R o U G) G (fun _ => 0) := by
  refine ⟨tendsto_const_nhds,Eventually.of_forall fun _ _ _ _ h =>
    ⟨0,le_rfl,fun x hx => ⟨x,h.2.2 hx,(dist_self _).le⟩⟩,?_⟩
  intro d hd
  filter_upwards [Perron.bounded_channels (R.lifted o) (fixed R o) (fun l => l.property),
      R.sufficient_eventually] with B hf hb
  intro i w ha hs h
  have hw := (lift_admissible R o i w).mp ha
  refine ⟨sources_from_cut R hc hb (R.ready_full hb _) hw,?_,fun y hy =>
    hg.down _ (h y hy) y (visits_nn _ U B i le_rfl w y hy)
      (fun j => le_add_of_nonneg_right hd.le)⟩
  intro l hl
  rcases (hm l).lt_or_eq with hn|hz
  · exact hs ⟨l,hn⟩
  · have nt : ¬moving R o l := fun h' => hl ⟨hz,h'⟩
    simpa only [Pi.zero_apply,sub_zero] using hf i w ha ⟨l,nt⟩

end RenewableSelfRevision.NonlinearBlock
