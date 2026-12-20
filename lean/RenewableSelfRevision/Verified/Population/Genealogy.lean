import RenewableSelfRevision.Verified.Population.Observed

/-! Extract an actual infinite parent-to-child sequence on the faithful
survival event. Every chosen child has its own unbounded continuation. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical

def daughter (i j : Node) := ∃ k : ℕ, j = i ++ List.replicate k false ++ [true]

namespace Model
variable {S : Type} (P : Model S)

def live (s : Option S) (w : Tree) (i : Node) :=
  P.deep (P.state s w i) (below w i)

theorem extend (s : Option S) (w : Tree) (i : Node) (b : Bool) :
    P.live s w (i++[b]) ↔
      P.deep (P.update (P.state s w i) (below w i) b) (sub b (below w i)) := by
  have he : below w (i++[b]) = sub b (below w i) := by
    funext j
    simp [below,sub]
  rw [live,(P.transitions s w i b).1,he]

theorem next_live {p : ℝ} (hstep : ∀ (s : Option S) w,
    P.update s w false ≠ none → (root w).2 ≤ p) {s : Option S} {w : Tree}
    (hm : mortal p w) (i : Node) (hi : P.live s w i) :
    ∃ j, P.live s w j ∧ daughter i j := by
  obtain ⟨k,hk⟩ := hm i
  induction k generalizing i with
  | zero =>
    rcases P.edge hi with hl | hr
    · exact (hk.not_ge (hstep _ _ (P.present hl))).elim
    · exact ⟨_,(P.extend s w i true).mpr hr,0,by simp⟩
  | succ k ih =>
    rcases P.edge hi with hl | hr
    · have h' : p < (w ((i++[false])++List.replicate k false)).2 := by
        simpa [List.replicate_succ] using hk
      obtain ⟨j,hj,m,he⟩ := ih _ ((P.extend s w i false).mpr hl) h'
      exact ⟨j,hj,m+1,by simpa [List.replicate_succ] using he⟩
    · exact ⟨_,(P.extend s w i true).mpr hr,0,by simp⟩

theorem lineage {p : ℝ} (hstep : ∀ (s : Option S) w,
    P.update s w false ≠ none → (root w).2 ≤ p) {s : Option S} {w : Tree}
    (hm : mortal p w) (h : P.deep s w) (hg : P.good w) :
    ∃ path : ℕ → Node, path 0 = [] ∧ (∀ n, P.state s w (path n) ≠ none) ∧
      (∀ n, daughter (path n) (path (n+1))) ∧
      Tendsto (fun n => P.stamp s w (path n)) atTop atTop := by
  let V := {i : Node // P.live s w i}
  let initial : V := ⟨[],h⟩
  have hs (i : V) : ∃ j : V, daughter i.val j.val := by
    obtain ⟨j,hj,h'⟩ := P.next_live hstep hm i.val i.property
    exact ⟨⟨j,hj⟩,h'⟩
  choose move hmove using hs
  let x : ℕ → V := Nat.rec initial (fun _ z => move z)
  have he (n : ℕ) : daughter (x n).val (x (n+1)).val := hmove (x n)
  have hn (n : ℕ) : P.state s w (x n).val ≠ none := P.present (x n).property
  have hl (n : ℕ) : n ≤ (x n).val.length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨k,hk⟩ := he n
      simp only [hk,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
  refine ⟨fun n => (x n).val,rfl,hn,he,tendsto_atTop.2 ?_⟩
  intro T
  obtain ⟨m,hBound⟩ := ((hg s T).1.image List.length).bddAbove
  filter_upwards [eventually_gt_atTop m] with n hn'
  exact le_of_not_gt (fun h' => hn'.not_ge ((hl n).trans
    (hBound ⟨_,⟨hn n,h'.le⟩,rfl⟩)))

end Model

variable (f : Bool → Rates) (g : Bool)

/-- Retain only intact individuals of the original type. -/
def retain (z : Option Person) : Option Person := z.bind fun p =>
  if p.1 = g ∧ (p.2 = intact ∨ p.2 = charged) then some p else none

def conservative : Model Person :=
  {forest f with next := fun p x b => retain g ((forest f).next p x b)}

theorem exact_edge (s : Option Person) (w : Tree) (b : Bool) :
    (conservative f g).update s w b = retain g ((forest f).update s w b) := by
  cases s <;> rfl

theorem keep_eq {z : Option Person} (h : retain g z ≠ none) :
    retain g z = z := by
  cases z with
  | none => exact (h rfl).elim
  | some p =>
    simp only [retain,Option.bind_some] at h ⊢
    split_ifs at * <;> simp_all

theorem embedded (s : Option Person) (w : Tree) (i : Node)
    (hi : (conservative f g).state s w i ≠ none) :
    (conservative f g).state s w i = (forest f).state s w i ∧
    (conservative f g).stamp s w i = (forest f).stamp s w i := by
  induction i generalizing s w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b i ih =>
    have hh : (conservative f g).update s w b ≠ none := by
      intro he
      apply hi
      rw [Model.state,he,Model.dead]
    have he := (exact_edge f g s w b).trans (keep_eq g ((exact_edge f g s w b) ▸ hh))
    rw [Model.state,he] at hi
    have hu := ih ((forest f).update s w b) (sub b w) hi
    simp only [Model.stamp,Model.state,he,hu.1,hu.2]
    exact ⟨trivial,rfl⟩

theorem keep_charge : retain g (some (g,charged)) = some (g,charged) := by simp [retain]
theorem keep_intact : retain g (some (g,intact)) = some (g,intact) := by simp [retain]

theorem kept {w : Tree} (hc : clean w) (n : ℕ)
    (hw : w ∈ survive (first (f g)) (second (f g)) (f g).q n) :
    ∃ i : Node, i.length = n*2 ∧
      (conservative f g).state (some (g,intact)) w i = some (g,intact) := by
  induction n generalizing w with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := hw
    have hh := step1 f g hc h₁
    have hc' := clean_sub hc false
    rcases h₂ with ⟨hx,hy⟩ | ⟨hx,_,hy⟩
    · obtain ⟨i,hi,h'⟩ := ih (clean_sub hc' false) hy
      exact ⟨false::false::i,by simp [hi,Nat.add_mul],
        by rw [Model.state,exact_edge,hh,keep_charge,Model.state,exact_edge,step2 f g hc' hx,
          keep_intact,h']⟩
    · obtain ⟨i,hi,h'⟩ := ih (clean_sub hc' true) hy
      exact ⟨false::true::i,by simp [hi,Nat.add_mul],
        by rw [Model.state,exact_edge,hh,keep_charge,Model.state,exact_edge,step3 f g hc' hx,
          keep_intact,h']⟩

def ray (w : Tree) : Prop :=
  let s := some (g,intact)
  ∃ path : ℕ → Node, path 0 = [] ∧
    (∀ n, (conservative f g).state s w (path n) ≠ none ∧ (forest f).state s w (path n) ≠ none) ∧
    (∀ n, daughter (path n) (path (n+1))) ∧
    Tendsto (fun n => (forest f).stamp s w (path n)) atTop atTop

theorem same_type_line :
    ∀ᵐ w ∂law, w ∈ event f g → established f g w ∧ ray f g w := by
  filter_upwards [leads_to_survival f g,(conservative f g).nonexplosive,
    mortal_ae (cutoff_interval f),Population.regular (f g) intact] with w he hg hm hp
  intro h
  have hs (s : Option Person) (t : Tree) (hn : (conservative f g).update s t false ≠ none) :
      (root t).2 ≤ cutoff f := by
    apply continue_mark f s t
    intro hx
    apply hn
    rw [exact_edge,hx]
    rfl
  have hd : (conservative f g).deep (some (g,intact)) w := by
    intro n
    obtain ⟨i,hi,hx⟩ := kept f g (w:=w) (fun j => (hp j).1) n (mem_iInter.mp h n)
    exact ⟨i,by omega,by rw [hx];simp⟩
  obtain ⟨p,hp₀,hp₁,hp₂,hp₃⟩ := (conservative f g).lineage hs hm hd hg
  refine ⟨he h,p,hp₀,fun n => ⟨hp₁ n,?_⟩,hp₂,?_⟩
  · rw [←(embedded f g _ _ _ (hp₁ n)).1]
    exact hp₁ n
  exact hp₃.congr (fun n => (embedded f g _ _ _ (hp₁ n)).2)

theorem true_birth {w : Tree} {s : State}
    (h : (conservative f g).update (some (g,s)) w true ≠ none) :
    s = charged ∧ pick (f g) s (root w).2 = some faithful ∧
      (conservative f g).update (some (g,s)) w true = some (g,intact) := by
  rw [exact_edge] at h ⊢
  simp only [Model.update,forest] at h ⊢
  cases h' : pick (f g) s (root w).2 with
  | none => rw [h'] at h; exact (h rfl).elim
  | some i =>
    have hi := (selected _ _ h').1
    rw [h'] at h
    cases i <;> first | exact (h rfl).elim | skip
    · have ht : s = charged := by cases s <;> simp_all [active]
      exact ⟨ht,rfl,keep_intact g⟩
    · cases g <;> simp [next,retain] at h

theorem faithful_establishment
    (hm : 1 < RenewableSelfRevision.HistoricalBasal.Hereditary.mean (f g).q (f g).u (f g).b (D (f g))) :
    let a := f g
    let m := RenewableSelfRevision.HistoricalBasal.Hereditary.mean a.q a.u a.b (D a)
    ∃ E : Set Tree, MeasurableSet E ∧ 0 < 1-1/m ∧ 1-1/m ≤ law.real E ∧
      ∀ w ∈ E, established f g w ∧ ray f g w := by
  intro a m
  have h : D a*(a.b+a.u+D a) < a.q*a.u*a.b := by
    have hx := safe a
    have hu := a.hu
    have hb := a.hb
    exact (one_lt_div (by positivity)).mp hm
  obtain ⟨hp,hq⟩ := lower f g h
  obtain ⟨N,hN,hM,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp (same_type_line f g))
  have he : MeasurableSet (event f g) := MeasurableSet.iInter (surv_meas _ _ _)
  refine ⟨event f g \ N, he.diff hM,hp,?_,?_⟩
  · rwa [measureReal_diff_null ((measureReal_eq_zero_iff).mpr h0)]
  · intro w hw
    by_contra hn
    exact hw.2 (hN (fun hs => hn (hs hw.1)))

end Population
