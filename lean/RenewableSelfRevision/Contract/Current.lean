import RenewableSelfRevision.Contract.Fleet
import RenewableSelfRevision.Routed.Signals

noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A ι : Type*} [Fintype A] [Fintype S] [Fintype ι] {I : ι → Type*}
  [∀ j, Fintype (I j)] (Q : Law S A) (P : ∀ j, Cells S A (I j))
  {i : S} {w : List A} {B : ℝ}
open Joint Routed

variable (o : S)

def load (j : ι) := Q.mean o (Q.row (net (charges P j)))

omit [Fintype ι] in
theorem load_eq (j : ι) : Q.center o (Q.row (net (charges P j))) = load Q P o j := by
  simp only [load,Q.mean_weight,Law.center,smul_eq_mul]

def Passing := ∀ j, load Q P o j ≤ 0
abbrev Critical := {j : ι // load Q P o j = 0 ∧ Perron.positiveCircuit Q (net (charges P j))}
abbrev Negative := {j : ι // load Q P o j < 0}
abbrev Flat := {j : ι // ¬ Perron.positiveCircuit Q (net (charges P j))}
abbrev critical (j : Critical Q P o) := P j.val
abbrev negative (j : Negative Q P o) := P j.val
abbrev fixed (j : Flat Q P) := P j.val
def bookOf (j : Critical Q P o) := (P j.val).charges

omit [Fintype ι] in
theorem critical_center (j : Critical Q P o) :
    Q.center o (Q.row (net (bookOf Q P o j))) = 0 :=
  (load_eq Q P o j.val).trans j.property.1

omit [Fintype ι] in
theorem negative_center (j : Negative Q P o) :
    Q.center o (Q.row (net (guarded (negative Q P o) j))) < 0 := by
  rw [totals]
  exact (load_eq Q P o j.val).trans_lt j.property

omit [Fintype ι] in
theorem flows (h : Nonempty (Critical Q P o)) :
    circulating Q (guarded (critical Q P o)) := by
  obtain ⟨j⟩ := h
  refine ⟨j,?_⟩
  rw [totals]
  exact j.property.2

omit [Fintype ι] in
theorem split_iff (h : Passing Q P o) :
    localPaid Q P B i w ↔ localPaid Q (critical Q P o) B i w ∧
      localPaid Q (negative Q P o) B i w ∧ localPaid Q (fixed Q P) B i w := by
  constructor
  · intro hh
    exact ⟨fun j => hh j.val,fun j => hh j.val,fun j => hh j.val⟩
  · rintro ⟨hc,hn,hf⟩ j
    by_cases hj : Perron.positiveCircuit Q (net (charges P j))
    · rcases (h j).eq_or_lt with hz|hz
      · exact hc ⟨j,hz,hj⟩
      · exact hn ⟨j,hz⟩
    exact hf ⟨j,hj⟩

abbrev Read (D : Set (Critical Q P o → ℝ)) (check : Checks S A (Critical Q P o))
    (B : ℝ) (i : S) (w : List A) :=
  localPaid Q P B i w ∧ observed Q (critical Q P o) check D B i w

theorem pooled_readiness {D : Set (Critical Q P o → ℝ)} {γ : ℝ}
    (check : Checks S A (Critical Q P o)) (h : Passing Q P o) (hd : Geometry D γ) :
    ∃ e, Readiness Q (Read Q P o D check) (guarded (negative Q P o))
      (guarded (critical Q P o)) D e := by
  have he : Read Q P o D check = service Q (critical Q P o) (negative Q P o) (fixed Q P) check D := by
    funext B i w
    rw [Read,split_iff Q P o h,service,and_assoc,and_assoc]
  rw [he]
  exact readiness Q _ check _ _ hd (fun j => j.property)


variable [Nonempty S] {m : Type*} [Fintype m] (M : Perron.Block S A)
    (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)

def target := Q.center o (Q.row J)

abbrev observation := sample (bookOf Q P o) J (target Q o J)

def event (D : Set (Critical Q P o → ℝ)) (check : Checks S A (Critical Q P o))
    (B ε : ℝ) (i : S) (w : List A) :=
  Read Q P o D check B i w ∧
    currentSize (Q.accumulated J i w - w.length • target Q o J) ≤ w.length*ε

omit [Nonempty S] in
theorem mark_sum (i : S) (w : List A) :
    signal (Critical Q P o) m (Q.accumulated (observation Q P o J) i w) =
    Q.accumulated J i w - w.length • target Q o J := by
  induction w generalizing i with
  | nil => simp [accumulated]
  | cons a w ih =>
    rw [accumulated,map_add,observation,sample_mark,ih,accumulated,List.length_cons,
      add_smul,one_smul]
    abel

theorem pooled_bounds {D : Set (Critical Q P o → ℝ)} {γ : ℝ}
    (check : Checks S A (Critical Q P o)) (h : Passing Q P o) (hd : Geometry D γ)
    (hq : Q = (biased M J t).eigen.law) :
    Upper.Bounds M.weight (event Q P o J D check) (basePrice M J t (target Q o J))
      (threshold Q o (observation Q P o J) (resource m) (signal (Critical Q P o) m) D) := by
  obtain ⟨U,hu⟩ := max_gauge (m:=m)
  obtain ⟨e,he⟩ := pooled_readiness Q P o check h hd
  have hl : Joint.lift Q (observation Q P o J) (signal (Critical Q P o) m)
      M id J t (target Q o J) := by
    subst Q
    exact ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have ht := Joint.bounds Q o (observation Q P o J) (signal (Critical Q P o) m)
    M id J t (target Q o J) (Read Q P o D check) currentSize
    (guarded (negative Q P o)) (guarded (critical Q P o)) (resource m) D hl
    (sample_center _ _ _ _ _ rfl (critical_center Q P o))
    (negative_center Q P o)
    (fun j _ _ => by rw [totals];rfl) hd hu he
  have hh : event Q P o J D check = counted Q (observation Q P o J)
      (signal (Critical Q P o) m) (Read Q P o D check) currentSize := by
    funext B ε i w
    rw [event,counted,mark_sum]
  rw [hh]
  exact ht




theorem pooled_limit {D : Set (Critical Q P o → ℝ)} {γ : ℝ}
    (check : Checks S A (Critical Q P o)) (h : Passing Q P o) (hd : Geometry D γ)
    (hq : Q = (biased M J t).eigen.law) (hc : Nonempty (Critical Q P o)) (i : ℝ → S) :
    let b := basePrice M J t (target Q o J)
    let χ := cost Q o (observation Q P o J) (signal (Critical Q P o) m) (resource m) D
    let F := event Q P o J D check
    0 < χ ∧
    (∀ᶠ B in atTop, ∀ j, Upper.finiteRate (Upper.gammaSup M.weight F j B) ∧
      Upper.finiteRate (Upper.gammaInf M.weight F j B)) ∧
    Tendsto (fun B => B^2*(b-(Upper.gammaSup M.weight F (i B) B).toReal)) atTop (𝓝 χ) ∧
    Tendsto (fun B => B^2*(b-(Upper.gammaInf M.weight F (i B) B).toReal)) atTop (𝓝 χ) := by
  have ht := pooled_bounds Q P o M J t check h hd hq
  have hs := Joint.strict Q o (observation Q P o J) (guarded (critical Q P o))
    (resource m) (signal (Critical Q P o) m) hd (fun j _ _ => by rw [totals];rfl)
    (flows Q P o hc)
  exact ⟨neg_pos.mpr hs,ht.finite,ht.capacity i⟩

end RenewableSelfRevision.Contract.Pool
