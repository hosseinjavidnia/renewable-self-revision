import RenewableSelfRevision.Transport.Failure
import RenewableSelfRevision.Transport.Labels

/-! Exact reduction of the routed physical event to ordered inherited tests
on the reachable labelled law. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport.Routes
open Markov Markov.Law Reserve Filter
open scoped Classical
variable {S A V : Type*} [Fintype A] [Fintype V] {Q : Law S A}
    (R : Routes Q V) (o : S)

def read (B : ℝ) (z : R.Lift o) (x : V → ℝ) (l : R.Label o) :=
  B - x (R.labels o z l)

theorem read_full (B : ℝ) (z : R.Lift o) : R.read o B z (fun _ => B) = 0 := by
  funext l
  exact sub_self _

variable [Fintype S]

theorem advance_label (B : ℝ) (z : R.Lift o) (x : V → ℝ) (a : A)
    (hp : 0 < Q.p (R.mode o z) a) (l : R.Label o) :
    R.advance B (R.mode o z) x a (R.labels o ((R.lifted o).dest z a) l) =
      remaining B (x (R.labels o z l)) (R.lists o l z a) := by
  rw [advance,R.prev_label o z a hp]
  rfl

theorem label_cons (B : ℝ) (z : R.Lift o) (x : V → ℝ) (a : A) (w : List A)
    (hp : 0 < Q.p (R.mode o z) a) :
    Perron.paid (R.lifted o) (R.lists o) B z (R.read o B z x) (a::w) ↔
      (∀ l, funded B (x (R.labels o z l)) (R.lists o l z a)) ∧
      Perron.paid (R.lifted o) (R.lists o) B ((R.lifted o).dest z a)
        (R.read o B ((R.lifted o).dest z a) (R.advance B (R.mode o z) x a)) w := by
  simp only [Perron.paid,book,paid_join,read,sub_sub_cancel,forall_and,
    R.advance_label o B z x a hp,remaining]

theorem projection (B : ℝ) (z : R.Lift o) (x : V → ℝ) (w : List A)
    (ha : Q.admissible (R.mode o z) w)
    (hx : ∀ l, 0 ≤ x (R.labels o z l) ∧ x (R.labels o z l) ≤ B)
    (h : R.paid B (R.mode o z) x w) :
    Perron.paid (R.lifted o) (R.lists o) B z (R.read o B z x) w := by
  induction w generalizing z x with
  | nil => simpa only [Perron.paid,read,sub_sub_cancel,book,funded] using hx
  | cons a w ih =>
    rw [admissible] at ha
    rw [paid] at h
    rw [R.label_cons o B z x a w ha.1]
    refine ⟨fun l => h.1 _,ih _ _ (by rw [R.mode_succ o z a ha.1]; exact ha.2) ?_ ?_⟩
    · intro l
      rw [R.advance_label o B z x a ha.1]
      have h1 := h.1 (R.labels o z l)
      have hd : funded B (remaining B (x (R.labels o z l)) (R.lists o l z a)) [] :=
        ((paid_join B _ (R.lists o l z a) []).mp (by rwa [List.append_nil])).2
      exact hd
    · rw [R.mode_succ o z a ha.1]
      exact h.2

theorem funding (h : R.Cut) {B : ℝ} (hb : R.Sufficient B)
    (z : R.Lift o) (x : V → ℝ) (w : List A)
    (ha : Q.admissible (R.mode o z) w) (hx : R.Ready B (R.mode o z) x)
    (hw : Perron.paid (R.lifted o) (R.lists o) B z (R.read o B z x) w) :
    R.paid B (R.mode o z) x w := by
  induction w generalizing z x with
  | nil => trivial
  | cons a w ih =>
    rw [admissible] at ha
    rw [R.label_cons o B z x a w ha.1] at hw
    rw [paid]
    constructor
    · intro v
      by_cases hv : R.replaced (R.mode o z) v
      · exact R.replaced_funded h hb hx ha.1 hv
      · let u : R.Inherited (R.mode o z) := ⟨v,hv⟩
        have hp := hw.1 ((R.labels o z).symm u)
        unfold lists at hp
        rw [Equiv.apply_symm_apply] at hp
        exact hp
    · have hp := ih _ _ (by rw [R.mode_succ o z a ha.1]; exact ha.2)
        (by rw [R.mode_succ o z a ha.1]; exact R.ready_step h hb hx ha.1) hw.2
      rwa [R.mode_succ o z a ha.1] at hp

theorem full_equivalence (h : R.Cut) {B : ℝ} (hb : R.Sufficient B) (hB : 0 ≤ B)
    (w : List A) (ha : Q.admissible o w) :
    R.paid B o (fun _ => B) w ↔
      Perron.paid (R.lifted o) (R.lists o) B (R.start o) 0 w := by
  rw [← R.read_full o B (R.start o)]
  exact ⟨R.projection o B (R.start o) (fun _ => B) w ha (fun _ => ⟨hB,le_rfl⟩),
    R.funding o h hb (R.start o) (fun _ => B) w ha (R.ready_full hb o)⟩

end RenewableSelfRevision.Transport.Routes
