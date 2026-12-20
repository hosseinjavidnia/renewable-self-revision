import RenewableSelfRevision.Missed.Frequency
import RenewableSelfRevision.Missed.Gain
import RenewableSelfRevision.Routed.Regimes

/-! Interpretation of reference discrepancies for ordered withdrawals,
live material labels and stocks which can be replaced. The hidden state
may include the history. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft Transport Perron.Block Reserve
open scoped Classical
variable {S A X V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Perron.Block S A) (R : Routes M.eigen.law V) (o : S)
    {p B K c d : ℝ} {n : ℕ}

local notation "Q" => R.lifted o
local notation "Z" => R.Lift o
local notation "T" => M.eigen.law
local notation "λ₀" => M.eigen.root


structure Menu (X : Type*) where
  actions : ℝ → Offered Z A X ℝ
  stock : ℝ → Z → X → V → ℝ
  fits : ∀ B ≥ 0, ∀ i x v, stock B i x v ∈ Set.Icc (0:ℝ) B
  keep : ∀ B ≥ 0, ∀ i x a j y m, actions B i x a j y m false →
    0 < (T).p (R.mode o i) a ∧ j = (Q).dest i a ∧
    R.paidEdge B (R.mode o i) (stock B i x) a ∧
    stock B j y = R.advance B (R.mode o i) (stock B i x) a

variable {M R o} (D : Menu M R o X)

def Menu.reference (B : ℝ) (i : Z) (x : X) (w : List A) :=
  (T).admissible (R.mode o i) w ∧ R.paid B (R.mode o i) (D.stock B i x) w

abbrev Menu.rule (B : ℝ) := pricedRule (D.actions B) 0

theorem Menu.test (hB : 0 ≤ B) (hp : 0 ≤ p) (hp' : p < 1) :
    Test Q (D.rule B) p 0 p (D.reference B) := by
  refine ⟨fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro _ _ _ _ _ _ d _
    cases d <;> simp [bill,discount,hp,hp'.le]
  · rintro i x a j y r d ⟨m,hm,_⟩ hh
    cases d
    · obtain ⟨ha,rfl,hu,hv⟩ := D.keep _ hB _ _ _ _ _ _ hm
      refine ⟨rfl,fun w h => ?_⟩
      rw [reference,R.mode_succ o i a ha,hv] at h
      exact ⟨⟨ha,h.1⟩,hu,h.2⟩
    · simp [bill,discount] at hh

def Menu.value (B : ℝ) (i : Z) (x : X) (l : R.Label o) :=
  D.stock B i x (R.labels o i l)

def Menu.bounded (l : R.Label o) (K : ℝ) :=
  ∀ B ≥ 0, ∀ i x a j y m, D.actions B i x a j y m true →
    D.value B j y l ≤ D.value B i x l + K

theorem Menu.carries (hB : 0 ≤ B) (l : R.Label o) (hk : D.bounded l K) :
    Carried Q (D.rule B) (net (R.lists o l)) K (fun i x => D.value B i x l) := by
  refine ⟨fun _ _ => (D.fits B hB _ _ _).1,?_⟩
  rintro i x a j y _ d ⟨m,hm,_⟩
  constructor
  · rintro rfl
    obtain ⟨ha,rfl,_,he⟩ := D.keep _ hB _ _ _ _ _ _ hm
    refine ⟨rfl,?_⟩
    dsimp only [Menu.value]; rw [he,R.advance_label _ _ _ _ _ ha]
    exact remaining_le (D.fits B hB _ _ _).2 _
  · rintro rfl
    exact hk B hB _ _ _ _ _ _ hm

theorem raise_start {B x : ℝ} (hx : 0 ≤ x) (w : List ℝ)
    (h : funded B (B-x) w) : funded B (B-0) w := by
  rw [funded_iff le_rfl]
  rw [funded_iff hx] at h
  intro u v e
  obtain ⟨hu,hv⟩ := (run_le hx u _).mp (h u v e)
  exact (run_le le_rfl _ _).mpr ⟨(add_le_add_right hx _).trans hu,hv⟩

theorem Menu.carried_test (hB : 0 ≤ B) (i : Z) (x : X) (n : ℕ) :
    (Q).probability n i (D.reference B i x) ≤ (Q).probability n i (Routed.paid R o B i) := by
  refine (Q).probability_mono fun w _ h l => ?_
  have h' := R.projection o B i (D.stock B i x) w h.1 (fun _ => D.fits B hB _ _ _) h.2
  exact raise_start (sub_nonneg.mpr (D.fits B hB _ _ _).2) _ (h' l)

theorem Menu.replaceable_test (B : ℝ) (i : Z) (x : X) (n : ℕ) :
    (Q).probability n i (D.reference B i x) ≤
      (T).probability n (R.mode o i) (R.paid B (R.mode o i) (D.stock B i x)) := by
  refine le_trans ((Q).probability_mono (R:=R.paid B (R.mode o i) (D.stock B i x))
    (fun _ _ h => h.2)) ?_
  simp only [probability,Law.expect,R.weight_lift]
  exact le_rfl

end RenewableSelfRevision.Missed
