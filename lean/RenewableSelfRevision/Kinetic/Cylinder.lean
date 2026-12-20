import RenewableSelfRevision.Kinetic.Slot

/-! A selected sequence of labels has positive measure at the
predeclared deadline. No success is conditioned on observing null
ticks. These are sample points of the dominating clock. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Relight
open Chamber Chamber.TestRun
open scoped Classical ENNReal NNReal

def fair : PMF Bool := PMF.bernoulli (1/2) (by norm_num)

theorem half (e : Bool) : fair e = 1/2 := by
  cases e <;> norm_num [fair,PMF.bernoulli_apply,ENNReal.coe_sub]

variable (R : Intensity) (t : ℝ≥0)

def book (e : Bool) : List Entry → PMF (List Draw)
  | [] => PMF.pure []
  | s::w => (slot R e t s).bind fun d => (book e w).map (List.cons d)

theorem book_pos (ht : 0 < t) (e : Bool) {x y : Z} {w : List Entry} (h : paid e x w y) :
    w.map target ∈ (book R t e w).support := by
  obtain ⟨hs,hp⟩ := h
  induction hs with
  | nil => simp [book]
  | cons h _ ih =>
    rw [List.forall_mem_cons] at hp
    rw [book,PMF.mem_support_bind_iff]
    exact ⟨_,attainable R e h hp.1 ht,(PMF.mem_support_map_iff ..).mpr ⟨_,ih hp.2,rfl⟩⟩

abbrev Sample := List (Bool × List Draw)

def series : Bool → ℕ → PMF Sample
  | _, 0 => PMF.pure []
  | c, n+1 => fair.bind fun e => (book R t e (leg c)).bind fun d =>
      (series (!c) n).map (List.cons (e,d))

def chosen : Bool → ℕ → Sample
  | _, 0 => []
  | c, n+1 => (!c,(leg c).map target) :: chosen (!c) n

def actual : Bool → ℕ → List Entry
  | _, 0 => []
  | c, n+1 => leg c ++ actual (!c) n

theorem charges (c : Bool) (n : ℕ) :
    Steps cap price (source c) (actual c n) (source (endpoint c n)) ∧
    tally takes (actual c n) = 10*n ∧ tally (physical price) (actual c n) = 9*n ∧
    tally (billed price .control) (actual c n) = n ∧ tally copies (actual c n) = n ∧
    tally promoted (actual c n) = n ∧ tally built (actual c n) = n := by
  induction n generalizing c with
  | zero => exact ⟨.nil _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (!c)
    refine ⟨(returns c (!c)).1.append ha,?_⟩
    have := bill c
    simp only [actual,tally_add]
    omega

theorem selected (ht : 0 < t) (c : Bool) (n : ℕ) :
    0 < series R t c n (chosen c n) := by
  rw [PMF.apply_pos_iff]
  induction n generalizing c with
  | zero => simp [chosen,series]
  | succ n ih =>
    rw [series,PMF.mem_support_bind_iff]
    refine ⟨!c,?_,(PMF.mem_support_bind_iff ..).mpr ⟨_,
      book_pos R t ht _ (returns c (!c)),(PMF.mem_support_map_iff ..).mpr ⟨_,ih (!c),rfl⟩⟩⟩
    rw [← PMF.apply_pos_iff,half]; norm_num

theorem supports {α : Type} (ht : 0 < t) (c : Bool) (n : ℕ) (f : Sample → PMF α)
    (x : α) (h : 0 < f (chosen c n) x) :
    0 < (series R t c n).bind f x :=
  (PMF.apply_pos_iff ..).mpr ((PMF.mem_support_bind_iff ..).mpr
    ⟨_,(PMF.apply_pos_iff ..).mp (selected R t ht c n),(PMF.apply_pos_iff ..).mp h⟩)

theorem renewable :
    ∃ R : Intensity, ∀ t : ℝ≥0, 0 < t → ∀ c : Bool, ∀ n : ℕ,
      0 < series R t c n (chosen c n) ∧
      Steps cap price (source c) (actual c n) (source (endpoint c n)) ∧
      tally promoted (actual c n) = n ∧ tally built (actual c n) = n ∧
      ∀ e, canStage cap price mix (driver e) (source (endpoint c n)) := by
  obtain ⟨r⟩ := finite_clock
  refine ⟨r,?_⟩
  intro t ht c n
  obtain ⟨hu,_,_,_,_,hv,hw⟩ := charges c n
  exact ⟨selected _ _ ht c n,hu,hv,hw,fun e => (initiate _ e).2.2.2.2.2.2⟩

end RenewableSelfRevision.Kinetic.Relight
