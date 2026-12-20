import RenewableSelfRevision.Placement.Ordered

/-! The installed inlet is a counterfactual test only. Physical service
and the actual change count are evaluated on the same pair of words
in both placements. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Line Finset Filter Real Topology
open scoped Classical
abbrev History := Word × Word

/-- false selects line one. true selects line two. -/
def needs (m : ℕ) (d : Bool) : ℕ × ℕ := if d then (0,m) else (m,0)
def widths (B m : ℕ) (d : Bool) : ℕ × ℕ :=
  (B - (needs m d).1,B - (needs m d).2)

def ready (B m : ℕ) (d : Bool) (x : History) :=
  assess B (needs m d).1 B x.1 ∧ assess B (needs m d).2 B x.2

def present (B : ℕ) (x : History) := assess B 0 B x.1 ∧ assess B 0 B x.2
def count (x : History) := switches false x.1

theorem same_bill (m : ℕ) (d : Bool) : (needs m d).1 + (needs m d).2 = m := by
  cases d <;> simp [needs]

theorem exchange (B m : ℕ) (x : History) : ready B m false x ↔ ready B m true x.swap := by
  simp [ready,needs,and_comm]

theorem untested (B : ℕ) (d : Bool) (x : History) :
    ready B 0 d x ↔ present B x := by cases d <;> rfl

theorem assessed {B m : ℕ} (hm : m ≤ B) (d : Bool) (x : History) :
    ready B m d x ↔ survives (widths B m d).1 full x.1 ∧ survives (widths B m d).2 full x.2 := by
  have hh := same_bill m d
  have h1 : (needs m d).1 ≤ B := by omega
  have h2 : (needs m d).2 ≤ B := by omega
  rw [ready,probed h1 le_rfl,probed h2 le_rfl,Nat.sub_self]
  rfl

def offered (n : ℕ) := words n ×ˢ words n
def observed (B m : ℕ) (d : Bool) (n : ℕ) := (offered n).filter (ready B m d)
def joint (B m : ℕ) (d : Bool) (ε : ℝ) (n : ℕ) :=
  (observed B m d n).filter (fun x => |(count x : ℝ) - n/2| ≤ n*ε)

def probability (W : Finset History) (n : ℕ) := (W.card:ℝ) / (offered n).card
def pReady (B m : ℕ) (d : Bool) (n : ℕ) := probability (observed B m d n) n
def pJoint (B m : ℕ) (d : Bool) (ε : ℝ) (n : ℕ) := probability (joint B m d ε n) n

theorem offered_card (n : ℕ) : (offered n).card = 4^n := by
  rw [offered,card_product,words_card,← mul_pow]
  rfl

theorem product (s t : Finset Word) (n : ℕ) :
    probability (s ×ˢ t) n = mass s n * mass t n := by
  rw [probability,mass,mass,offered,card_product,card_product,words_card,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_div_comm]

theorem observation {B m : ℕ} (hm : m ≤ B) (d : Bool) (n : ℕ) :
    observed B m d n = live (widths B m d).1 full n ×ˢ live (widths B m d).2 full n := by
  ext x
  simp only [observed,offered,mem_filter,mem_product,word_mem,assessed hm,live_mem]
  tauto

theorem identical {B m : ℕ} (hm : m ≤ B) (n : ℕ) :
    pReady B m false n = pReady B m true n := by
  simp only [pReady,observation hm,product]
  exact mul_comm _ _

theorem activity {B m : ℕ} (hm : m ≤ B) (d : Bool) (ε : ℝ) (n : ℕ) :
    joint B m d ε n = events (widths B m d).1 (2*ε) n ×ˢ live (widths B m d).2 full n := by
  rw [joint,observation hm]
  ext x
  simp only [events,band,mem_product,mem_filter,count,counted]
  by_cases h : x.1 ∈ live (widths B m d).1 full n
  · have he := ((live_mem ..).mp h).1
    have hh : |(changes x.1:ℝ)-n/2| ≤ n*ε ↔ |(use x.1:ℝ)| ≤ n*(2*ε) := by
      rw [use,he,abs_le,abs_le]
      push_cast
      constructor <;> intro H <;> constructor <;> linarith
    rw [hh]
    tauto
  tauto

def r (b : ℕ) := factorB b
def d (b : ℕ) := factorA b

theorem readiness {B m : ℕ} (hm : m ≤ B) (j : Bool) :
    (∀ n, 0 < pReady B m j n) ∧ Tendsto (logRate (pReady B m j)) atTop
      (𝓝 (log (r (B-m) * r B))) := by
  have he (n : ℕ) : pReady B m j n =
      mass (live (B-m) full n) n * mass (live B full n) n := by
    cases j
    · rw [pReady,observation hm,product]; rfl
    rw [← identical hm,pReady,observation hm,product]; rfl
  refine ⟨fun n => by rw [he]; exact mul_pos ((live_rate _).1 n) ((live_rate _).1 n),?_⟩
  unfold r
  rw [log_mul (factorB_pos _).ne' (factorB_pos _).ne']
  refine ((live_rate (B-m)).2.add (live_rate B).2).congr fun n => ?_
  rw [logRate,he,log_mul ((live_rate _).1 _).ne' ((live_rate _).1 _).ne',add_div]
  rfl

theorem intersection {B m : ℕ} (hm : m ≤ B) (j : Bool) (hp : 0 < (widths B m j).1) :
    Ordered (pJoint B m j) (d (widths B m j).1 * r (widths B m j).2) := by
  have he : pJoint B m j = fun ε n =>
      mass (events (widths B m j).1 (2*ε) n) n * mass (live (widths B m j).2 full n) n := by
    funext ε n
    rw [pJoint,activity hm,product]
  rw [he]
  exact (((Line.limit hp).scale (by norm_num : (0:ℝ) < 2)).mul (live_limit _)).ordered

theorem finite {B m : ℕ} (hm : m < B) :
    Ordered (pJoint B m false) (d (B-m)*r B) ∧ Ordered (pJoint B m true) (d B*r (B-m)) :=
  ⟨intersection hm.le false (Nat.sub_pos_of_lt hm),intersection hm.le true
    (Nat.zero_le m |>.trans_lt hm)⟩


theorem no_debit {w : Word} (h : survives 0 full w) : changes w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · simpa [changes] using ih h.2
    have hh := h.2
    cases w <;> simp [survives,full,Valid,step] at hh

theorem zero_width {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : ε < 1/2) (B : ℕ) :
    pJoint B B false ε n = 0 ∧ d 0 = 0 := by
  have hz : joint B B false ε n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨hh,hj⟩ := mem_filter.mp h
    rw [observation (le_refl B) false] at hh
    have hx := ((live_mem ..).mp (mem_product.mp hh).1).2
    change survives (B-B) full x.1 at hx
    rw [Nat.sub_self] at hx
    rw [count,counted,no_debit hx,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg
      (by positivity)] at hj
    nlinarith [mul_lt_mul_of_pos_left he (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  simp [pJoint,hz,probability,d,factorA,u,cos_pi_div_two]

theorem exact (B : ℕ) :
    r B = cos (π/(2*B+3)) ∧ d B = cos (π/(B+2)) := ⟨rfl,rfl⟩

end RenewableSelfRevision.Placement
