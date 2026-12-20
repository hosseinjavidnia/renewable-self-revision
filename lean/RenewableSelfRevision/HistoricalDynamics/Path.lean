import RenewableSelfRevision.HistoricalDynamics.Epoch

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
variable {S : Type*} {edge : S → S → Prop} {p : S → S → ℝ}
  {x y z : S} {ys : List S} {w : ℝ}

/-- The list excludes the start and includes the target. An edge may be
a hold at price zero. The first target ends the route. -/
inductive Route (edge : S → S → Prop) (p : S → S → ℝ) (z : S) :
    S → List S → ℝ → Prop where
  | done : Route edge p z z [] 0
  | step {x y : S} {ys : List S} {w : ℝ} (live : x ≠ z) (go : edge x y)
      (rest : Route edge p z y ys w) : Route edge p z x (y::ys) (p x y + w)

namespace Route
theorem nonneg (r : Route edge p z x ys w)
    (hp : ∀ i j, edge i j → 0 ≤ p i j) : 0 ≤ w := by
  induction r with
  | done => exact le_rfl
  | step _ h _ ih => exact add_nonneg (hp _ _ h) ih

theorem suffix (r : Route edge p z x ys w) (hp : ∀ i j, edge i j → 0 ≤ p i j)
    (h : (x::ys).Nodup) {a : S} (ha : a ∈ x::ys) :
    ∃ t c, Route edge p z a t c ∧ (a::t).Nodup ∧ t.length ≤ ys.length ∧ c ≤ w := by
  induction r with
  | done =>
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨[], 0, .done, h, le_rfl, le_rfl⟩
  | @step i j u b f g r ih =>
    rcases List.mem_cons.mp ha with hj | hj
    · subst a
      exact ⟨_, _, .step f g r, h, le_rfl, le_rfl⟩
    obtain ⟨t,c,rt,ht,hl,hc⟩ := ih h.of_cons hj
    exact ⟨_,_,rt,ht,by simp; omega,hc.trans (le_add_of_nonneg_left (hp _ _ g))⟩

theorem simplify (r : Route edge p z x ys w) (hp : ∀ i j, edge i j → 0 ≤ p i j) :
    ∃ t c, Route edge p z x t c ∧ (x::t).Nodup ∧ t.length ≤ ys.length ∧ c ≤ w := by
  induction r with
  | done => exact ⟨_, _, .done, by simp, le_rfl, le_rfl⟩
  | @step i j u b f g _ ih =>
    obtain ⟨t,c,rt,ht,hl,hc⟩ := ih
    by_cases h : i ∈ j::t
    · obtain ⟨s,d,rs,hs,hm,hd⟩ := rt.suffix hp ht h
      exact ⟨_,_,rs,hs,by simp; omega,by linarith [hp _ _ g]⟩
    · exact ⟨_,_,.step f g rt, List.nodup_cons.mpr ⟨h,ht⟩,by simpa using hl,by linarith⟩

/-- Two adjusted balances through the first match. Add back one mismatch
at the start and charge it on each edge. At an intermediate node these
are pre-operation balances, at the end they are the actual guard. -/
def payable (p : S → S → ℝ) (a b : ℝ) : S → List S → ℝ → ℝ → Prop
  | _, [], e, q => 0 < e ∧ 0 < q
  | i, j::t, e, q => 0 < e ∧ 0 < q ∧ payable p a b j t (e - p i j - a) (q - b)

theorem payable_iff (r : Route edge p z x ys w) (hp : ∀ i j, edge i j → 0 ≤ p i j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e q : ℝ) :
    payable p a b x ys e q ↔ w + ys.length * a < e ∧ ys.length * b < q := by
  induction r generalizing e q with
  | done => simp [payable]
  | @step i j t c _ g rt ih =>
    rw [payable, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, add_mul]
    constructor
    · rintro ⟨_,_,he,hq⟩
      constructor <;> linarith
    · rintro ⟨he,hq⟩
      have h := rt.nonneg hp
      have he' : 0 ≤ (t.length : ℝ)*a := by positivity
      have hq' : 0 ≤ (t.length : ℝ)*b := by positivity
      have hj := hp _ _ g
      refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem frontier (hp : ∀ i j, edge i j → 0 ≤ p i j)
    {μ de dq e q : ℝ} (hm : 0 ≤ μ) (hd : 0 ≤ de) (hq : 0 ≤ dq) (x z : S) (d : ℕ) :
    (∃ t c, Route edge p z x t c ∧ payable p (de+μ) dq x t
      (e - d*(de+μ) + de) (q - d*dq + dq)) ↔
    ∃ t c, Route edge p z x t c ∧ (x::t).Nodup ∧
      c + ((d : ℝ) + t.length - 1)*de + (d + t.length : ℝ)*μ < e ∧
      ((d : ℝ) + t.length - 1)*dq < q := by
  constructor
  · rintro ⟨t,c,rt,h⟩
    rw [rt.payable_iff hp (add_nonneg hd hm) hq] at h
    obtain ⟨u,v,ru,hu,hl,hc⟩ := rt.simplify hp
    have hu' : (u.length : ℝ) ≤ t.length := by exact_mod_cast hl
    have he := mul_le_mul_of_nonneg_right hu' (add_nonneg hd hm)
    have hq' := mul_le_mul_of_nonneg_right hu' hq
    refine ⟨_,_,ru,hu,?_,?_⟩ <;> linarith
  · rintro ⟨t,c,rt,_,h,h'⟩
    refine ⟨_,_,rt,?_⟩
    rw [rt.payable_iff hp (add_nonneg hd hm) hq]
    constructor <;> linarith

theorem matchMustOccur {q : ℕ → ℝ} {dq : ℝ} (hd : 0 < dq) (hq : ∀ n, 0 ≤ q n)
    (c : ℕ → S) (z : S) (mis : ∀ n, c n ≠ z → q (n+1) ≤ q n - dq) :
    ∃ n, c n = z := by
  by_contra! h
  have hh := driftNeeded (a := -dq) (fun n => by linarith [mis n (h n)]) hq
  linarith

theorem insufficient {e : ℕ → ℝ} {μ de g : ℝ} (hd : 0 ≤ de) (hg : 0 ≤ g)
    (hm : g < μ) (op : ∀ n, e (n+1) ≤ e n + g - μ ∨ e (n+1) ≤ e n - de - μ) :
    ∃ n, e n < 0 := by
  by_contra! h
  have hh := driftNeeded (a := g-μ) (fun n => by rcases op n with h|h <;> linarith) h
  linarith

end Route
end RenewableSelfRevision.HistoricalDynamics
