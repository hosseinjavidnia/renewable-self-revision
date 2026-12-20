import RenewableSelfRevision.Markov.Surplus
import RenewableSelfRevision.Coefficient.Reflection

/-!
For a real-valued reserve, positive amounts are withdrawals. A negative
amount is an offered receipt. The lower limit is a hard failure, and
receipts clip at capacity. The same states pass across every cut.
-/
noncomputable section
namespace RenewableSelfRevision.Reserve
open Finset

def run (x : ℝ) : List ℝ → ℝ
  | [] => x
  | a::w => run (max 0 (x+a)) w

def funded (B s : ℝ) : List ℝ → Prop
  | [] => 0 ≤ s ∧ s ≤ B
  | a::w => 0 ≤ s ∧ s ≤ B ∧ a ≤ s ∧ funded B (min B (s-a)) w

def safe (B x : ℝ) (w : List ℝ) : Prop :=
  ∀ u v, w = u++v → run x u ≤ B

theorem joined (x : ℝ) (u v : List ℝ) :
    run x (u++v) = run (run x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,run,run,ih]

theorem paid_join (B s : ℝ) (u v : List ℝ) :
    funded B s (u++v) ↔ funded B s u ∧ funded B (B-run (B-s) u) v := by
  have starts (t : ℝ) (h : funded B t v) : 0 ≤ t ∧ t ≤ B := by
    cases v with
    | nil => exact h
    | cons => exact ⟨h.1,h.2.1⟩
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append,funded,run,sub_sub_cancel]
    exact ⟨fun h => ⟨starts s h,h⟩,And.right⟩
  | cons a u ih =>
    rw [List.cons_append,funded]
    conv_rhs => lhs; rw [funded]
    simp only [ih,run,
      show B-min B (s-a) = max 0 (B-s+a) by
        rcases le_total B (s-a) with h|h
        · rw [min_eq_left h,max_eq_left (by linarith)]; ring
        · rw [min_eq_right h,max_eq_right (by linarith)]; ring]
    simp only [and_assoc]

theorem safe_cons (B x a : ℝ) (v : List ℝ) :
    safe B x (a::v) ↔ x ≤ B ∧ safe B (max 0 (x+a)) v := by
  constructor
  · intro h
    exact ⟨h [] _ rfl,fun u t e => h (a::u) t (by simp only [List.cons_append,e])⟩
  · rintro ⟨h,h'⟩ (_|⟨c,w⟩) t e
    · exact h
    · simp only [List.cons_append,List.cons.injEq] at e
      rw [← e.1]
      exact h' w t e.2

theorem funded_iff {B x : ℝ} (hx : 0 ≤ x) (w : List ℝ) :
    funded B (B-x) w ↔ safe B x w := by
  induction w generalizing x with
  | nil =>
    simp only [funded,safe,List.nil_eq_append_iff]
    constructor
    · rintro ⟨h,_⟩ u _ ⟨rfl,_⟩
      exact sub_nonneg.mp h
    · intro h
      exact ⟨sub_nonneg.mpr (h [] [] ⟨rfl,rfl⟩), sub_le_self _ hx⟩
  | cons a w ih =>
    have e : min B (B-x-a) = B-max 0 (x+a) := by
      rcases le_total 0 (x+a) with e|e
      · rw [max_eq_right e,min_eq_right (by linarith)]; ring
      · rw [max_eq_left e,min_eq_left (by linarith)]; ring
    rw [funded,e,ih (le_max_left ..),safe_cons]
    refine ⟨fun h => ⟨sub_nonneg.mp h.1,h.2.2.2⟩,?_⟩
    rintro ⟨h,hs⟩
    have hu : max 0 (x+a) ≤ B := hs [] _ rfl
    exact ⟨sub_nonneg.mpr h,sub_le_self _ hx,by linarith [le_max_right (0:ℝ) (x+a)],hs⟩

theorem run_le {x : ℝ} (hx : 0 ≤ x) (w : List ℝ) (C : ℝ) :
    run x w ≤ C ↔ x + w.sum ≤ C ∧ ∀ u v, w = u++v → v.sum ≤ C := by
  induction w generalizing x with
  | nil =>
    simp only [run,List.sum_nil,add_zero,List.nil_eq_append_iff]
    exact ⟨fun h => ⟨h,fun _ _ e => e.2.symm ▸ (show ([] : List ℝ).sum ≤ C from hx.trans h)⟩,
      And.left⟩
  | cons a w ih =>
    rw [run,ih (le_max_left ..),← max_add_add_right,zero_add,max_le_iff,List.sum_cons,← add_assoc]
    constructor
    · rintro ⟨⟨hu,hv⟩,hw⟩
      refine ⟨hv,?_⟩
      rintro (_|⟨c,k⟩) v e
      · rw [List.nil_append] at e
        rw [← e,List.sum_cons]
        linarith
      · simp only [List.cons_append,List.cons.injEq] at e
        exact hw k v e.2
    · rintro ⟨h,h'⟩
      exact ⟨⟨h' [a] w rfl,h⟩,fun u v e => h' (a::u) v (by simp only [List.cons_append,e])⟩

theorem end_nonneg {x : ℝ} (hx : 0 ≤ x) (w : List ℝ) : 0 ≤ run x w := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (le_max_left ..)

def prefixes (w : List ℝ) : Set ℝ := {s | ∃ u v, w = u++v ∧ u.sum = s}

theorem bounded (w : List ℝ) : BddBelow (prefixes w) := by
  have h := ((run_le (x := 0) le_rfl w (run 0 w)).mp le_rfl).2
  refine ⟨w.sum - run 0 w,?_⟩
  rintro _ ⟨u,v,e,rfl⟩
  have he := h u v e
  have eq : w.sum = u.sum + v.sum := by rw [e,List.sum_append]
  linarith

theorem exact_reflection {x : ℝ} (hx : 0 ≤ x) (w : List ℝ) :
    run x w = Coefficient.reflected x w.sum (prefixes w) := by
  apply eq_of_forall_ge_iff
  intro c
  rw [run_le hx,Coefficient.reflected_le_iff (bounded w)]
  apply and_congr_right
  intro _
  constructor
  · rintro h _ ⟨u,v,e,rfl⟩
    rw [e,List.sum_append,add_sub_cancel_left]
    exact h u v e
  · intro h u v e
    have he := h u.sum ⟨u,v,e,rfl⟩
    rwa [e,List.sum_append,add_sub_cancel_left] at he

end RenewableSelfRevision.Reserve
