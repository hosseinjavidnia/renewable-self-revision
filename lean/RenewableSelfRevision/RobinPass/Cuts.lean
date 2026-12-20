import RenewableSelfRevision.RobinPass.Walk
import RenewableSelfRevision.Service.Ceiling
import RenewableSelfRevision.Markov.Clock

/-! No endpoint test is silently dropped. The accepted word bounds
every increase between two cuts and conversely. Interpolation gives
a closed test with a vanishing margin. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Markov Markov.Law Reserve Coefficient Service Upper

def X : ℝ →L[ℝ] (Unit → ℝ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

def L := Q.driver () Y

def price (b : ℝ) : ℝ →L[ℝ] ℝ := b • ContinuousLinearMap.id ℝ ℝ

variable {N T : ℝ} {w : List Bool}

theorem prefix_sum (w : List Bool) (n : ℕ) :
    Q.partialSum Y () w n = ((w.map (Y ())).take n).sum := by
  rw [partialSum,sum_eq,List.map_take]

theorem safe_iff (N : ℝ) (w : List Bool) :
    safe N 0 (w.map (Y ())) ↔
      ∀ m n : ℕ, m ≤ n → n ≤ w.length →
        Q.partialSum Y () w n - Q.partialSum Y () w m ≤ N := by
  let z := w.map (Y ())
  simp only [prefix_sum]
  constructor
  · intro h m n hmn _
    have ht := h (z.take n) (z.drop n) (List.take_append_drop ..).symm
    have hz : z.take n = z.take m ++ (z.take n).drop m := by
      simpa only [List.take_take,min_eq_left hmn] using
        (List.take_append_drop m (z.take n)).symm
    have e := ((run_le le_rfl _ _).mp ht).2 _ _ hz
    change (z.take n).sum - (z.take m).sum ≤ N
    conv_lhs => lhs; rw [hz,List.sum_append]
    linarith
  · intro h u v he
    have hl : u.length ≤ w.length := by simpa using
      (show u.length ≤ (w.map (Y ())).length by rw [he,List.length_append]; omega)
    rw [run_le le_rfl]
    constructor
    · have h' := h 0 u.length (Nat.zero_le _) hl
      simpa [he] using h'
    · intro a b hab
      have ha : a.length ≤ u.length := by rw [hab,List.length_append]; omega
      have h' := h a.length u.length ha hl
      rw [he,List.take_left,hab,List.append_assoc,List.take_left,List.sum_append] at h'
      linarith

theorem continuous_safe (ht : 0 ≤ T) (hN : 0 < N) (hw : w.length = horizon T N)
    (h : Q.scaledPath Y () T N w ∈ strictEvent X T) : safe N 0 (w.map (Y ())) := by
  obtain ⟨b,hb,h⟩ := h
  apply (safe_iff N w).mpr
  intro m n hm hn
  have he : (w.length : ℝ) ≤ N^2*T := by rw [hw]; exact Nat.floor_le (by positivity)
  obtain ⟨t,htt⟩ := at_cut (t:=(⟨T,ht,le_rfl⟩ : Time T)) hN hn he
  obtain ⟨s,hss⟩ := at_cut (t:=t.val) hN hm htt.ge
  have hx := ((reflected_le_iff (Wiener.prefix_bounded _ t.val ())).mp
    (h t.val ())).2 _ ⟨s,rfl⟩
  change N⁻¹ * Q.line Y () w (N^2*(t.val:ℝ)) -
      N⁻¹ * Q.line Y () w (N^2*(s.val:ℝ)) ≤ b at hx
  rw [htt,hss,line_at_nat,line_at_nat,← mul_sub] at hx
  simpa using (inv_mul_le_iff₀ hN).mp (hx.trans hb.le)

theorem step_bound (i : Unit) (a : Bool) : ‖Y i a‖ ≤ 1 := by cases a <;> simp [Y]

theorem increment_upper (hN : 0 < N) (hw : w.length = horizon T N)
    (h : safe N 0 (w.map (Y ()))) (t : Time T) (s : Set.Iic t) :
    Q.scaledPath Y () T N w t - Q.scaledPath Y () T N w s.val ≤ 1 + 2/N := by
  have hs : 0 ≤ N^2*(s.val:ℝ) := mul_nonneg (sq_nonneg _) s.val.property.1
  have hst : N^2*(s.val:ℝ) ≤ N^2*(t:ℝ) :=
    mul_le_mul_of_nonneg_left s.property (sq_nonneg _)
  have he := (safe_iff N w).mp h _ _ (Nat.floor_mono hst)
    (by rw [hw]; exact Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg _)))
  have ht := (abs_le.mp (Q.line_floor step_bound zero_le_one () w (hs.trans hst))).2
  have hu := (abs_le.mp (Q.line_floor step_bound zero_le_one () w hs)).1
  change N⁻¹ * Q.line Y () w (N^2*(t:ℝ)) - N⁻¹ * Q.line Y () w (N^2*(s.val:ℝ)) ≤ _
  rw [← mul_sub,inv_mul_le_iff₀ hN,mul_add,mul_one,mul_div_cancel₀ _ hN.ne']
  linarith

theorem safe_relaxed (ht : 0 ≤ T) (hN : 0 < N) (hw : w.length = horizon T N)
    (h : safe N 0 (w.map (Y ()))) :
    (2/N,Q.scaledPath Y () T N w) ∈ relaxed T (box Unit) X := by
  have hg := box_geometry (κ:=Unit)
  apply relaxed_of_margin X hg.down hg.nn (by positivity)
  intro t
  refine ⟨_,hg.box,fun _ => (reflected_le_iff (Wiener.prefix_bounded _ t _)).mpr ⟨?_,?_⟩⟩
  · have he := increment_upper hN hw h t ⟨⟨0,le_rfl,ht⟩,t.property.1⟩
    change Q.scaledPath Y () T N w t - Q.scaledPath Y () T N w ⟨0,le_rfl,ht⟩ ≤ _ at he
    rw [Q.scaledPath_zero Y () ht,sub_zero] at he
    exact (zero_add _).trans_le he
  · rintro _ ⟨s,rfl⟩
    exact increment_upper hN hw h t s

end RenewableSelfRevision.RobinPass
