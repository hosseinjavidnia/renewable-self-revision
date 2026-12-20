import RenewableSelfRevision.Heat.Events

/-! Payment on the grid is trapped between a test at the exact
continuous width and one enlarged by at most two mesh steps. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Markov Markov.Law RobinPass Reserve Coefficient Set
variable {N : ℕ} {σ w τ x : ℝ} {v : List Bool}

theorem cap_safe (hs : 0 < σ) (hw : 0 < w) (hN : 0 < N) (ht : 0 ≤ τ) (hx : 0 ≤ x)
    (hv : v.length = horizon τ (clock σ w N))
    (h : Q.scaledPath Y () τ (clock σ w N) v ∈ cap (σ • X) τ x w) :
    safe N (site x w N) (v.map (Y ())) := by
  let B := clock σ w N
  have hp : 0 < B := by unfold B clock; positivity
  have he : (v.length:ℝ) ≤ B^2*τ := by rw [hv]; exact Nat.floor_le (by positivity)
  have he' : w/N*(N:ℝ) = w := div_mul_cancel₀ _ (by positivity)
  have hp' : 0 < w/N := by positivity
  rw [signs]
  constructor
  · intro n hn
    obtain ⟨t,htt⟩ := at_cut (t:=(⟨τ,ht,le_rfl⟩ : Time τ)) hp hn he
    have hu := ((reflected_le_iff (Wiener.prefix_bounded _ t.val ())).mp (h t.val)).1
    change x + trace σ w N v t.val ≤ w at hu
    rw [trace_cut v hs hw hN t.val htt] at hu
    apply le_of_mul_le_mul_left _ hp'
    rw [mul_add,he']
    exact (add_le_add_right (site_bounds hx hw hN).1 _).trans hu
  · intro m n hm hn
    obtain ⟨t,htt⟩ := at_cut (t:=(⟨τ,ht,le_rfl⟩ : Time τ)) hp hn he
    obtain ⟨s,hss⟩ := at_cut (t:=t.val) hp hm htt.ge
    have hu := ((reflected_le_iff (Wiener.prefix_bounded _ t.val ())).mp
      (h t.val)).2 _ ⟨s,rfl⟩
    change trace σ w N v t.val - trace σ w N v s.val ≤ w at hu
    rw [trace_cut v hs hw hN t.val htt,trace_cut v hs hw hN s.val hss] at hu
    apply le_of_mul_le_mul_left _ hp'
    rwa [mul_sub,he']

theorem safe_cap (hs : 0 < σ) (hw : 0 < w) (hN : 0 < N) (hx : 0 ≤ x)
    (hv : v.length = horizon τ (clock σ w N))
    (h : safe N (site x w N) (v.map (Y ()))) :
    Q.scaledPath Y () τ (clock σ w N) v ∈ cap (σ • X) τ x (w + 2*(w/N)) := by
  have he : w/N*(N:ℝ) = w := div_mul_cancel₀ _ (by positivity)
  obtain ⟨ha,hb⟩ := (signs ..).mp h
  intro t
  have ht : index σ w N t ≤ v.length := by
    rw [hv]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg _))
  have hr := (abs_le.mp (trace_floor v hs hw hN t)).2
  apply (reflected_le_iff (Wiener.prefix_bounded _ t ())).mpr
  constructor
  · have hh := mul_le_mul_of_nonneg_left (ha _ ht) (by positivity : 0 ≤ w/N)
    rw [he,mul_add] at hh
    change x + trace σ w N v t ≤ _
    linarith [(site_bounds hx hw hN).2]
  · rintro _ ⟨s,rfl⟩
    have hm : index σ w N s.val ≤ index σ w N t :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left s.property (sq_nonneg _))
    have hh := mul_le_mul_of_nonneg_left (hb _ _ hm ht) (by positivity : 0 ≤ w/N)
    rw [he,mul_sub] at hh
    change trace σ w N v t - trace σ w N v s.val ≤ _
    linarith [(abs_le.mp (trace_floor v hs hw hN s.val)).1]

end RenewableSelfRevision.Heat
