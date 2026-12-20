import RenewableSelfRevision.Supply.Rotation

noncomputable section
namespace RenewableSelfRevision.Supply.Rotation
open Finset Filter Topology
open scoped Classical
variable {S : Type} (R : Rotation S) {B s b : ℝ} {i : S}

def ready : ℕ → S → ℝ → ℝ → Prop
  | 0,_,B,s => 0 ≤ s ∧ s ≤ B
  | n+1,i,B,s => Reserve.funded B s (R.charges i) ∧
      ready n (R.next i) B (Transport.remaining B s (R.charges i))

def forever (B : ℝ) :=
  (∀ i n, R.ready n i B B) ∧
    ∀ i b, R.birth i = some b → ∀ n, R.ready n i B (min B b)

theorem required (n : ℕ) (h : R.ready (n+1) i B s) : R.request i n ≤ s := by
  induction n generalizing i s with
  | zero =>
    simp only [request,net,Function.iterate_zero_apply,zero_add]
    exact Finset.sup'_le _ _ (fun j _ => Transport.funded_prefix h.1 j.val)
  | succ n ih =>
    have hh := (ih h.2).trans (Transport.remaining_le (Transport.funded_bounds h.1).2 _)
    rw [request,net,Function.iterate_succ_apply]
    unfold request at hh
    unfold debit
    linarith

variable [Fintype S]
theorem necessary (h : R.forever B) : R.rotations ∧ R.loads := by
  constructor
  · intro j k _ _ hk
    by_contra! hh
    obtain ⟨n,hn⟩ := exists_nat_gt (B / R.net j k)
    have hu := R.required (n*k) (h.1 j _)
    rw [request,net_period _ _ hk] at hu
    exact ((div_lt_iff₀ hh).mp hn).not_ge ((le_add_of_nonneg_right
      (R.guard_nn _)).trans hu)
  intro j c hc
  exact Finset.sup'_le _ _ (fun k _ => (R.required k.val (h.2 _ _ hc _)).trans (min_le_right ..))

theorem sufficient (hr : R.rotations) (hB : ∀ i, R.reserve i + R.sizes i ≤ B)
    (hi : R.reserve i ≤ s) (hs : s ≤ B) (n : ℕ) : R.ready n i B s := by
  induction n generalizing i s with
  | zero => exact ⟨((R.guard_nn i).trans (R.start i)).trans hi,hs⟩
  | succ n ih =>
    have hb (m) := (R.bounded i m).2
    exact ⟨Transport.funded_of_guard hs hi (hB i) _ hb
      (fun m => (R.bounded i m).1.trans (R.start i)),
      ih ((R.pass hr i).trans (Transport.suffix_lower hs hi (hB i) _ hb))
        (Transport.remaining_cap hs _)⟩

theorem finite_test :
    (∃ B : ℝ, 0 ≤ B ∧ R.forever B) ↔ R.rotations ∧ R.loads := by
  constructor
  · rintro ⟨_,_,h⟩
    exact R.necessary h
  rintro ⟨hr,hl⟩
  obtain ⟨B,hB,hu⟩ := Sparse.finite_bound (fun i => R.reserve i+R.sizes i)
  have he (i) := (le_add_of_nonneg_right (R.sizes_nn i)).trans (hu i)
  exact ⟨B,hB.le,fun i => R.sufficient hr hu (he i) le_rfl,
    fun i c hc => R.sufficient hr hu (le_min (he i) (hl i c hc)) (min_le_left ..)⟩

end RenewableSelfRevision.Supply.Rotation
