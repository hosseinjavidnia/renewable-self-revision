import RenewableSelfRevision.Markov.Channels

/-! None of the finite bounds on a reserve channel need to be additional
hypotheses. In particular no restriction on the magnitudes of individual
payments is required beyond a fixed finite collection of finite lists. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient
open Finset
variable {S A κ E : Type*} [Fintype S] [Fintype A] [Fintype κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Law S A) (o : S) (Y : S → A → E)
    (L : κ → S → A → List ℝ) (ℓ : κ → E →L[ℝ] ℝ)

theorem absolute_list_bound (w : List ℝ) (n : ℕ) :
    |(w.take n).sum| ≤ (w.map (fun x => |x|)).sum := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.sum_cons]
    cases n with
    | zero =>
      simp only [List.take_zero,List.sum_nil,abs_zero]
      exact add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (ih 0))
    | succ n =>
      rw [List.take_succ_cons,List.sum_cons]
      exact (abs_add_le ..).trans (add_le_add_right (ih n) _ |>.trans_eq (add_comm ..) |>.trans'
        (add_comm ..).le)

structure Bounds (K : ℝ) : Prop where
  pos : 0 < K
  line : ∀ i a, ‖Q.correct o Y i a‖ ≤ K
  read : ∀ j, ‖ℓ j‖ ≤ K
  pot : ∀ j i, |Q.potential o Y (ℓ j) i| ≤ K
  paid : ∀ j, boundedLists (L j) K

theorem finite_channels : ∃ K : ℝ, Q.Bounds o Y L ℓ K := by
  obtain ⟨a,ha,ha'⟩ := finite_bound (fun p : S × A => ‖Q.correct o Y p.1 p.2‖)
  obtain ⟨b,hb,hb'⟩ := finite_bound (fun j => ‖ℓ j‖)
  obtain ⟨c,hc,hc'⟩ := finite_bound (fun p : κ × S => Q.potential o Y (ℓ p.1) p.2)
  obtain ⟨d,hd,hd'⟩ := finite_bound (fun p : κ × S × A =>
    ((L p.1 p.2.1 p.2.2).map (fun x => |x|)).sum)
  refine ⟨a+b+c+d,by positivity,?_,?_,?_,?_⟩
  · intro i e
    exact ((le_abs_self _).trans (ha' (i,e))).trans (by linarith)
  · intro j
    exact ((le_abs_self _).trans (hb' j)).trans (by linarith)
  · intro j i
    exact (hc' (j,i)).trans (by linarith)
  · intro j i e n
    exact ((absolute_list_bound _ _).trans ((le_abs_self _).trans
      (hd' (j,i,e)))).trans (by linarith)

omit [Fintype κ] in
theorem tracks_all {K B : ℝ} (hk : Q.Bounds o Y L ℓ K) (hB : 0 < B)
    (he : ∀ j i a, net (L j) i a = ℓ j (Y i a)) (i : S) (w : List A) (T : ℝ) (j : κ) :
    Q.tracks (net (L j)) i w B (K*K+2*K)
      (fun t => ℓ j (Q.scaledPath (Q.correct o Y) i T B w t)) := by
  intro t
  exact (Q.tracks_scaled o Y (ℓ j) (he j) hk.pos.le hk.line (hk.pot j) i w T hB t).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (hk.read j) hk.pos.le) _ |>.trans_eq
       (add_comm ..) |>.trans' (add_comm ..).le)

end RenewableSelfRevision.Markov.Law
