import RenewableSelfRevision.Tenure.Stationary

noncomputable section
namespace RenewableSelfRevision.Tenure
open Matrix Sparse Finset Filter Topology
open scoped Classical
variable {K a c z : ℝ} {n : ℕ}

theorem refill (ha : 0 < a) (h : ℝ) (hh : h ≤ K) :
    0 ≤ (K-h)/a ∧ h+a*((K-h)/a) = K :=
  ⟨div_nonneg (sub_nonneg.mpr hh) ha.le,by rw [mul_div_cancel₀ _ ha.ne']; ring⟩

def ready (z K : ℝ) : List ℝ → ℝ → Prop
  | [],_ => True
  | c::w,h => c ≤ h ∧ ready z K w (min K (h-c+z))

theorem duration (h : K ≥ c) (hd : z < c) (n : ℕ) :
    ready z K (List.replicate n c) K ↔ n ≤ 1+⌊(K-c)/(c-z)⌋₊ := by
  have he (m : ℕ) (s : ℝ) (hs : s ≤ K) :
      ready z K (List.replicate (m+1) c) s ↔ c+(m:ℝ)*(c-z) ≤ s := by
    induction m generalizing s with
    | zero => simp [ready]
    | succ m ih =>
      rw [List.replicate_succ,ready,min_eq_right (by linarith),ih _ (by linarith)]
      push_cast
      exact ⟨fun h => by linarith [h.2],fun h =>
        ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr hd.le)],
          by linarith⟩⟩
  cases n with
  | zero => simp [ready]
  | succ n =>
    rw [he n K le_rfl,add_comm 1,Nat.succ_le_succ_iff,Nat.le_floor_iff
      (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd.le)),le_div_iff₀ (sub_pos.mpr hd)]
    constructor <;> intro t <;> linarith

theorem simultaneous {S : Type*} (w : Finset S) (pay : S → ℕ)
    (hu : ∀ i ∈ w, 1 ≤ pay i) (h : ∑ i ∈ w, pay i ≤ n) : w.card ≤ n := by
  simpa using (sum_le_sum hu).trans h

theorem scarcity (k : ℕ) (a : ℕ → ℕ) (h : ∀ n, a n ≤ k) :
    Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun n => by positivity) (fun n =>
    div_le_div_of_nonneg_right (by exact_mod_cast h n) (Nat.cast_nonneg _))
    (tendsto_const_nhds.div_atTop (a:=(k:ℝ)) tendsto_natCast_atTop_atTop)

end RenewableSelfRevision.Tenure
