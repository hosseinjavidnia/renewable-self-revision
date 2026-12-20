import RenewableSelfRevision.Entry.Bucket
import RenewableSelfRevision.Entry.Upper

/-! Average log mass of chunks. The loss is at most the log of the
number of possible start, end and count signatures. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov
open scoped Topology Classical

theorem share_log {B : Type*} [Fintype B] (u : B → ℝ)
    (hu : ∀ b, 0 ≤ u b) (ht : ∑ b, u b = 1) :
    -log (Fintype.card B) ≤ ∑ b, u b * log (u b) := by
  let k := (Fintype.card B : ℝ)
  obtain ⟨b,_,_⟩ := (sum_pos_iff_of_nonneg fun b _ => hu b).mp (ht.symm ▸ zero_lt_one)
  have hk : 0 < k := Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨b⟩)
  have he (i : B) : u i * (1 - log k) - 1/k ≤ u i * log (u i) := by
    rcases (hu i).eq_or_lt with hz|hp
    · simp [← hz,hk.le]
    have h := log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hk) hp)
    rw [log_div (one_div_pos.mpr hk).ne' hp.ne',one_div,log_inv] at h
    have hh := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',←one_div] at hh
    linarith
  refine le_trans ?_ (sum_le_sum (fun i _ => he i))
  rw [sum_sub_distrib,←sum_mul,ht,one_mul,sum_const,card_univ,nsmul_eq_mul]
  change -log k ≤ 1 - log k - k*(1/k)
  rw [mul_div_cancel₀ _ hk.ne']
  linarith

namespace Graph
variable {S E : Type*} [Fintype E] [Fintype S] (G : Graph S E) (x : E → ℝ)

abbrev Positive (n : ℕ) := {b : Bucket S E n // 0 < G.share x b}

theorem reduce_share (h : G.Flow x) {n : ℕ} (f : Bucket S E n → ℝ) :
    ∑ b : G.Positive x n, G.share x b.val * f b.val = ∑ b, G.share x b * f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 < G.share x b)
    (fun b : Bucket S E n => G.share x b * f b)]
  refine (add_eq_left.mpr ?_).symm
  exact sum_eq_zero fun b _ => by
    have hz := le_antisymm (le_of_not_gt b.property) (G.share_nn x h b.val)
    rw [hz,zero_mul]

theorem positive_total (h : G.Flow x) (n : ℕ) :
    ∑ b : G.Positive x n, G.share x b.val = 1 := by
  simpa only [mul_one,G.share_total x h] using
    G.reduce_share x h (fun _ : Bucket S E n => (1:ℝ))

theorem positive_count (h : G.Flow x) (n : ℕ) (e : E) :
    ∑ b : G.Positive x n, G.share x b.val * bucketCount b.val e = n*x e :=
  (G.reduce_share x h (fun b => bucketCount b e)).trans (G.share_mean x h n e)

theorem average_log (h : G.Flow x) (n : ℕ) :
    n*G.entropy x - log (Fintype.card (Bucket S E n)) ≤
      ∑ b : G.Positive x n, G.share x b.val * log (G.raw x b.val) := by
  rw [G.reduce_share x h (fun b => log (G.raw x b))]
  have hh (b : Bucket S E n) :
      G.share x b * log (G.share x b) +
      G.share x b * (∑ e, bucketCount b e * G.score x e) ≤
      G.share x b * log (G.raw x b) := by
    rcases (G.share_nn x h b).eq_or_lt with hz|hp
    · simp [← hz]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (G.raw_lower x h b hp) hp.le
  refine le_trans ?_ (sum_le_sum fun b _ => hh b)
  rw [sum_add_distrib,sub_eq_neg_add]
  refine add_le_add (share_log _ (G.share_nn x h) (G.share_total x h n)) ?_
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  change _ * (_ + _ - _) ≤ _
  rw [← G.objective_eq x h.simplex.1,objective,mul_sum]
  exact sum_le_sum fun e _ => by rw [←sum_mul,G.share_mean x h n e,mul_assoc]

theorem bucket_loss [Nonempty S] :
    Tendsto (fun n : ℕ => log (Fintype.card (Bucket S E n)) / n) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log (Fintype.card S))
  have hh := ht.add (ht.add (poly_log (Fintype.card E)))
  simp only [add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Bucket,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    add_div,add_div]

end Graph
end RenewableSelfRevision.Entry
