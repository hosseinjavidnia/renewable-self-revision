import RenewableSelfRevision.Entry.Sampling

/-! A bucket consists of the words of one length with the same start,
end and counts that have positive weight under the proposed flow. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*} [Fintype E] (G : Graph S E) (x : E → ℝ)

abbrev Bucket (S E : Type*) (n : ℕ) := S × S × (E → Fin (n+1))

variable {n : ℕ}
def bucketCount (b : Bucket S E n) (e : E) := ((b.2.2 e).val : ℝ)
def tag (n : ℕ) (i : S) (w : List E) := (G.last i w, code n w)

def fiber (b : Bucket S E n) :=
  (histories E n).filter (fun w => G.tag n b.1 w = b.2 ∧ 0 < G.portion x b.1 w)

def share (b : Bucket S E n) := ∑ w ∈ G.fiber x b, G.portion x b.1 w
def raw (b : Bucket S E n) := ∑ w ∈ G.fiber x b, product G.p w

theorem mem_fiber (h : G.Flow x) (b : Bucket S E n) (w : List E)
    (hw : w ∈ G.fiber x b) :
    w.length = n ∧ G.walk b.1 b.2.1 w ∧ count w = bucketCount b ∧
      0 < G.out x b.1 ∧ ∀ e ∈ w, 0 < x e := by
  obtain ⟨hl,ht,hp⟩ := mem_filter.mp hw
  obtain ⟨ho,hv,he⟩ := (G.portion_pos x h b.1 w).mp hp
  have hn := (mem_histories ..).mp hl
  refine ⟨hn,⟨hv,congrArg Prod.fst ht⟩,?_,ho,he⟩
  have hh : code n w = b.2.2 := congrArg Prod.snd ht
  funext e
  rw [count,bucketCount,←hh,code_val hn]

theorem share_nn (h : G.Flow x) (b : Bucket S E n) : 0 ≤ G.share x b :=
  sum_nonneg fun w _ => G.portion_nn x h _ w

theorem active (b : Bucket S E n) : 0 < G.share x b ↔ (G.fiber x b).Nonempty :=
  ⟨fun hp => nonempty_of_ne_empty (fun he => by simp [share,he] at hp),
    fun he => sum_pos (fun w hw => (mem_filter.mp hw).2.2) he⟩

variable [Fintype S]

theorem reindex (h : G.Flow x) (f : Bucket S E n → ℝ) :
    ∑ b, G.share x b * f b =
      ∑ i, ∑ w ∈ histories E n, G.portion x i w * f (i,G.tag n i w) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_fiberwise _ (G.tag n i)]
  refine sum_congr rfl fun b _ => ?_
  rw [share,sum_mul,fiber,sum_filter,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases ht : G.tag n i w = b
  · rcases (G.portion_nn x h i w).eq_or_lt with hz|hh
    · simp [←hz]
    · simp [ht,hh]
  · simp [ht]

theorem share_total (h : G.Flow x) (n : ℕ) : ∑ b : Bucket S E n, G.share x b = 1 := by
  have he := G.reindex x h (fun _ : Bucket S E n => (1:ℝ))
  have hh := G.average_one x h n
  simp only [average,mul_one] at he hh
  exact he.trans hh

theorem share_mean (h : G.Flow x) (n : ℕ) (e : E) :
    ∑ b : Bucket S E n, G.share x b * bucketCount b e = n*x e := by
  rw [G.reindex x h (fun b : Bucket S E n => bucketCount b e),← G.average_count x h n e]
  refine sum_congr rfl fun i _ => sum_congr rfl fun w hw => ?_
  simp only [bucketCount,tag,code_val ((mem_histories ..).mp hw),count]

theorem word_unit (h : G.Flow x) (b : Bucket S E n) (w : List E)
    (hw : w ∈ G.fiber x b) :
    G.portion x b.1 w * exp (∑ e, bucketCount b e * G.score x e) ≤ product G.p w := by
  obtain ⟨_,hv,he,_,hh⟩ := G.mem_fiber x h b w hw
  have hp := (product_pos_iff _ (G.prob_nn x h.simplex.1) w).mpr
    (fun e he => (G.prob_pos _ h.simplex.1 e).mpr (hh e he))
  have ho : G.out x b.1 ≤ 1 := (single_le_sum
    (fun i _ => G.out_nn x h.simplex.1 i) (mem_univ b.1)).trans_eq (G.out_total x h.simplex)
  rw [portion,draw,if_pos hv.1,←he,←G.log_ratio x h.simplex.1 w hh,
    exp_sub,exp_log (G.product_pos w),exp_log hp,mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact mul_le_of_le_one_left (G.product_pos w).le ho

theorem raw_lower (h : G.Flow x) (b : Bucket S E n) (hb : 0 < G.share x b) :
    log (G.share x b) + (∑ e, bucketCount b e * G.score x e) ≤ log (G.raw x b) := by
  have hh : G.share x b * exp (∑ e, bucketCount b e * G.score x e) ≤ G.raw x b := by
    rw [share,sum_mul]
    exact sum_le_sum fun w hw => G.word_unit x h b w hw
  have he := log_le_log (mul_pos hb (exp_pos _)) hh
  rwa [log_mul hb.ne' (exp_pos _).ne',log_exp] at he

end RenewableSelfRevision.Entry.Graph
