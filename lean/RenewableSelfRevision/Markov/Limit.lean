import RenewableSelfRevision.Markov.ManySteps

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Topology
open scoped InnerProductSpace

variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)
    (X : S → A → ℝ)

omit [Fintype S] in
theorem iterate_step (t : ℝ) (n : ℕ) {f g : S → ℂ} {e : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ e)
    (i : S) : ‖(Q.twist X t)^[n] f i - (Q.twist X t)^[n] g i‖ ≤ e := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Q.twist_contraction X t ih i

omit [Fintype S] in
theorem iterate_constant (t : ℝ) (n : ℕ) (z : ℂ) (i : S) :
    (Q.twist X t)^[n] (fun _ => z) i = z * (Q.twist X t)^[n] (fun _ => 1) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← twist_linear]
    exact congrArg (fun f => Q.twist X t f i) (funext ih)

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {n : ι → ℕ} {T : ℝ}

omit [Fintype S] [Fintype A] in
theorem gaussian_limit (v : ℝ) (h : Tendsto (fun j => (n j:ℝ)*(t j)^2) l (𝓝 T)) :
    Tendsto (fun j => decay (t j) v ^ (n j)) l (𝓝 (Real.exp (T * (-v/2)):ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (h.mul_const (-v/2)).rexp).congr fun j => ?_
  simp only [Function.comp_apply,decay_eq,← Complex.ofReal_pow,← Real.exp_nat_mul,mul_assoc]

theorem single_limit (zero : ∀ i, ∑ a, Q.p i a * X i a = 0)
    (ht : Tendsto t l (𝓝[>] 0)) (h : Tendsto (fun j => (n j:ℝ)*(t j)^2) l (𝓝 T)) (i : S) :
    Tendsto (fun j => (Q.twist X (t j))^[n j] (fun _ => 1) i) l
      (𝓝 (Real.exp (T * (-Q.sigmaSq o X/2)):ℂ)) := by
  have hs := (Q.shift_tendsto o X).comp ht
  have hh := (hs.add (h.mul ((Q.error_tendsto o X zero).comp ht))).add hs
  rw [mul_zero,add_zero,add_zero] at hh
  have he : Tendsto (fun j => (Q.twist X (t j))^[n j] (fun _ => 1) i -
      decay (t j) (Q.sigmaSq o X) ^ (n j)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [ht.eventually eventually_mem_nhdsWithin] with j hj using
      Q.characteristic_error o X hj _ _
  simpa only [zero_add,sub_add_cancel] using he.add (gaussian_limit (Q.sigmaSq o X) h)

theorem conditional_limit (zero : ∀ i, ∑ a, Q.p i a * X i a = 0)
    (ht : Tendsto t l (𝓝[>] 0)) (h : Tendsto (fun j => (n j:ℝ)*(t j)^2) l (𝓝 T))
    {f : ι → S → ℂ} {z : ℂ} (hf : ∀ i, Tendsto (fun j => f j i) l (𝓝 z)) (i : S) :
    Tendsto (fun j => (Q.twist X (t j))^[n j] (f j) i) l
      (𝓝 (z * Real.exp (T * (-Q.sigmaSq o X/2)):ℂ)) := by
  have herr : Tendsto (fun j => ∑ s, ‖f j s - z‖) l (𝓝 0) := by
    simpa using tendsto_finset_sum univ (fun s _ => ((hf s).sub_const z).norm)
  have he : Tendsto (fun j => (Q.twist X (t j))^[n j] (f j) i -
      z * (Q.twist X (t j))^[n j] (fun _ => 1) i) l (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun j => ?_) herr
    rw [← iterate_constant]
    exact Q.iterate_step X _ _ (fun s =>
      single_le_sum (f := fun s => ‖f j s - z‖) (fun _ _ => norm_nonneg _) (mem_univ s)) i
  simpa only [zero_add,sub_add_cancel] using he.add ((Q.single_limit o X zero ht h i).const_mul z)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def project (M : S → A → E) (x : E) (i : S) (a : A) := ⟪M i a,x⟫_ℝ

omit [Fintype S] in
theorem project_zero {M : S → A → E} (hm : ∀ i, Q.row M i = 0) (x : E) (i : S) :
    ∑ a, Q.p i a * project M x i a = 0 := by
  have he := congrArg (fun y => ⟪y,x⟫_ℝ) (hm i)
  simpa only [row,sum_inner,real_inner_smul_left,inner_zero_left,project] using he

theorem project_variance (M : S → A → E) (x : E) :
    Q.sigmaSq o (project M x) = ⟪Q.scatter o M x,x⟫_ℝ := by
  rw [sigmaSq,mean_weight,scatter_diag]
  rfl

/-- Successive blocks of possibly different lengths and projection vectors. -/
def joint (M : S → A → E) (t : ℝ) : List ((ι → ℕ) × E × ℝ) → ι → S → ℂ
  | [], _, _ => 1
  | (n,x,_)::rest, j, i =>
    (Q.twist (project M x) t)^[n j] (joint M t rest j) i

def exponent (M : S → A → E) (w : List ((ι → ℕ) × E × ℝ)) :=
  (w.map (fun p => p.2.2 * (-⟪Q.scatter o M p.2.1,p.2.1⟫_ℝ / 2))).sum

theorem joint_limit {M : S → A → E} (hm : ∀ i, Q.row M i = 0) (ht : Tendsto t l (𝓝[>] 0))
    (w : List ((ι → ℕ) × E × ℝ))
    (htime : ∀ p ∈ w, Tendsto (fun j => (p.1 j:ℝ)*(t j)^2) l (𝓝 p.2.2)) (i : S) :
    Tendsto (fun j => Q.joint M (t j) w j i) l (𝓝 (Real.exp (Q.exponent o M w):ℂ)) := by
  induction w generalizing i with
  | nil => simp [joint,exponent]; exact tendsto_const_nhds
  | cons p rest ih =>
    obtain ⟨n,x,T⟩ := p
    have h := Q.conditional_limit o _ (Q.project_zero hm x) ht
      (n := n) (T := T) (htime (n,x,T) List.mem_cons_self)
      (f := fun j => Q.joint M (t j) rest j)
      (ih (fun p hp => htime p (List.mem_cons_of_mem _ hp))) i
    rw [project_variance] at h
    simpa only [joint,exponent,List.map_cons,List.sum_cons,Real.exp_add,
      Complex.ofReal_mul,mul_comm (Real.exp _:ℂ) (Real.exp _:ℂ)] using h

end RenewableSelfRevision.Markov.Law
