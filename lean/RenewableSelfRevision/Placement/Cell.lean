import RenewableSelfRevision.Placement.Line
import RenewableSelfRevision.Triangle.Walkers

/-! The two exact single-line eigenpairs. Spilled receipts carry an
extra weight q. At q=0 this removes precisely the holding edges. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Line
open Finset Filter Real Topology Triangle.Walkers
open scoped Classical

variable {b s : ℕ} {q : ℝ}

def single (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) (a : Act) : ℝ :=
  if Valid b (step s a) then q ^ spill s a * g (step s a) else 0
def kernel (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) : ℝ :=
  (∑ a ∈ alphabet, single b q g s a) / 2

def u (b : ℕ) := π / ((b:ℝ) + 2)
def k (b : ℕ) := π / (2*(b:ℝ) + 3)
def factorA (b : ℕ) := cos (u b)
def factorB (b : ℕ) := cos (k b)
def gA (b s : ℕ) := sine (u b) ((s:ℝ)+1)
def gB (b s : ℕ) := cosine (k b) ((s:ℝ)+1)
def PositiveOn (b : ℕ) (g : State → ℝ) : Prop := ∀ s, Valid b s → 0 < g s

theorem kernel_pair (b : ℕ) (q : ℝ) (g : State → ℝ) (s : State) :
    kernel b q g s = (single b q g s true + single b q g s false)/2 := by
  rw [kernel,alphabet,Fintype.sum_bool]

theorem ghost {f : ℝ → ℝ} {a : ℝ} (hf : Mode f a) (hu : f (b+1+1) = 0)
    (hl : f 0 = q * f 1) (h : Valid b s) :
    kernel b q (fun j => f (j+1)) s = a*f (s+1) := by
  have he : single b q (fun j => f (j+1)) s true = f ((s:ℝ)+1+1) := by
    by_cases hn : s+1 ≤ b
    · simp [single,spill,step,Valid,hn]
    have hs : s=b := by unfold Valid at h; omega
    subst s
    simp [single,step,Valid,hu]
  have hw : single b q (fun j => f (j+1)) s false = f ((s:ℝ)+1-1) := by
    cases s with
    | zero => simp [single,spill,step,Valid,hl]
    | succ j =>
      have hj : j ≤ b := by unfold Valid at h; omega
      simp [single,spill,step,Valid,hj]
  rw [kernel_pair,he,hw,hf]
  ring

theorem level_u (b : ℕ) : u b*(b+1+1) = π := by unfold u; field_simp; ring
theorem level_k (b : ℕ) : k b*(b+1+1-1/2) = π/2 := by unfold k; field_simp; ring

theorem eigenA (b : ℕ) (h : Valid b s) :
    kernel b 0 (gA b) s = factorA b * gA b s :=
  ghost (sine_mode (u b)) (by simp [sine,level_u]) (by simp [sine]) h

theorem eigenB (b : ℕ) (h : Valid b s) :
    kernel b 1 (gB b) s = factorB b * gB b s :=
  ghost (cosine_mode (k b)) (by rw [cosine,level_k,cos_pi_div_two])
    (by rw [cosine,cosine,show (1:ℝ)-1/2=1/2 by ring]; simp) h

theorem gA_pos (b : ℕ) : PositiveOn b (gA b) := by
  intro j hj
  have hp : 0 < u b := by unfold u; positivity
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← level_u b]
  apply mul_lt_mul_of_pos_left _ hp
  have hh : (j:ℝ) ≤ b := by exact_mod_cast (show j ≤ b from hj)
  linarith

theorem gB_pos (b : ℕ) : PositiveOn b (gB b) := by
  intro j hj
  have hp : 0 < k b := by unfold k; positivity
  have h1 : (0:ℝ) < j+1-1/2 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  apply cos_pos_of_mem_Ioo
  refine ⟨(neg_neg_of_pos (half_pos pi_pos)).trans (mul_pos hp h1),?_⟩
  rw [← level_k b]
  apply mul_lt_mul_of_pos_left _ hp
  have hh : (j:ℝ) ≤ b := by exact_mod_cast (show j ≤ b from hj)
  linarith

theorem factorA_pos (h : 0 < b) : 0 < factorA b := by
  have hp : 0 < u b := by unfold u; positivity
  apply cos_pos_of_mem_Ioo
  refine ⟨(neg_neg_of_pos (half_pos pi_pos)).trans hp,?_⟩
  nlinarith [level_u b,mul_pos hp ((Nat.cast_pos (α:=ℝ)).mpr h)]

theorem factorB_pos (b : ℕ) : 0 < factorB b := by
  have hp : 0 < k b := by unfold k; positivity
  apply cos_pos_of_mem_Ioo
  refine ⟨(neg_neg_of_pos (half_pos pi_pos)).trans hp,?_⟩
  nlinarith [level_k b,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) b)]

theorem spill_bound (hq : 0 ≤ q) (h : Valid b s) :
    kernel b q (gA b) s ≤ (factorA b + q/2) * gA b s := by
  rw [add_mul,← eigenA b h,kernel_pair,kernel_pair]
  cases s with
  | zero => simp [single,spill,Valid,step]; ring_nf; exact le_rfl
  | succ j =>
    simp only [single,spill,Nat.succ_ne_zero,false_and,ite_false,pow_zero]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hq (by norm_num)) (gA_pos b _ h).le)

theorem bounds {g : State → ℝ} (hg : PositiveOn b g) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s, Valid b s → c ≤ g s ∧ g s ≤ C := by
  let T := range (b+1)
  have incl (s : State) : s ∈ T ↔ Valid b s := by simp [T, Valid,Nat.lt_succ_iff]
  have hn : T.Nonempty := ⟨full,(incl full).mpr (Nat.zero_le _)⟩
  obtain ⟨x,hx,lx⟩ := exists_min_image T g hn
  obtain ⟨y,hy,uy⟩ := exists_max_image T g hn
  exact ⟨_,_,hg x ((incl _).mp hx),hg y ((incl _).mp hy),
    fun s h => ⟨lx s ((incl _).mpr h),uy s ((incl _).mpr h)⟩⟩

end RenewableSelfRevision.Placement.Line
