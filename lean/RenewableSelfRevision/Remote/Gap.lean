import RenewableSelfRevision.Remote.Release

noncomputable section
namespace RenewableSelfRevision.Remote.Release
open Filter Real Matrix Sparse
open scoped Classical Topology

variable {B : ℕ} {a r δ C : ℝ} {G : Guard}

def triple (δ : ℝ) := 1-δ*(1-δ)/10

theorem triple_pos (δ : ℝ) : 0 < triple δ := by
  unfold triple
  nlinarith [sq_nonneg (δ-1/2)]

theorem dead (B : ℕ) (hG : G ≠ .early) :
    available G (carried G (fresh B) false) = 0 := by
  simp [available,carried,fresh,stock,hG]

theorem three_steps (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hG : G ≠ .early)
    {n : ℕ} (hC : 0 ≤ C) (hh : ∀ x : State B, success G δ x n ≤ C) (x : State B) :
    success G δ x (n+3) ≤ triple δ * C := by
  have h1 := advance hδ hu hC hh
  have h2 := advance hδ hu hC h1
  have hl : success G δ (fresh B) (n+2) ≤ (1-dry δ)*C := by
    rw [step]
    split
    · have he : success G δ (carried G (fresh B) false) (n+1) = 0 := by
        rw [step,dead B hG,if_neg (lt_irrefl _)]
      refine (mix_mono hδ hu (h1 _) he.le (h1 _)).trans_eq ?_
      unfold mix dry wet
      ring
    exact mul_nonneg (by unfold dry; linarith) hC
  rw [step]
  split
  · refine (mix_mono hδ hu hl (h2 _) (h2 _)).trans_eq ?_
    unfold mix dry wet triple
    ring
  exact mul_nonneg (triple_pos δ).le hC

theorem disjoint (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hG : G ≠ .early)
    (x : State B) (n : ℕ) :
    success G δ x n ≤ triple δ ^ (n / 3) := by
  have hh (m k : ℕ) (x : State B) : success G δ x (3*m+k) ≤ triple δ ^ m := by
    induction m generalizing x with
    | zero => simpa using bounded hδ hu G x k
    | succ m ih =>
      rw [show 3*(m+1)+k = 3*m+k+3 by omega,pow_succ']
      exact three_steps hδ hu hG (pow_nonneg (triple_pos δ).le _) ih x
  simpa only [Nat.div_add_mod] using hh (n/3) (n%3) x

theorem value_limit (hδ : 0 ≤ δ) (hu : δ ≤ 1) (G : Guard) (x : State B) :
    Tendsto (nth (success G δ x)) atTop (𝓝 (value G δ x)) := by
  have he : funded 1 1 (success G δ x) = success G δ x := by ext n; simp [funded]
  simpa only [he,one_mul] using limit one_pos one_pos hδ hu G x

theorem gap (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hG : G ≠ .early) (x : State B) :
    value G δ x ≤ (triple δ) ^ ((1:ℝ)/3) := by
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 3*n by omega) tendsto_id
  apply le_of_tendsto ((value_limit hδ hu G x).comp ht)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := disjoint hδ hu hG x (3*n)
  rw [Nat.mul_div_cancel_left _ (by norm_num)] at h
  refine (rpow_le_rpow (nonneg hδ hu _ _ _) h (by positivity : 0 ≤ ((↑(3*n)):ℝ)⁻¹)).trans_eq ?_
  rw [←rpow_natCast_mul (triple_pos δ).le]
  congr 1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  push_cast
  field_simp

theorem uniform_gap (ha : 0 < a) (hr : 0 < r) (hδ : 0 < δ) (hu : δ < 1)
    (hG : G ≠ .early) (x : State B) :
    factor (funded a r (success G δ x))/r ≤ (triple δ) ^ ((1:ℝ)/3) ∧
      (triple δ) ^ ((1:ℝ)/3) < 1 := by
  rw [exact_value ha hr hδ.le hu.le,mul_div_cancel_left₀ _ hr.ne']
  exact ⟨gap hδ.le hu.le hG x,rpow_lt_one (triple_pos δ).le
    (by unfold triple; linarith [mul_pos hδ (sub_pos.mpr hu)]) (by norm_num)⟩

def ready (x : State B) := x.2 ∨ 1 ≤ stock x

theorem preserved (hB : 3 ≤ B) (x : State B) (hx : ready x) :
    0 < available .early x ∧ ready (fresh B) ∧ ∀ w, ready (carried .early x w) := by
  rcases x with ⟨s,_|_⟩ <;> simp [ready,stock,available,carried,fresh] at hx ⊢
  all_goals first | omega | exact ⟨show 0 < s.val from hx,by omega⟩

theorem early_safe (hB : 3 ≤ B) (δ : ℝ) (x : State B) (hx : ready x) (n : ℕ) :
    success .early δ x n = 1 := by
  induction n generalizing x with
  | zero => exact zero _ _ _
  | succ n ih =>
    obtain ⟨hg,hf,hc⟩ := preserved hB x hx
    rw [step,if_pos hg,ih _ hf,ih _ (hc _),ih _ (hc _),mix_const]

theorem early_exact (hB : 3 ≤ B) (ha : 0 < a) (hr : 0 < r) (δ : ℝ)
    (x : State B) (hx : ready x) :
    factor (funded a r (success .early δ x)) = r := by
  have ht := funded_limit (P:=success .early δ x) ha hr one_pos
    (by simp [early_safe hB δ x hx]) (by simp [early_safe hB δ x hx])
  simpa only [factor,mul_one] using ht.limsup_eq

end RenewableSelfRevision.Remote.Release
