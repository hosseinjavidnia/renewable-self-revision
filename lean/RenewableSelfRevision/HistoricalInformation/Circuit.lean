import RenewableSelfRevision.HistoricalInformation.Comparison
import RenewableSelfRevision.HistoricalDynamics.Epoch

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set Finset Filter Topology
open scoped Classical
variable {X J A S : Type*}

inductive Logic (J : Type*) where
  | source (i : J)
  | unit
  | nand (x y : Logic J)

def eval : Logic J → (J → Bool) → Bool
  | .source i, f => f i
  | .unit, _ => true
  | .nand x y, f => !(eval x f && eval y f)

def both (x y : Logic J) := Logic.nand (.nand x y) (.nand x y)
def either (x y : Logic J) := Logic.nand (.nand x x) (.nand y y)

theorem conjunction (T : Finset X) (v : X → Logic J) :
    ∃ b : Logic J, ∀ f, eval b f = true ↔ ∀ i ∈ T, eval (v i) f = true := by
  induction T using Finset.induction_on with
  | empty => exact ⟨.unit,by simp [eval]⟩
  | @insert a s _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨both (v a) b,fun f => by simp [both,eval,hb]⟩

theorem disjunction (T : Finset X) (v : X → Logic J) :
    ∃ b : Logic J, ∀ f, eval b f = true ↔ ∃ i ∈ T, eval (v i) f = true := by
  induction T using Finset.induction_on with
  | empty => exact ⟨.nand .unit .unit,by simp [eval]⟩
  | @insert a s _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨either (v a) b,fun f => ?_⟩
    rw [Finset.exists_mem_insert,←hb]
    unfold either
    simp only [eval]
    cases eval (v a) f <;> cases eval b f <;> simp

theorem matching [Fintype J] (x : J → Bool) :
    ∃ b : Logic J, ∀ y, eval b y = true ↔ y = x := by
  let v : J → Logic J := fun i =>
    if x i then .source i else .nand (.source i) (.source i)
  obtain ⟨b,hb⟩ := conjunction univ v
  refine ⟨b,fun y => ?_⟩
  rw [hb,funext_iff]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  cases h : x i <;>simp [v,h,eval]

theorem synthesis [Fintype J] (f : (J → Bool) → Bool) :
    ∃ b : Logic J, ∀ x, eval b x = f x := by
  choose v hv using (matching (J:=J))
  obtain ⟨b,hb⟩ := disjunction (univ.filter fun x => f x) v
  refine ⟨b,fun x => ?_⟩
  exact Bool.eq_iff_iff.mpr (by simp [hb,hv])

theorem select (W : X → A → ℝ)
    (h : ∀ x, ∃ a, W x a = 1) :
    ∃ f : X → A, ∀ x, W x (f x) = 1 := Classical.axiomOfChoice h

def word (P : S → A → S → ℚ) (x : S) : List (A × S) → ℚ
  | [] => 1
  | (a,y)::xs => P x a y * word P y xs

def project (P : S → A → S → ℚ) (x : S) (B : Finset (List (A × S))) : ℚ :=
  ∑ w ∈ B,word P x w

variable {p s : ℝ} {a : ℕ → ℝ}

theorem successive (h : ∀ i, 0 ≤ a i)
    {w : ℕ → ℝ} (h0 : w 0 = 1) (hw : ∀ i, w i*a i ≤ w (i+1)) (n : ℕ) :
    (∏ i ∈ range n, a i) ≤ w n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [prod_range_succ]
    exact (mul_le_mul_of_nonneg_right ih (h n)).trans (hw n)

theorem activation (hp : 0 < p) (hu : p ≤ 1) :
    Tendsto (fun m : ℕ => 1-(1-p)^m) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu) (by linarith))

theorem reflex (μ : ℝ) (hμ : 0 ≤ μ) :
    HistoricalDynamics.universal 12 (2-μ) 4 4 (fun w => μ < w) ↔ μ ≤ 1 := by
  rw [HistoricalDynamics.regularThreshold (by norm_num) (by norm_num)
    (fun _ _ h g => lt_of_lt_of_le g h) (fun _ h => hμ.trans h.le)]
  norm_num
  constructor
  · intro h;linarith [h.2]
  · intro h; constructor <;>linarith

end RenewableSelfRevision.HistoricalInformation
